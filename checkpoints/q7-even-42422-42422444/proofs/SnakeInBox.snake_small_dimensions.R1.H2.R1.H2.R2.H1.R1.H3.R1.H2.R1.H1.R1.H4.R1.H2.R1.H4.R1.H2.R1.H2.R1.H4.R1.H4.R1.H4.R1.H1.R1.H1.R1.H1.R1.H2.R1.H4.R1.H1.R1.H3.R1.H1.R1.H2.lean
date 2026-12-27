import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s25688 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 9371783753541599313964) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 675614716265152520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17114718383)) (node (node (lf 1155085) (lf 102258474123275) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879504) (lf 1035944469373550644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974708232082422267924) (lf 6125012663782550487052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007707)) (node (node (lf 12013756563) (lf 15033171992) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 9150539925943575281722) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 972859989864153110) (lf 6241869901) (lf 6241869901)) (lf 3195157)) (node (node (lf 6375858207) (lf 112162668904506) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 9371972930014716657754) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 972886383511928902) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342663))) (node (node (node (lf 1597575) (lf 116557292929048) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 8412670155297269645356) (lf 12550758563) (lf 12550758563)) (node (lf 13758972100) (lf 7305676339897124077576) (lf 13758972100) (lf 13758972100)) (lf 679987)) (node (node (lf 647179) (lf 954863182198259723) (lf 647179) (lf 647179)) (node (lf 3959840787) (lf 7527109351664846848054) (lf 3959840787) (lf 3959840787)) (node (lf 14564253847) (lf 855785093665898508) (lf 14564253847) (lf 14564253847)) (lf 141304358953199)) (node (node (lf 18143619768341) (lf 864791188308672536) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581245) (lf 8043735284817523802176) (lf 1581245) (lf 1581245)) (node (lf 17114603743) (lf 101165808025632) (lf 17114603743) (lf 17114603743)) (lf 3178785)) (node (node (lf 10625612834976808763408) (lf 116561923440716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6778626117) (lf 1103490769484300296) (lf 6778626117) (lf 6778626117)) (node (lf 108203214755541699262988326) (lf 7969885260326791331908) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 837769590141796404) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 882780300735184904) (lf 14966972619) (lf 14966972619)) (lf 958517)) (node (node (lf 1695903) (lf 981896878281670732) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 8412634131997808754742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 7453178241490100633620) (lf 53332287332377) (lf 53332287332377)) (lf 17249067201)) (node (node (lf 14698143899) (lf 1144050653250650136) (lf 14698143899) (lf 14698143899)) (node (lf 105015911309487) (lf 8043735291414593568844) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555800609) (lf 828759099599880230) (lf 53332555800609) (lf 53332555800609)) (lf 3178801)) (node (node (lf 6644097059) (lf 125359358771296) (lf 6644097059) (lf 6644097059)) (node (lf 6912794691) (lf 134702523744288) (lf 6912794691) (lf 6912794691)) (lf 8121032805) (lf 3457381))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 918839882200645684) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 6124985642184786214924) (lf 14698586323) (lf 14698586323)) (lf 2089207)) (node (node (lf 10805715081) (lf 1117012562409111563) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 7305604289999667413014) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 12684796045) (lf 13690830900) (lf 12684796045) (lf 12684796045)) (node (lf 175926222913568) (lf 8265123246295321624660) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 891806190077001770) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 10773348923200854310916) (lf 1116987273641361452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352517) (lf 1103490773510832196) (lf 5973352517) (lf 5973352517)) (lf 1648378493358686254) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 9059893259) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 8265006130714777223212) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698520779) (lf 693629114774667272) (lf 14698520779) (lf 14698520779)) (lf 1949872)) (node (node (lf 112709673787525) (lf 112155286732811) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460911) (lf 1026940568519524404) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 893021)) (node (node (lf 46732801155093) (lf 17046683672) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 9371927876426256826426) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 7231889373497756303386) (lf 1826911) (lf 1826911)) (lf 3211543)) (node (node (lf 14966595743) (lf 125356808634426) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 9371972933313251541088) (lf 5570617411) (lf 5570617411)) (node (lf 134155788370116) (lf 118759604551760) (lf 134155788370116) (lf 134155788370116)) (lf 3195211))) (node (node (node (lf 1335443) (lf 125351036649479) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8265123224305089069100) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 882806691161735176) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 1187979) (lf 1035927978913873974) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 14966907031) (lf 101164465848332) (lf 14966907031) (lf 14966907031)) (lf 141304358887615)) (node (node (lf 48929945346057) (lf 1026932871938015256) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956091) (lf 9150539929242110165056) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587355) (lf 7969885240535582031904) (lf 17114587355) (lf 17114587355)) (lf 3227941)) (node (node (lf 15100813471) (lf 136353133035596) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311491) (lf 1103463281961631756) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 107759119499332) (lf 135805726941383) (lf 135805726941383)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123812) (lf 1008906378532012084) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 8191246156226359771144) (lf 16040845519) (lf 16040845519)) (lf 2023543)) (node (node (lf 2214731789) (lf 1026932871938015243) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 8265096208204882935862) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 828752501322055700) (lf 8120967257) (lf 8120967257)) (lf 2105569)) (node (node (lf 120407194820755) (lf 105564659515436) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 9371900864724097204300) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600452128) (lf 909828290939273254) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375413)) (node (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 1103489671851704356) (lf 15503843527) (lf 15503843527)) (lf 15235375275) (lf 3457383))) (node (node (node (lf 79174032212100) (lf 837764092583575563) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 1026926274868150324) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 7010429357724455305228) (lf 1728707) (lf 1728707)) (lf 2023607)) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8043645209526441345082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 828753600967917590) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449)) (node (node (lf 103364428988556) (lf 15301640244) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691323553) (lf 8412724220483030745172) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 101166881767472) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 125355869642914) (lf 7822239236948668891180) (lf 125355869642914) (lf 125355869642914)) (node (lf 5973254153) (lf 134703462613062) (lf 5973254153) (lf 5973254153)) (lf 1958119) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 196619) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 9371810775139363586092) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 720650712538939400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974947)) (node (node (lf 11610988677) (lf 125351036878859) (lf 11610988677) (lf 11610988677)) (node (lf 12953460881) (lf 1035951066443415604) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070629994644) (lf 7010501415318493364236) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2007229)) (node (node (lf 116558232961156) (lf 981879282806915096) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221082) (lf 9150620990736868098106) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 909828290133966874) (lf 69825498701855) (lf 69825498701855)) (lf 3326231)) (node (node (lf 12819095703) (lf 112163071557696) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 9371981942711529554020) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1071975470918910040) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 872488965) (lf 136348502523928) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 8412724198492798189612) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 101164197412872) (lf 7449747535) (lf 7449747535)) (lf 2023603)) (node (node (lf 1695889) (lf 1026922976333217799) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 7822284278442500816950) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999917878626533526) (lf 909804097522712588) (lf 999917878626533526) (lf 999917878626533526)) (lf 1153061708850118878)) (node (node (lf 48930482233353) (lf 1117009263874179096) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 9150566950839874437184) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114587295) (lf 7305703376888051138596) (lf 17114587295) (lf 17114587295)) (lf 3260711)) (node (node (lf 15101075617) (lf 125358553464916) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 134700107366420) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 108858631127110) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342687))) (node (node (node (lf 1105927) (lf 15033524320) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 918836583665713204) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 972852292208951304) (lf 53331750395921) (lf 53331750395921)) (lf 8523800679)) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 8412697182392592056374) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 7305793440084505690132) (lf 15101272277) (lf 15101272277)) (lf 3252619)) (node (node (lf 10805797013) (lf 123156845821996) (lf 10805797013) (lf 10805797013)) (node (lf 9371810785588751548574) (lf 8412724216084984234060) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025179297) (lf 101166210678822) (lf 123710025179297) (lf 123710025179297)) (lf 3506485)) (node (node (lf 15235080355) (lf 139653412798566) (lf 15235080355) (lf 15235080355)) (node (lf 7047012421) (lf 134701315325990) (lf 7047012421) (lf 7047012421)) (lf 15168258218) (lf 3342703))) (node (node (node (lf 106507) (lf 981879282806915083) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 981896874993221684) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 666609716033650700) (lf 1744981) (lf 1744981)) (lf 1693419988264583256)) (node (node (lf 1812127763) (lf 11543085080) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 7822338323837052616762) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 972878684648833046) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 9150611997831264501844) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859779) (lf 891817192172601406) (lf 1859779) (lf 1859779)) (lf 3375425)) (node (node (lf 1368103) (lf 9371765739143089799212) (lf 1368103) (lf 1368103)) (node (lf 7047094281) (lf 7305541231908302716936) (lf 7047094281) (lf 7047094281)) (lf 17114718439) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 100064618266648) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 9150503889449974857772) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 7305658325498614562824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1007699)) (node (node (lf 7527046280383705464964) (lf 139647037456436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 1144039658134208564) (lf 3959857203) (lf 3959857203)) (node (lf 14967054535) (lf 828755799320117260) (lf 14967054535) (lf 14967054535)) (lf 14093884496544902529118)) (node (node (lf 10256632915856606773254) (lf 116553870114840) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559227) (lf 8043699256020504772672) (lf 12953559227) (lf 12953559227)) (node (lf 15101321435) (lf 84669375315994) (lf 15101321435) (lf 15101321435)) (lf 3244315)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1103469878763061256) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 891817186803892286) (lf 57731273252903) (lf 57731273252903)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 425995) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511147) (lf 9150611975841031946284) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 855758702970912776) (lf 6375989319) (lf 6375989319)) (lf 1108019663920054450)) (node (node (lf 1302663) (lf 918839886428602432) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 9150449851752004452406) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568218308758) (lf 7969669061156398088212) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1148553160883421374)) (node (node (lf 10404368998033136959498) (lf 1035951066443415576) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117051) (lf 9371972915721065496640) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690051105) (lf 891802891542118436) (lf 53332690051105) (lf 53332690051105)) (lf 3260715)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 134700241584150) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 118754235842640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1026922976333217844) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 5534689831825006821388) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 5436219409) (lf 1008926169741606923) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 9371954895824997842998) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007636) (lf 891794097059708948) (lf 136354476007636) (lf 136354476007636)) (lf 3449251)) (node (node (lf 12684845197) (lf 139649520484396) (lf 12684845197) (lf 12684845197)) (node (lf 1581121) (lf 9150611993433217990732) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 891803991053746214) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424567)) (node (node (lf 1351717) (lf 918828887084269612) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 134704671424600) (lf 5436399625) (lf 5436399625)) (lf 7315497005) (lf 3506547))) (node (node (node (lf 1155211) (lf 1116987273641295883) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1144026463994478644) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 8781316788803793485836) (lf 51133264076821) (lf 51133264076821)) (lf 1153058410315284696)) (node (node (lf 14161191059) (lf 12885426200) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 9371864826031473524794) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 7969885235038023893014) (lf 122060489179290) (lf 122060489179290)) (lf 3260687)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 8412724223781565628506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139018789) (lf 891820490707484740) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 8043618180232095678508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8191020976244990836744) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 7527136367765052981292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 8191029983444245594120) (lf 120410416455883) (lf 120410416455883)) (lf 17248936113)) (node (node (lf 9887652990688889487364) (lf 102263909990452) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1369129474381430800) (lf 1117009263874179124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102762974726246480931749908) (lf 6272586616372495335436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007675)) (node (node (lf 14161240211) (lf 15301640216) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 9371900854828492554298) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321749) (lf 999881587628425238) (lf 6510321749) (lf 6510321749)) (lf 3227925)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 9150621008329054142554) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 108864000032838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408201))) (node (node (node (lf 1204363) (lf 119855827861528) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 8486457131592242069548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758972044) (lf 765686708812726280) (lf 13758972044) (lf 13758972044)) (lf 111830139851395718072385586)) (node (node (lf 385055) (lf 981884780365135883) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 7822257256844736544822) (lf 12550856883) (lf 12550856883)) (node (lf 16577667223) (lf 909828289194442764) (lf 16577667223) (lf 16577667223)) (lf 141304358953183)) (node (node (lf 13745439023113) (lf 1026920777309929496) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548461) (lf 8265096213702441074752) (lf 1548461) (lf 1548461)) (node (lf 140202833862863) (lf 7305793446681575456800) (lf 140202833862863) (lf 140202833862863)) (lf 3211553)) (node (node (lf 10625756950164884619280) (lf 119860458373196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6778691653) (lf 134699301863432) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 8191246189211708604484) (lf 131407143526599) (lf 131407143526599)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 864791188308672564) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 7453376393276635529224) (lf 16040714443) (lf 16040714443)) (lf 2040053)) (node (node (lf 1695919) (lf 1008918473160097799) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 9150503894947532996662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901717) (lf 7305631310497920057364) (lf 8120901717) (lf 8120901717)) (lf 2105593)) (node (node (lf 12550627475) (lf 11543150636) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 8265096220299510841420) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 855785095410728998) (lf 53332287299617) (lf 53332287299617)) (lf 3211569)) (node (node (lf 3422904355) (lf 126458870415456) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 134700912672800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040878283) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 17046683659) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449468967) (lf 954868679756480564) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 6272559594774731063308) (lf 14295916739) (lf 14295916739)) (lf 17114783927)) (node (node (lf 11879456905) (lf 1144034160575987723) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 828750302432985110) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529)) (node (node (lf 87971266199692) (lf 14227767348) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691389105) (lf 8412697198885266473044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 972870984980430890) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 125905692565667) (lf 1144008871808237612) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094341) (lf 134703328395332) (lf 7047094341) (lf 7047094341)) (lf 1648386740299874350) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 100064618266635) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 693629116385280008) (lf 13893198019) (lf 13893198019)) (lf 17181819056)) (node (node (lf 11611021453) (lf 116553870114827) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766673) (lf 1035947767908483124) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 8781343810401557757964) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1711434936395595868)) (node (node (lf 10182981044251920580612) (lf 94561490010136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911211163) (lf 8412724206189379584058) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 7453250302382673575962) (lf 53332690034767) (lf 53332690034767)) (lf 3227927)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 9150621011627589025888) (lf 6644359235) (lf 6644359235)) (node (lf 134155788370084) (lf 12348883024) (lf 134155788370084) (lf 134155788370084)) (lf 3342667))) (node (node (node (lf 1597587) (lf 125353386082328) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 8412697176895033917484) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465227) (lf 891813890416492552) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 1187975) (lf 918836583665713163) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 8486340043499488362550) (lf 12550824083) (lf 12550824083)) (node (lf 16577716375) (lf 1071957875780075532) (lf 16577716375) (lf 16577716375)) (lf 140204310388959)) (node (node (lf 18143619751945) (lf 1144026463994478616) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 8265123235300205346880) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070879) (lf 891800694129475616) (lf 14967070879) (lf 14967070879)) (lf 3162407)) (node (node (lf 123708011454623) (lf 139651667968076) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 1103466580496564236) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 972885278631592004) (lf 135805726941351) (lf 135805726941351)) (lf 3211615))) (node (node (node (lf 11074183301) (lf 14630469643) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 1026920777309929524) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412365) (lf 891787499989942280) (lf 53331750412365) (lf 53331750412365)) (lf 8523817079)) (node (node (lf 3288473613) (lf 1117004865827602443) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288921) (lf 8191102047635353419796) (lf 6510288921) (lf 6510288921)) (lf 2105537)) (node (node (lf 120409073901723) (lf 112161729380396) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 8265123241897275113548) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738332016672) (lf 101166210482214) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391797)) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1103500666968145956) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15973761226) (lf 3244399))) (node (node (node (lf 9195012228) (lf 918828887084204043) (lf 9195012228) (lf 9195012228)) (node (lf 12819243183) (lf 1035933474257109044) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 7231790286609372577804) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8412580091001303466042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 8191102048734865047574) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178765)) (node (node (lf 103364831641740) (lf 15435874356) (lf 103364831641740) (lf 103364831641740)) (node (lf 141300197744801) (lf 8486511196778003169364) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892579) (lf 891809488611885104) (lf 1892579) (lf 1892579)) (lf 3309887)) (node (node (lf 125355399856260) (lf 8264961094718503436332) (lf 125355399856260) (lf 125355399856260)) (node (lf 7046995977) (lf 134703462809670) (lf 7046995977) (lf 7046995977)) (lf 2089199) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 1138712) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 7822338316140471222316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 8191075019440519381000) (lf 1679437) (lf 1679437)) (lf 974931)) (node (node (lf 13758472325) (lf 126452897726516) (lf 13758472325) (lf 13758472325)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054547) (lf 7453223273088327909388) (lf 14967054547) (lf 14967054547)) (lf 17181868220)) (node (node (lf 84022336846697872777953286) (lf 1008900880973791256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844155546) (lf 9371981919621785370682) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 7305793443383040573466) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490073)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 134700510175258) (lf 15235326147) (lf 15235326147)) (node (lf 57731273482279) (lf 122058139566174) (lf 57731273482279) (lf 57731273482279)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 136347495104523) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292748) (lf 8486511174787770613804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 7305766411889671651336) (lf 5302214727) (lf 5302214727)) (lf 1859795)) (node (node (lf 1302667) (lf 1026922976333217803) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 8043645207327418089526) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108007568621060246) (lf 76972793921548) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1153061708850118846)) (node (node (lf 10330573015638421454856) (lf 1144030862041055256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115691405495) (lf 8412724209487914467392) (lf 106115691405495) (lf 106115691405495)) (node (lf 9371954918371161129118) (lf 855785095276511268) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309863)) (node (node (lf 123708011454609) (lf 126458065109076) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 1103469879702585366) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 8191327255104513048646) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408225))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 954865381221548084) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 74773770665992) (lf 6510223377) (lf 6510223377)) (lf 8523800631)) (node (node (lf 5435957257) (lf 1117009264881107028) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 8486484158687564480566) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 891794095449096212) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 10805797005) (lf 125355869110316) (lf 10805797005) (lf 10805797005)) (node (lf 9371810785588751483038) (lf 8486511192379956658252) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345490593) (lf 1071957877524906022) (lf 141302345490593) (lf 141302345490593)) (lf 3522869)) (node (node (lf 12013887651) (lf 139654620758136) (lf 12013887651) (lf 12013887651)) (node (lf 4765294601) (lf 134702926594110) (lf 4765294601) (lf 4765294601)) (lf 130857051963562) (lf 3482023))) (node (node (node (lf 221195) (lf 1008900883591462956) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1008918473160097844) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 7969660049559096819724) (lf 48933972369429) (lf 48933972369429)) (lf 1693419988130267224)) (node (node (lf 10134659219) (lf 426008) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 8043699252721969889338) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 101165136936982) (lf 120410684874907) (lf 120410684874907)) (lf 3162383)) (node (node (lf 4228128799) (lf 112162400469046) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 9371972926716181774420) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859747) (lf 104465953325118) (lf 1859747) (lf 1859747)) (lf 3408193)) (node (node (lf 56628540137507) (lf 7084387488397454164012) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047159817) (lf 630578721601978376) (lf 7047159817) (lf 7047159817)) (lf 16040911023) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 102263641554968) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 9371864818334892130348) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 747672310303211528) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007667)) (node (node (lf 385041) (lf 139646432870411) (lf 385041) (lf 385041)) (node (lf 3557187603) (lf 1144040757645852724) (lf 3557187603) (lf 3557187603)) (node (lf 16577716441) (lf 7453250294686092181516) (lf 16577716441) (lf 16577716441)) (lf 14093884496544902529086)) (node (node (lf 12282159251) (lf 123151745187864) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 8265060184905422045248) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 972862188887408666) (lf 123710025195727) (lf 123710025195727)) (lf 3277083)) (node (node (lf 35736342700049) (lf 126456722931776) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 1103472077786349576) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 104460584615998) (lf 61029808136231) (lf 61029808136231)) (lf 3473749))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7305793433487435923464) (lf 7449731143) (lf 7449731143)) (lf 991349)) (node (node (lf 1433735) (lf 981890281211904064) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 9371810780636921724982) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8191029990041315360788) (lf 1777753) (lf 1777753)) (lf 17249067257)) (node (node (lf 85232590957989897410068490) (lf 1117015860944044056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117047) (lf 9150620994035402981440) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018385) (lf 90166933454884) (lf 53332690018385) (lf 53332690018385)) (lf 3391789)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 1103475377529241626) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66527500755045) (lf 3375461))) (node (node (node (lf 1122439) (lf 15435874315) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1035930175722176564) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 5682263784414951669772) (lf 5704933443) (lf 5704933443)) (lf 2040055)) (node (node (lf 9731940489) (lf 1008926172627337306) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 8486529194683838267446) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 81370840432660) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 10805747853) (lf 12214255668) (lf 10805747853) (lf 10805747853)) (node (lf 35738356162593) (lf 9371972922318135263308) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589668512) (lf 891803992664358950) (lf 140752589668512) (lf 140752589668512)) (lf 3522871)) (node (node (lf 55528894275619) (lf 954857684640104492) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159879) (lf 134705074077790) (lf 7047159879) (lf 7047159879)) (lf 1957999) (lf 3252619))) (node (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 981901273039798324) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410315284664)) (node (node (lf 10403111059) (lf 13690830872) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 8043735281518988918842) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410617757850) (lf 8191246163922941165590) (lf 120410617757850) (lf 120410617757850)) (lf 3293455)) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 8486511200076538052698) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162274341) (lf 107764488208452) (lf 59930162274341) (lf 59930162274341)) (lf 3211591)) (node (node (lf 10847144912193109417990) (lf 8264979109117012951084) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 666607518621007880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040911055) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 7822284272944942678060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 675614717875765256) (lf 13893214411) (lf 13893214411)) (lf 2097390)) (node (node (lf 9887797105876965343236) (lf 105562176487476) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751783085) (lf 1144030862041055284) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400518164) (lf 828747003226963980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007725)) (node (node (lf 7748434236364146507923) (lf 15435874328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 8412697184591615311930) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321741) (lf 6272613645666841002010) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 9372063002007264231514) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 972888582535184458) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457353))) (node (node (node (lf 1335435) (lf 123154362794008) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 765686710423339016) (lf 112713499443340) (lf 112713499443340)) (lf 2023669)) (node (node (lf 647215) (lf 1026920777309929483) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 8043618185729653817398) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 972878683977744396) (lf 14967005383) (lf 14967005383)) (lf 141304358953151)) (node (node (lf 18143619768329) (lf 1026922976333217816) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 8412670166292385923136) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 882793493264105504) (lf 140202833862815) (lf 140202833862815)) (lf 3244321)) (node (node (lf 87046201075363972919787536) (lf 123158993305676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 1103500665089097736) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 891820485338775620) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 13690830859) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 954863182198259764) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 891787498379329544) (lf 14966972615) (lf 14966972615)) (lf 2007269)) (node (node (lf 7600842271574581133446) (lf 1008918473160097803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 9371864823832450269238) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385241) (lf 8191075026037589147668) (lf 5973385241) (lf 5973385241)) (lf 17249018081)) (node (node (lf 14698111123) (lf 100067101294636) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866551) (lf 8412670172889455689804) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 882806693175001126) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244337)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 13893165251) (lf 134702523777060) (lf 13893165251) (lf 13893165251)) (lf 16040878251) (lf 3539301))) (node (node (node (lf 79174032212100) (lf 94561490010123) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 981890277923356724) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (lf 2023655)) (node (node (lf 11879587985) (lf 1026943867054456843) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 7527136375461634375738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 7305631311597431685142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913)) (node (node (lf 103364831690900) (lf 14630469684) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115691389089) (lf 9150566961834990714964) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876195) (lf 855785096081817648) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 125905692565637) (lf 6863008545114027376684) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383241) (lf 1103500669115629636) (lf 5436383241) (lf 5436383241)) (lf 13503584176538181550126) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 196615) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 828750301493461000) (lf 14698537163) (lf 14698537163)) (lf 2097328)) (node (node (lf 13758505101) (lf 119852807651339) (lf 13758505101) (lf 13758505101)) (node (lf 12953460909) (lf 1144034160575987764) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109332) (lf 6272613637970259607564) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2105589)) (node (node (lf 14295408787) (lf 918828887084204056) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 9150593969139103825978) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 765696604417376282) (lf 69825498701915) (lf 69825498701915)) (lf 3277079)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 9371981940512506298464) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 999917876880851032) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391821))) (node (node (node (lf 1597603) (lf 125351036649483) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8486484153190006341676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 101164197216264) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 1302673) (lf 954865381221548043) (lf 1302673) (lf 1302673)) (node (lf 29140480991253) (lf 9150422830154240180278) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577519767) (lf 891789697402585100) (lf 16577519767) (lf 16577519767)) (lf 140204310388927)) (node (node (lf 48930482233365) (lf 1026937269984591896) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216705591) (lf 8412697187890150195264) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 87967910199328) (lf 140202699612367) (lf 140202699612367)) (lf 3211559)) (node (node (lf 12953329809) (lf 119860995244116) (lf 12953329809) (lf 12953329809)) (node (lf 125908377247941) (lf 1103472078591655956) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 972886377069412422) (lf 131407143297191) (lf 131407143297191)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1116992771199516724) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223439) (lf 909801896888844296) (lf 6510223439) (lf 6510223439)) (lf 8121147495)) (node (node (lf 5435957261) (lf 981901273039798283) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 9150539923744552026166) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769369) (lf 7453250299084138692628) (lf 66526963769369) (lf 66526963769369)) (lf 17248821441)) (node (node (lf 120409073868947) (lf 116559775957036) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 8412697194487219961932) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944727638820388896) (lf 972878685722574886) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424565)) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (node (lf 5436399685) (lf 134701181108260) (lf 5436399685) (lf 5436399685)) (lf 15973761194) (lf 3285391))) (node (node (node (lf 9664798854) (lf 954857684640038923) (lf 9664798854) (lf 9664798854)) (node (lf 16040468655) (lf 1116998268757737524) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466164312)) (node (node (lf 1812111379) (lf 1144039659006836836) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 8486367067296275890234) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 7305676347593705472022) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 1302559) (lf 16643981364) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 9150593983432754987092) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 891809490222497840) (lf 15504007363) (lf 15504007363)) (lf 3326271)) (node (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047159889) (lf 16442523728) (lf 7047159889) (lf 7047159889)) (lf 1958095) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 94560952975371) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 8043699245025388494892) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 720650714149552136) (lf 44535388921925) (lf 44535388921925)) (lf 974899)) (node (node (lf 112711552835717) (lf 136347495333899) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 1144037459110920244) (lf 1466419) (lf 1466419)) (node (lf 14564352199) (lf 8781388846397831544844) (lf 14564352199) (lf 14564352199)) (lf 2089087)) (node (node (lf 10256524826167014998022) (lf 1026915279751708696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 846779546229620890) (lf 9372062984415078187066) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357932668928030) (lf 891797393983979546) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162395)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1103463281693196296) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7305793463174249873470) (lf 61029942616135) (lf 61029942616135)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 139647037456408) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 9150593961442522431532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 855758701360300040) (lf 6375989323) (lf 6375989323)) (lf 1859763)) (node (node (lf 1433739) (lf 1116994970222805003) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 8412580088802280210486) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1108004269683425430) (lf 972854492306014220) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1153061708849987774)) (node (node (lf 1269787) (lf 1026940568519524376) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 8486511185782886891584) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 101166076461092) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 1008911880453079184) (lf 136353669906516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276964839618) (lf 1103472078725873686) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108012517094375590) (lf 972886378143219782) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440993))) (node (node (node (lf 188423) (lf 15301640203) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 981886979388424244) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 972852293282758664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798647)) (node (node (lf 3288604689) (lf 1117009263874179083) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 8412724203990356328502) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 7969885233938512265236) (lf 16711950553) (lf 16711950553)) (lf 3293443)) (node (node (lf 12684894363) (lf 126455380754476) (lf 12684894363) (lf 12684894363)) (node (lf 9371810785588483047582) (lf 9150593979034708475980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345441441) (lf 7969849215037097885734) (lf 141302345441441) (lf 141302345441441)) (lf 3359031)) (node (node (lf 15235113123) (lf 837764092583641132) (lf 15235113123) (lf 15235113123)) (node (lf 5973352519) (lf 134703463465030) (lf 5973352519) (lf 5973352519)) (lf 7315693645) (lf 3359091))) (node (node (node (lf 352267) (lf 1008900880973791243) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1035940071326974004) (lf 12819226791) (lf 12819226791)) (node (lf 51132995625029) (lf 8191020978444014092300) (lf 51132995625029) (lf 51132995625029)) (lf 136905775325369)) (node (node (lf 10403094675) (lf 12214255640) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8265060181606887161914) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489244874) (lf 7305793441184017317910) (lf 122060489244874) (lf 122060489244874)) (lf 3211535)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 9371981933915436531796) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 972881985465417790) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 56628540203047) (lf 7527109346167288709164) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532535098593296452) (lf 7305577260705321746440) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 17114718415) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 102258473893899) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 8043735273822407524396) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114897932) (lf 8191102041038283653128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 811091)) (node (node (lf 253963) (lf 837769590141796363) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 1144050653250650164) (lf 3959873587) (lf 3959873587)) (node (lf 14967054487) (lf 765688909446594572) (lf 14967054487) (lf 14967054487)) (lf 14093884496544902398014)) (node (node (lf 12282224791) (lf 125351036878872) (lf 12282224791) (lf 12282224791)) (node (lf 1548475) (lf 9150503900445091135552) (lf 1548475) (lf 1548475)) (node (lf 140202833862875) (lf 828753601639006240) (lf 140202833862875) (lf 140202833862875)) (lf 3293467)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 134702523547656) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 972881980096708670) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 12214255627) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059301) (lf 9371981911925203976236) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 882780299124572168) (lf 7449862223) (lf 7449862223)) (lf 958565)) (node (node (lf 1695879) (lf 954875276826345483) (lf 1695879) (lf 1695879)) (node (lf 65424633159703) (lf 8043699250522946633782) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 675621314945531924) (lf 6510288981) (lf 6510288981)) (lf 2105599)) (node (node (lf 10671579283) (lf 1144039658134208536) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117039) (lf 9371981922920320254016) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018337) (lf 972867686445547556) (lf 53332690018337) (lf 53332690018337)) (lf 3440941)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 1103492969715548186) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047274597) (lf 3391845))) (node (node (node (lf 1237127) (lf 15436177510) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1116994970222805044) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 5903624713299868942348) (lf 5704933395) (lf 5704933395)) (lf 16712130743)) (node (node (lf 10805715085) (lf 1026940568519524363) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 9371972910223507357750) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189211) (lf 972858890352525332) (lf 52233044189211) (lf 52233044189211)) (lf 3547567)) (node (node (lf 12684894357) (lf 12482723892) (lf 12684894357) (lf 12684894357)) (node (lf 175926223028272) (lf 9371981929517390020684) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589619360) (lf 91266445082662) (lf 140752589619360) (lf 140752589619360)) (lf 3359035)) (node (node (lf 55528894341157) (lf 981879282806980652) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270537) (lf 16443179112) (lf 5973270537) (lf 5973270537)) (lf 69826438291535) (lf 3375481))) (node (node (node (lf 1400971) (lf 100059182432267) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 1008922871206674484) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 7305586270103599759372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445854497302812229816)) (node (node (lf 12013723795) (lf 14227767320) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 8265096210403906191418) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 891795196571336726) (lf 6510321755) (lf 6510321755)) (lf 3326223)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 9150593986731289870426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 107598678076773038304280644) (lf 107764488405060) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227975)) (node (node (lf 88859811120685952352403462) (lf 8412553061706957799468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 828744803935240200) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911023) (lf 3359103))))) (node (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 8043645201829859950636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 7305604282303086018568) (lf 13758980291) (lf 13758980291)) (lf 17181819056)) (node (node (lf 9887797121270329483274) (lf 105562444922932) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879702701) (lf 1008926169741606964) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 7305604284502109274124) (lf 119311307530437) (lf 119311307530437)) (lf 1007709)) (node (node (lf 1220629) (lf 16643981336) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 9150566947541339553850) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 7453223280784909303834) (lf 6241820749) (lf 6241820749)) (lf 3162391)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 111063023288394) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 1597579) (lf 123151744958475) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 9371900847131911159852) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758922892) (lf 855785093397463048) (lf 13758922892) (lf 13758922892)) (lf 2007267)) (node (node (lf 81605370723245044590002182) (lf 1026920779927552054) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8264979114614571089974) (lf 12282388627) (lf 12282388627)) (node (lf 16577716423) (lf 999900281742016524) (lf 16577716423) (lf 16577716423)) (lf 141304358887647)) (node (node (lf 48930482233367) (lf 1026926274868150296) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 8486457142587358347328) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 891800692518862880) (lf 14967070927) (lf 14967070927)) (lf 3277089)) (node (node (lf 12953329823) (lf 125358016593996) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289283) (lf 134699302060040) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 972885277557784644) (lf 127008828350631) (lf 127008828350631)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 981884780365135924) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 7969885227341442498568) (lf 16040714439) (lf 16040714439)) (lf 2007253)) (node (node (lf 1187857) (lf 1008918476045942860) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 8043735279319965663286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865689) (lf 720657311219318804) (lf 66526426865689) (lf 66526426865689)) (lf 17249018049)) (node (node (lf 14698373275) (lf 102266124582956) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866543) (lf 9150539935839179931724) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517664) (lf 891813892429758502) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309873)) (node (node (lf 11476967587) (lf 139653010145376) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 101166076616740) (lf 15503777987) (lf 15503777987)) (lf 16040681643) (lf 3359079))) (node (node (node (lf 79174032212100) (lf 819749693805658123) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 1008911876090232884) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 828743704692031500) (lf 1794259) (lf 1794259)) (lf 16577781943)) (node (node (lf 792721505079361672) (lf 1117015860944044043) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076626847213796245654) (lf 7822284280641524072506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357895706) (lf 720658410730946582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681)) (node (node (lf 103364831690892) (lf 15033172020) (lf 103364831690892) (lf 103364831690892)) (node (lf 141300197744825) (lf 9371927890719907987540) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 972878686393663536) (lf 15369789635) (lf 15369789635)) (lf 3522875)) (node (node (lf 94569074278532) (lf 7084369473998944649260) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047159877) (lf 134703328591940) (lf 7047159877) (lf 7047159877)) (lf 13503584176538181550126) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 9150449846254446313516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 7305631303900850290696) (lf 14698504387) (lf 14698504387)) (lf 1007735)) (node (node (lf 112711552868493) (lf 123154362794036) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 1026943867054456884) (lf 11879686289) (lf 11879686289)) (node (lf 1098995421161226388) (lf 6272631652368769122316) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105533)) (node (node (lf 14295408773) (lf 954857684640038936) (lf 14295408773) (lf 14295408773)) (node (lf 855787295844221098) (lf 9371972912422530613306) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701903) (lf 7969759136447480545306) (lf 69825498701903) (lf 69825498701903)) (lf 3293463)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 9372063005305799114848) (lf 13624713411) (lf 13624713411)) (node (lf 134155788124324) (lf 118759604682840) (lf 134155788124324) (lf 134155788124324)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 126452897726488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 9371927868729675431980) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 972878683709308936) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 1433745) (lf 981886979388424203) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 7527136373262611120182) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568621060294) (lf 891789699013197836) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140203773386943)) (node (node (lf 48929945329673) (lf 1035944469373550616) (lf 48929945329673) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 8486484164185122619456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587343) (lf 7453250307880231714852) (lf 17114587343) (lf 17114587343)) (lf 3227943)) (node (node (lf 15100813457) (lf 123159530176596) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 134702523645972) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 999907975236288582) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 864793387331960884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510223437) (lf 909801898499457032) (lf 6510223437) (lf 6510223437)) (lf 8121147447)) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 9371900852629469298742) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901657) (lf 8191210134026410508308) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 8043618172539877081226) (lf 119858310889516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751548590) (lf 8486484170782192386124) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345490649) (lf 999900283486847014) (lf 141302345490649) (lf 141302345490649)) (lf 3473717)) (node (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (node (lf 5973270597) (lf 134702523793446) (lf 5973270597) (lf 5973270597)) (lf 15973564586) (lf 3309935))) (node (node (node (lf 1138699) (lf 981879282806915079) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 954875276826345524) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583272)) (node (node (lf 5570207763) (lf 1144050653250650123) (lf 5570207763) (lf 5570207763)) (node (lf 12886417590) (lf 9150449853951027707962) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066907) (lf 891813891356016662) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 2214846491) (lf 17046683700) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 9371954912317672259668) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 882809992917844030) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 125355869642884) (lf 9150404810258172526636) (lf 125355869642884) (lf 125355869642884)) (node (lf 5973352457) (lf 5460866824533992112136) (lf 5973352457) (lf 5973352457)) (lf 1958063) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 9060122648) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 8265060173910305767468) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 828753600028393480) (lf 44535388921869) (lf 44535388921869)) (lf 1007715)) (node (node (lf 13758734477) (lf 136348770959412) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 1117018059967332404) (lf 3691421747) (lf 3691421747)) (node (lf 14564352151) (lf 828753600296828940) (lf 14564352151) (lf 14564352151)) (lf 69826438225983)) (node (node (lf 10256632915856673923078) (lf 1144008871808172056) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855786745484361882) (lf 7822338327135587500096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357382577569822) (lf 891797395594592282) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 123158187999296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1103464381204840456) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 891817185193279550) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 1105972) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 9371954890327439704108) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 8191210127429340741640) (lf 7449731147) (lf 7449731147)) (lf 1728691)) (node (node (lf 1695883) (lf 1144016568389681163) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 1108007568620961942) (lf 7305586274501646270484) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1153061708313116862)) (node (node (lf 10404224882845061103626) (lf 1026943867054456856) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691405471) (lf 9150593972437638709312) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690051161) (lf 7305766427282834440228) (lf 53332690051161) (lf 53332690051161)) (lf 3244331)) (node (node (lf 1335331) (lf 139652204838996) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 134702523662358) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365720617126) (lf 999907975907491910) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490145))) (node (node (node (lf 319495) (lf 15301959780) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1008908577555300404) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 999873891047030792) (lf 1728595) (lf 1728595)) (lf 17114800375)) (node (node (lf 5436088337) (lf 1144030862041055243) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 9150593966940080570422) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 8191246162823429537812) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 10403094669) (lf 136350985551916) (lf 10403094669) (lf 10403094669)) (node (lf 9371806279240076607646) (lf 9371954907919625748556) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140752589668568) (lf 7305793449980110340134) (lf 140752589668568) (lf 140752589668568)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 864785690750517292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094343) (lf 16443179088) (lf 7047094343) (lf 7047094343)) (lf 7315693613) (lf 3424627))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1117004865827602484) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 666609717644263436) (lf 51132995624981) (lf 51132995624981)) (lf 141303956054201)) (node (node (lf 12013707411) (lf 12482723864) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 9150503897146556252218) (lf 16644571321) (lf 16644571321)) (node (lf 122060489244826) (lf 891795194960723990) (lf 122060489244826) (lf 122060489244826)) (lf 3244303)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 9372062998708729348180) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930430971973) (lf 104465953521726) (lf 59930430971973) (lf 59930430971973)) (lf 3522881)) (node (node (lf 10846928735012479320070) (lf 7822257251347178405932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098593280008) (lf 666607517010395144) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 17114718383) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 112159246352408) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 8265096202707324796972) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 747672311913824264) (lf 112713566560397) (lf 112713566560397)) (lf 811059)) (node (node (lf 385035) (lf 918834384642424843) (lf 385035) (lf 385035)) (node (lf 3959840803) (lf 7084387493895012302902) (lf 3959840803) (lf 3959840803)) (node (lf 16577667271) (lf 8781415867995595816972) (lf 16577667271) (lf 16577667271)) (lf 14093884496544365527102)) (node (node (lf 819742003734659206) (lf 136347495333912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9371864829330008408128) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 972878685319921696) (lf 123710025195679) (lf 123710025195679)) (lf 3326235)) (node (node (lf 53330676293649) (lf 139650862661696) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704884293) (lf 1103489669972656136) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563847118798886) (lf 891820483728162884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 12482723851) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 9372062976718496792620) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 7969876220142187741192) (lf 13893198023) (lf 13893198023)) (lf 958549)) (node (node (lf 1433759) (lf 981896874993221643) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 8265060179407863906358) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769429) (lf 6272586620770541846548) (lf 66526963769429) (lf 66526963769429)) (lf 17249067233)) (node (node (lf 12550660251) (lf 1144040757645852696) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117023) (lf 9372062987713613070400) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 828755801064947750) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 3422871587) (lf 139652607492186) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 1103472079396962336) (lf 1630279) (lf 1630279)) (lf 8121032807) (lf 3424613))) (node (node (node (lf 1368199) (lf 16643981323) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1144016568389681204) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 6051198665889813790732) (lf 1745107) (lf 1745107)) (lf 17114783975)) (node (node (lf 11879456909) (lf 1026940571136852058) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 9150620988537844842550) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278171) (lf 999880488116797460) (lf 51133398278171) (lf 51133398278171)) (lf 3383707)) (node (node (lf 12684894349) (lf 12885426228) (lf 12684894349) (lf 12684894349)) (node (lf 175926223028256) (lf 9372062994310682837068) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 972868785957175334) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 55528894275589) (lf 1026915279751774252) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047012361) (lf 12349038696) (lf 7047012361) (lf 7047012361)) (lf 69826438291503) (lf 3408249))) (node (node (node (lf 1663115) (lf 102263641554996) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 1026937269984591924) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 6051225687487578062860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1040507)) (node (node (lf 14161207443) (lf 14630469656) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 8412670162993851039802) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869909) (lf 82470352060438) (lf 6241869909) (lf 6241869909)) (lf 3178773)) (node (node (lf 6375596055) (lf 105565599039546) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 9371954915616207143002) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 107598678076773038304280612) (lf 108863999836230) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511)) (node (node (lf 127005875298467) (lf 9150422824656682041388) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500821782538) (lf 7305586267904576503816) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 17114718415) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p25688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162e322858a8407017c101420b80be082a103c05f040d081602f82048413017c104422380fa088a6e8c07d1ba11236323848c879701841e5411f80ba047a036c05b00d9163e322858e8b1b19142c644918c8e1242245c6470915123e323848e8cf7190c33d467d8c8619f276fc6590cf1378e0218de29b77017c6dd4e819d02018a72bc05d1cad3b2e0398eca9dbb15c4017473f8fa61cfa6e9c0d11ba53b6e364860c9db30dd43494ed780ba061408f471b80ea05e417e871b026d1b46039817905fa03c402b8261037a0aec3684ead82f2015c15d8eac9dab00f406d80668da3084c36887368e371c6c1094ed38a663b4623384fa8f1717ac39cc6bd0d6d1c6e39c871a8ed71ebc3b547338ede1e2a38ac7eb0e291b5600786d50e653b3e075812102251be60c280c4814f029c37c87cd0f5a144a39ac735042501a602d804100d13b3637c80a69d9703b409b47058f9a1c120d2cea303493b261c3840083f707ec0534e4d84b639323bdc77b0f131fb43c44ec7851e0312762c05f04d2031237dc17900e61bea000c2bb00011bee07882bb0e8d179605386fb0f5e1f3c2f24ec38116093a37ec6fd014d3b0634b83309d7f122426c411580a6049408a4e6986b20a4a0d0c32703411bce37980a683df07bc0fc403580a600d40314e55824a033c12a800086b70d6c14146e9812e0932000c05300021ebc39981f70012000c72a400180a61ba4387800083f739a40fd47698f9a1da238cc70b0e313af60f481eb1d77071c12547818ede1e0275cc047047e3ade0e381e68deb1bd40534eb584da1812759c0df05253a0674081a09d630a341254ea5824a3a92757c6e50ddd3ab60788112841f01d41074e978c763a5a755c32906b93aa60bf817d1c720c04753c8010ebf1fcc3af4ea580a6033c0b881a102263a8e38587248e731f3439c424581be09141494ea18fc21dd274fc04702d11b563d786d49d3b09a41014e9b8cde3a6634587df0fe61fc2338c63b08b2131c27f86708db71b6c3ce4e978c9619ba3d1c7f30f4538b613d85db0c0d1d76716875c8fc31f8c3f04e958df6029a3cbc7f30f2d3a4e320812105613a46320829905613a3e14c82ae9d1b06341ab4e8b8b76373a744c29d065a0c023fec7ff0ffa38e2743c4490a6539f63208e7c9d0b01740c882d1023d39f614c8e7c9d07015c37c8731014e17740fe4e5f84221cd60538e5f0e691cbe3ed872e9d031c94372c7db0dc9374e02b8dd29cff015408a474780aa1d1a73ec2af1c460c0273dc7ff0eb939e606083569cef19041578e370cdd39b639a8e6d050139d601f8de29ba700cc03146ed8fda1bb23a0c74105011b7e311868b1ba61f5234ec6df0d3939ce3f687349cd339a43974e7183620dfa737c0571cdd1bde37b80a68efb1f6c3be4e6f837a07e2000c0630002044a736c7ed0e85019601f80649cd739ac0534e679cce029a385c7db0e1539ae3858e698fb61bda733c6f90e1a044a3a3c0a70dee1b46368870b02311b5e36b87468e0f1fac3834e658f9a1c6a731c17702251c5e3f687169cc3029c38b8e5f8fda1bd272ec36906a51c8639081a28e571cac3f587209cb702b41494e59814e1bdc368870b0229395e079811e9cab044c0318e538e0e1fac3704e518e461c063f687009c9f1b5c39941ef8e66029c36b86fa83d307a400b81ee829f01ec0a74e4d837a07da0a7c0fb029d1d0605387410fd61bca725c0ad015e0d5a035c05b00d5392624481109c8f192c34d8dc70cd9391601681e69c871a6c36fc7fd0dbe1fbe3f7868a9b9301ec0a743518c9637221a7c351017e0d3a3adc6bd0be21aca36ec6dd0eb5388e711875c9c83191c269867c83a3073c0e886388ce311fc3ce86710db71b6c3f34e3f8c8e1a4a71ec08d084d38ee32685bf0cd938e63258e269c2f385c3ae4e378fbe1d2e3f9874a8db31f8436c877506b938a613d835c8a931a2c2a48e290fe138d633486798c861b0c33c4e339bd600ba718c6530d3938be0ce835e9c5b1b7c3b8835e8eab1ffc3aa4e2b8a8a1e5c714c7f30f65389e33f869c8e9b1d341af86d90ee938963fe8e238ffe1d22710c2b11bdb1a2c6f6874c9c3f18ec3384e1d8d8e384a3ebc7d70c451e663f187989c37195c35947138db61c4a70cc7950f431ffc3d04e178ffe1f7270ac0e50525384e32186789c231b643ac82c29c1f1f8c3a64e0d85220a240624e0b8c4e375a704c2710445381e20484209c0b15143dac7e10fc61ed22c4c6450b11380e329832b0581380600a802b076d37fe0e481c7062908f60e3823d044537f625484a5020937ee02d80e300c912de1ca84b69bf337e462883d7188d37e66f98c5307b631126fbc31b062937d6360831f0d2537ce1f683d5189537c6030866507951c363e6870c9bdf1a2c3df8ded8fc61fd26f5c1c9039618e26f4c6050c1a09b46f3c4490189379631686330965378e070806780b6019a25bc07f087e1042258c4b70c5e12c26f0c68b06ba1fc43f987729bbf193c26686709bbb18a46edc3230d2537663148dd786421a4a6eac4e30d161e846e9c7ff0fdd37460e682229b9f18ec337857f1b9b1f7c3dec7f30f79372e27e84e49b9319bc34d8dc78fba37163ff87fc9b8718ec32786709b83118c232802e9b7f18ec3388615055d36f6341829d064e0bfa6ddc1cd04de082a336c63b0cd9) (q (ReplayFast.packedGroup 6 0xc527e3c64f0cd93f1617a865b030e06d426a86c50cfb0bbc33e44b180c212c2163c0dd18e10afe15f8615058d3f0e02581109f8316b41054fa984d60d32776c26b05251bb611486ed1ba539ae3db87f4807700ec7764e5980fa09c40624cbb82023722376c6ed0dc5083e02a8e58837706ec116820e997310fc7d44cb7997232ec24c8cb6822f05c473581169f7f0634185827106993ef670787749f770ccc151830e9f73025c0b54fb784d60d5a7dac5610afd3ece32e8fb18d8619ea7c7c5d51f1d3ebe13883549f5b1184245423d84e608f27d5c6431f493ea61ca83ca9f4f025c12743bd8566187c2c143b5876a00641de4fa58d861a4a7d1c049083e3e861c783b69f3f0a5c3a982ae9f3b1e743fa4f9b833215627ccc50d09fa151a7cbc46109193e5633f878c9f271e5c3de857d0c3a11f27c8c5071f1f0e9420d4f8d88be13442464f8b88c2123a7c4c32906053e1e1d6848e9f0b19a425c4f838cd20b927c0c6c90ab93dfe14b832b05850e46319858b0b12013c1c883b69efb117c2464f7b875a1632790c4091e413de63b08e0f1d213dde36486929eeb086c6fb4f738aca172a7b8c1b106f53dbe19283109edb102427a4f6b828e13da7b4c569005d3d9e347860489cf14342734f6580e601dc79a84590f4a1e6423f4f638c96387a7b0c6cb0d253d7e0ce854c9ebb0e742be4f5b821e123a7acc5690ace00ba7abc4bf08fa0e742134f55828e3d4e23384f69d8f0a1c7634f3589fe3cd27a8c5f70bea3d3e0d7855a9e9b17dc0624f4b9d420d7a0d7c1af035203127a4c1990ab53d1e192835e9e8b086c2e64f438d16183c70f4f418aca162a79fce990cd93cf610d830e9e7717ac3594f3985320c1279bce991c3d3cd622c84e89d1b09c41858e8c8eff015c3bf877d1c9e1bdc00381f89e6700540f34f31809607aa797c7070dd53cb632281ea9e5715ac2e54f298a4e3c9e23384f49e4b18e46f5802f0ace07b2791c17d0576044a790c4670a3213d2744c2271d113b960ae8ee49e3f057c3494edd8ae63b7278ec5a30b5218e2739c15f1dc91cd6290855686ef01d412e82fd0e69084e739821286df0ddc1b786929e37117c2454f1984d603941b482928dc31b8421786f286db0db43494f1782ba1a4a78ac193023d3c4e30186929e2317fc3584f0f81c638c2786c01500cd3c2e2b285889e1317ac2e74de786a60d5418e8de69e0f13f43ea46f980ba1be2782c5610b053c0e17e8179026d379e15183148e530cdc0624211832a379a0f0c1bb04221ca40f04f018ad6174277fc5ed01893bf6191824c9df739f41dd4ef98a0e1a2a6f3c2791bcd3bde2b285d08e031c040854ef585320bfa2a1c5430345003e386800e848f091c3494115822a1b82779c02d07713bc6373872703453bbe29e81a31d473a8c73f4eed88f6042a775c68f0c191c8637987208e3339fc38c81389dd31ebc2f14ee7803e079a772c5550d251fee223838d07951cde3fd87369dc719843584e578322395a770c70d1cfd39b61298e6c9d9f37bc2c141158e0e0452764c38d07753aa63858e7e9d13094c0dd8e6d9cda0842741c68b0eee0d7a73ec393072218e2729c0631ca6398a354c2790d520d5272ac6bf0cc214843584e478dc21c1c73f47298e521cda718c03f00cd37ce3fa87b70a89372e3c887f48ddb1bb404147ff8e621c3408c47fb8e5e393238dc2130e6e0ba6385811881db03b438d42e185c218c417447f981e204620f7c05703dd07ee02b81fa8d3b19fc34e47f784c63a0a3f9c1771d511c6e12e871a86b7095c1ad47f180ee3b2237dc2610df50d4633f83508fdb05c4767411582e204523f5c1711ca91f8e3418e7c8fb71a0c74447d78096079a3e9c67f1c8d1f4633f8e308f9f0fbc6f9406380a6018a275c68109d5139e34084e689c71a0427145818c7a16022c1c63d0b0504de039813683ef015c0fb421180ea084209cc073027104ee039813a810701c404143fd80ee0ff21e1c059078507f602b81fc83f3015c0fc411980aa046208bc055022d044e02a811287f701dc1fd43ff80ee0ffa042c0710109021e03880868567190415942b18c820ac215ac6410569120631f8480890b18fc24244838c7e120a23fc63f08fd0abe32082ae842701d4109440180ee1002337c63b0cdd1a6633f869885ff1a0c17f44e98d0213a2272c68109c91f363408dca860b1a0c18243038d060c0a180c683060119ce31d867288fb18fc23e469b8cfe1a6a34fc67f0d3d161631e85848afb18f42be457f8c7a15fa032c05d00c91efe3f187d68eb31f8c3ac47b98fc61efa3c6c7f30fe11e1e3f9878c8e771fcc39d47298fb61ca2381c7db0e051bce3f586f28ef31fac3c347778ef21dda3b3c7790ecd1d4e3bc87528f6f1ee43db47a78f721e9a3cec7b90f391e463dc87908f931f4c3e4478f8fa61e3a3c2c7d30f091f063e987c08da71ffc36947c78ffe1f1a3b7c76f0fa11ec63b787b08f271dbc3c947af8f5e1f3a3d6c7cd0f591c9e3e687268d9f1fb4367468b8ff61a2a3fac7f90d151fc63f8868a8fb31fdc34547d58fea1a2a311c7d90c451b4e3ea8622801f1b4c00746cf8d9e003a740c0cf00a63a02726c0571c99398e07880551cc53b2e0b78eca9d3b017c74e4e8f8c823a3a720c65b1c81382603e8e08847b01f411e441180fe104204cc0790131) (ReplayFast.packedGroup 6 0x117c7c350b58cca425a76cc64b0d3134a6332856b0b71332e20485ca822f0aec130811682a70bb40a984538992132c418415380c20fec02d805f183201745ff844d08a602e40558ccb181e06d41b28c3302fa0aec13086fb180e054c0a88bf117ea01c4075874699970bb403083fb00b6311c26c805d17fe113c62583e318763afc5fa81211062207c2e083ad1055313e04b842687f70f641eb844d089e114c02d8c3107ae0f6402d82ed07aa31541e68c411d7e2fec6658e1d017a02e40558c4f0d961af40da85331a0604841fd4c4f85da332c02d83d707aa0f6462a83cd1882387475f8bfb01d6017c60f8ba7017a02e430286931152340c0b881211a520fec13085330d5e30e21fdc3d707b2016c17683d518aa0f346208ebf17f638745d38ccb017202ac1fd8d030f1322a476c81b487f705c426d80eb20de39fc605870909e21e241fd8c4e8b6f197c2db50b3865238e2858c31d06a50fee1c383fa9017014415d82611016045a857c7df215b1d2c157502ba05619ca855c6cb1bad34a6404820e99f7333c61542eda016300c1768cfb09a634a2851c06100b630ac1eb8c30a073018402d90389a5302e405581b500c2016c00e8011022234a46818e1d024240e65fd83d717e93876030805d00b630141eb8bfe9a53018402e83f107b233f40928d2a9a07018402d8c1507ae303a67dcc0319d619dc176900b017202ac41281b5089e183440f84d3017602ac149801d002204447dc4ceb8d8640e266fc31d2145335e27e869c999f0f641f28d789997018402d8c571b6e0fc46244c5787b20f5c62b4cc58212121261bc06100ba0f6467c81251a51307632d8e1c982740841574bf9817a02e4030805d17f214ca176c2ed1807196c33c4bfd80c2017422f84b497f3119c25a4837985e049c5fe42ed906e0bb23ffc7ff03f9216600e8011022120de269849b106e2162176c4d305d922a605c80ab064206d2176c65b1f62203c32d806100ba12e4319805f0b6a0bb400e8011022222a46658123024a3312454c05d00b6300c5fc8c1285db307405c80ab00c2016c00e8011036a0d941768111199e312462b8c371151333e0308ccb0246333c66f8cd7057622a62cc88a89997018402e8d0307be33ea5fcc12117f130de02e805b18060aec61b4c1d80be017402d801d0022307467581230222332a854c32b0fa2429e1ae90a58eee201a7dcc3231f71428e0a381648b6f018402f85f10b6d211e1ef8cfe906f20dc4078061003a004442381110212334c850c3df19b52166030805f00b600840088c4518a6306c1e88599187a134c42c90970775427e84b882aa13b205c747881aa13707bc84cc00d0785425e030805f212b158c2da50938b8e17242d8509184aa07ba847c2a306360c42846c26303f1422e2458110a113010c0355087888e0f2a842c6bd1e21420e06080b1036942062fd856b0b6141fe20f907d871e104283dc6630d6513be2778dc8a0f307441015077863a1a4a09dc4e102753b060c082651d811fe60bb87f8a0eb01540bf8e94a0e7096c0fe411982fa0462838c4031e5141be0bb80f102421c6280ed01d0bc141b60ce906b9e9619ca834c5c30c71419e191816702d603d46e450658a421afc26885569f770c647dd50638fbe1ef42be506186321a4a82fc5f10cbe1ac282ec64d0cd9416e2ec8418a0b3117c82bc6690c7141462ea9050a0ab00fc03543bd87460ef4240861d0c42160c81082b0877b1e6c3cf87c10ea60ef2159c61f0565401e3098615200d3fee331833b1ff5414e23384f5197212e2828c3a10b8215f2827c1871cb14136325866c847b159477b823d0b95412e2048424a093158c2c447918b7a15842ea857d08321e443e14fa18b1616240278fa0a08f159410a85cc883b1f643c7841ca08b19a4257504389fa143427150418646025c125503f86560d7a780c07f00fa3c026f6c6411bd940f63ea8e0f055d1d6e32f875aa0771b2c30350398cb619ea81bc5610c7a1b7a379c25b0de540d67358546a06340bc81846238c4640ce3ce847ca0630c84806502f864240a2816c5db0d3540ae3ef874b1d2140a63238f60a04f0ac4812c7530fd2387a811c079002601f401281eb049940863e0874e9d630c7c758501f852e0ac2809c32100f201ec809501d8f5e3a5280dc63b065a0d426f6cded1d1d40663ef874b1d1d405e03f80790845405603f807b0a3a13e2809c1b102cd402e19086c78d8e402a806c0790046004c03d900ca0231304807c45908fd40360888168a017190c349500980fe01ec7ff500788fe401615890038ea61e7a800c07900f6059a7ffc46109f53ff603c807d04993fee36086b49ff30c7c03c801300fa00946fa8f2d04993fde3ec87c10af93fd6009802503d53ac603c807d1d613fce03f807d1e113fc63278ff09c2338444014fef9fde0b0a7f8c2c31c3e3fbe36e87e89fdb14342724feb8f7e200a7f4cf9d08f93f9e2f5860a9fcb18ec33687df1fc71ef43c686170afd3f6e1348fda9fc3012404c4fdf83a6075431c4fdd80ea094c74a4fdb838a08123bdc433070e0f0c3bd84008a7703941b882928a2b14ec28a4fd98ca21a6a7ebc0e51fab061c0624fd381ca3f460c480c49f9f099c11b81c704453f361af87730eea1d2c3f08dbe8ffb1ff43ee4fcb9b9a19ba258c05d09613f2672c80c500f6))) (q (q (ReplayFast.packedGroup 6 0xfc437686e301d612c41ac8107017602ac0308021002236941db8fb905251bb6030805f1ab51b8e030805d19f912c60308ea505763662116c15f022e018402f805d1afe356467b80eb045a0d641b18bf51d4908b6083805d00c233dc075812b019e00cc05d80ab004200441498fb91b620fac6cf8063076e1b8c2388700822b04546e9422982be045c09582290d1e156c29a80cf0066018402e822d00c61b9c39381a302e205bc670422d8a323c5a114c22902be045c116812b019e00cc05d80b900c2017c02e8d5919ee34540b88e811ca60d6418e82b705760d346cb422980c205641148cad045b054c4264229822e0564114815f006608b40a9805f00c2356405d80ab003e0c7419183210446358425882931ad512c609580cf00661bb2116c171101508a6030805d19de33dc63e81530176018402e801f063a0c8c111887319da08a411684b097c32f841f58bea89631a440308bf1096234c2623c0eb1d512fc60088ee6896302ec055836d0525057e030805b022e30ac0af8c0f0962311429a805b00c201745ff817101d6048473f870b0e4a035c0d144b180b6018402e8bff022e30ac0af8c0f02e203ac0908e7f0e161c9462280d70346054e29f8152819300dc064808482bf057c454805b00c22e84258415f80c2016c5f88c4700ba2ffc2a88c4902fe057c0d882f697e3018402d87cf1889057e02d8061188a1544624842f0aaa017c60c8ba1017601440108011003e135c66a83b70d26104c0af831d06462fc41118071006e03340428c210de61baa67ac633091d0dce22f848e822f0dcc08b8cd580c2016c6688c3b188a0f8c6254cd190b231041e68c5297ef018402f86650b6921661eb8d129017033c3c94117822e0fac1f2880b19f11fae15d87ea8f27049477844b19eee42da08bc80b06e612c408b80611af233445f08d9f07e221643c98ee51a451e4e0308d9f085e017467a81250f2521660308d9f085e034c02e8cf510b2349429f812510492166030805f1aae017467a80b9015606d41b2815119a9202e1b983d307b20f7c6d4479382fe12ec29a84d509a220c441086730fbe1e5c240845d08b239fc28987b10e21002e02880cf024a2024418880b001620d21b9c4b1003a0044724837287171e5c24043738f260e2c850885886db0dcc1b6485980b62fda3c9c38b00b60f641eb8bfa8717018402d88590715115637e879308a942fe3d8851290b3216425846db8db619ca85cc06100ba18cc31684b89e2f02e400e831d1b913abe3a982b49b4718dc31884b88963045c28484b08017002c3e94ba580c2016c15c8df9174a0f546294be59d5e00d215cc3dd05712e96030805b1bf2315215cc3d907be36e208bc2b9022e368c5d286c921720f4c1ee8be51e2d07be0de81ee9de33bc403150bd8bae077415a90bba04216125f2cebf17c942e66d18ba520c301842294e6f84b639ba000c17d00012e966d1811705722e94364805b00c22e8478b4ba580b641845d286c91e2d41861ea86c920c1427e3fe8e96a0c3016c5d18f179e2e157281cc72f03f1409632b8e129d7f008400886470c8a0eea71dc01d0022191c0884db5828e0a8c1884db389fe403a6d1c2b91b46045a6d6d0251d21349669183d91a49216624488589b47134442c4117822e21326d0c7df0e96407a5fac2bb1b2d114e22983ef07e236d2229cdad07e636c215cc2b900c2016c1c5cbf519a60fc466c43898fbe1e5c24242b985720f6485042bd8cb613543628e128573016c81c8bf6837f07040df86d28017166c13186f70efa0f0c005838b07121d1c15e82b90cda1b4c3ee411780b614d40a9811717ee14d4176811700c2016c2298ba1185642ac17b4d1387a230f25fec8311c3e38ec3398649105e170484f4453822e114a5fcc5630b15234e319862d0969114e0a982ed00b6234c2298c5091a7016c0a982ed1d7e30f41e88c528b6f15842be41179a26054c176811717f236846d185b7099212f4469866517f9368e1ee8db89b432fe41768ebf19f20f4c6d44cf980c236c25fcc06105da01741f983eb07be36842db8ebf1b4633d424d8125212e33e22dbc0611b6616dc3328bf89b43018485c41179a26054c0308da1022e0fcc1f59061217336b417680611d7e2f8485b8d22a0c30fac176806100ba42e475f8cf5024a418285cc3f300c236b2830c8310b7e20ba08bc2ed08a6045a82ec6cb20c1045e0308beb00ba33f402f8d5b1b6e0bb402890b71a56033c092882f1062202482e864d0fba1f9c6e287b70a8a13f44118529106a38e434c85dd022d36860a983d307be36846d450b799ca22a47b04da187ba0f7c689815305da3afc6dc4d1382a642846894d958e960ad2689c15300c2334a67cc8310b8220aa672c0b9015606d265bc3f307ba360a61bc3df1b1d203e1e98d7a87f7090c0f3415380c2016c1fd815318560fc46c14375810a1bbc372806282a7054c1f283ef07f60bb4030805d101e32dc1ba8c371d7e33d40928d2286eb0bb405c80ab115206d41ba8cc31c7e368266acd950df6344a661c6450d2532de407815307de0fec176806100ba32dc6618cd50246339467c4cd587f6054c407805d07de32dc66182ed00c23354672d0b709b132de0958125196d330e030805d19ca048c66150b78c8e1e2605c80ab0f1136860308021002213641dd8da09f0f) (ReplayFast.packedGroup 6 0x400c15a4bf78cae1ad25fac32d0fb62fc6753869a97c311fc5d2c6210561247e33f864b1e6d234674c8672915312fc260891e90e71334836485982ea3bba1bbc17906ed00ce2dd80328f230e843c84515885e14523f9c67f0fe521361ef8858908f13fc808413b82f604ea41ac64720b1139e1358fd686b713f4273435181aa0d6a165c63b06a1073e0e782ca8453063c114483184ee3f02417c32b0fa120ae27f8f648fdb01543f648258b36216a411c63b1bbd1bb636086ec89df063c27748218d76409240fc6bd20bd206e35d8e1a903309bc6e8480b828e13e2404c1470f9f13dc31b83148f6701cc03a8f388f63112413980c48f1319fc3ec478583ba08d2380c1b10ab51bce0a3854a8ddb0cec83d46df84d20822367c029002a07aa165c2cb040d19de31a85b48ceb0d947e245958892065435785328aab06f483942b9857237e2229c2b918a61f3c62a42b98572114a2a8c66909520b9a277c10309dd07de0dc826103ed152e23084f68a8b18e473e84b18ade00ba1fbc35706aa0c6418a42ed820613cc6e44229888213c429941bf8ae2101c2e5415381ca06d4149811786463dda08ac0f3059a047a030c6650b61017e10d824880a309a410240378baa15f2019c64d0ac2418c3374021852e1b7a005c59b21190006005800100ba016c70e8c0080030004005805d07b2211a005c00100420f4c1ec83df001636a2010c0010016016c668401189fe116423e400b806e000408b810700b6002c01981230022304475f8f8d216d00460108011077642d402f805b00a201842cc8c1a80c32344084889280a3016c62940338dda00cc26982290dda00cc33a800b006e0e7425d806100ba208426a882505da140c28484b908ae11f43cb87b30a9900ce404800b006e0e7437684bb022e03ac0008021002220c431d81150776136441086f31c3e1f7c3f287dd0f2e1e1425888350cfe054c84b882f078216fc1fb803300a205fc0be909e80a3014473f87090d9e018402f805d1aba34b40df855108ae12e20a9c8310042004408a83bb0de61bb425d8ebf09b2387c3ef874b001600dc31686650b1620bc38085bf0d2615546964115801600dc37684bb022e03ac030805d090e054c4128bfd0fbe1f9c3af87b70a961534284817f022a13f425c8709104619a433087171eaa206441a81390fb6206a005c037073a1bb425d811701d6041c09081710b2a14d433b84d910622ff43f28e7f0f0a1c34373800b1f0e20ac2e083f70066033c031400b8b2a045c09086ed097619dc5fe87e70f6e1f943c288310c7614d426c848702e200dc1ce800100c2017c02e881f0a0a15142848439217212e45fb86690cc220bc41a85bf0cfe0fdc0058d5c8cef165429a811702423afc1ce86ed097608a4030805d0042004433a867705da142429c84d3217212e41dd88210b16115c23e879f0ea61a4c380c1d9063a42722cac11702421bb441284d5022e04844128171073a1bb425d80eb00020084008883102a60eec4108e7f0e221ec437985951c3e10e428986ff8fbe13fc22c86fe8de719243269097105d16563768117024220c40a98821004200441dd880902e200dc1ce84bb01d60004030805f1c3e1f7c3f287dd0f2e1e146e284b1106a389c34c85db08760994694820f105e033c2ca83f68963018402e86610a42425c25c905308ae208c27f847c82a7021408b40cd8d32371c70f4037822e00dc090815301ae05c438040bb8372424201bc00107b208a401b8d031d7e1e2201bc03700020f5c1ec8ebf0dda016c05d8bf3036212c201bc0010dda045c1148107006e3e3475f90b701770f646814085820e3e3201bc0371d7e0f640108011076e202c20980cd00e20f5c21680bb00be016c028801f1a06307c2aa85510d26315c0bf8323063a021411186eb0de63092405c4d90cee340c45486928f271b6433947079cd61532371c1710dc51c160f3858c8e071af43584701834605c40758ea28dff1e5c23e46ed974a0002371c0d5041d1b8635e86928453016c11490a3185908b639281a2845300041ef83d91b15057e0b880eb1cfd04560bf8e7e8003057c03080011b060fc46bf4001800241840af4001822e057c08a822900c2017c116812301d62024000836519ca154437083f11ab235ac6d78dd302fe391a370c12300c2017c0288d5b1b6235b46db825501a6374c0bf86e0800308b4030805f0dc6356c6d88d6d1b32095406980008dc7018402f83f11ab235ac6cb825501a20002116c06100ba08b2114c2290dc51b9637283e507d636c2372cd9f07e23692371c06108a60dc405d8ce50aaa1a4c191853a896339cc672422980c23afc5f04115822a057c0308d2700c20fc4695411582be018402e8229022a05c4116ccf707e233f208ac15f022e04ac030805f00ba08b46ac8cf71ad603ac08a422d82be045c09580cf00c2017c1f8815303461c94372822d1ba6356a116c0611ad908a60af80cf022e00cc030805d045a054c1148cef02e21e4a114c22d02a6057c1f883e5022e04ac0678033020e02ec05580610042004437180eb02e208a41b181a30e4a0a4c3818fb9021611c41db8da482a714d40a942298452057c11683f10dda045c37180eb0256033c01981070176018425883590e0211c4085816b0dfe1c1412287070dce3c8c01a8d368e03045c0af822d07ca)) (q (ReplayFast.packedGroup 6 0x1de63bc86eaa32f1af435949c38b76270a8cac3a10065400e8018482a32744740624b7f8d8638825b7cb7f16dd46464d2850113713a6614b8e98a31f07744ac518d863a3eaa5b3c50309fa2d9a8c5c13502c946262698f7c9c43196c2698e129b6f184c3e64799898204243ea8e210f3236da8c3c50302123aba8c2c39d0b052b1e2818ac6a307140c87451819c4a41ea39ec1dd0e7a08d28bfc50309fa2d8a8bec50309fa29ea8bdc0e102d545e67de82b096c31e945b05177a042160a7ffc1471ffd45d60ce8914a2e7011408851718b12013c0f3516f9c3e371c34d4911833a24428b6c4691e2d247e31d891ea2d711a431c4e2b873e113c25e8e2b00211e963d28799002145a65a19005809205a2423c109200a211a8b3c39d002145961cf8fe8a2c7162c2c48e45809e39141db4faf862a3ebc18851618a0a140c537515f8f1a200434f515d8a123d528adc2770405456626390cea2af0a5c1614b4b833a0d825a0cb4b1681455625e839f089e11f420c878f0f3538167028e1e96c311643e64b4382ca05a406e809896832d0c28284fd16812d0e5a1850116c13d0e7a18753055e186c30a8f369fdb11647f651538b7e26ca8a8c3a90b19453e262893099a3024c668514d96de1334499514b852e193c16051498c8a41725bec50309fe2df28a3c4c9164545163268a9aa2872df422c8b6ca28344fc54984bd150544fe26484c314f924ee28184ff165524c649d84bd1261006e03d801b226535e627f8d78a27b44b41874b6589fa2d9289dc64b0c9e193457051398882110c84e5137863a44a4188818702c9234631d88d0a26b141427e8a70a2670c44189807d225944c603d807d062544be22f8f16a00302a405981b5200144b615482ab005d44ae18e91229c431904710512982ca05a406e81b49e871fa47a1512784e61aca085c10b1ca2068a892c6c106721ad2891c6450dc144863259026a0b7372c82d511f889e416a88ec1ad06f93a8e22b86211d45429e853869aa21f117c8874c7d820e31f288dc64520ed3a8e751848e9b4304d4274473d9b421cf288cc2a3068a0c4288bc2a3068a0c3a86bc68121ad427635d909ca22b3a5c6e7cdcf0fbe187c8564c138c2a304a6cacd950ce5444e2eb80329f3f175c7cf511183ba2542887c4d309154436179837a9f3f07747cf510b8cce15bc31c510983ba255a543ca730a022a1a548ca9109fa2a2a883c093075e109a380c6cb0e01441631d8f36a207440c58d85011655440e27e85051631440635e90769e7f18ec79f50ff8c6a0c3a87ec2a3106943ee02683b8a1f319942a250f781aa02ea2a0c32b21ea150429b835f214a1f4287ac32b1b863b9c3ee85391b8a1f42879c46121e3013c025848ea1df38e47b7c1351edd3e7e3208f9ea1db0cac6f050eb8d8641da564c6cb0c092b1e56384fd159143a650e84fd143d439e320878ca1cb07744d846d98db219ba871ce052099428e13d90a2a1c3175c3c65033a0661f0a86fc1dd1291437610185b888ff042423f50db8ea6434a86cc4bd074611f286bc4591fd143561d28f92a1a7185415750d189fe140c5434b4b89fe141c2818b4a96ff13fc2818b7ea19f04245f050cd897e2b52865c6310c6a16c281ec6412079432680284848f8f1f1c3ee4f4783323d1a863c5d7218b0774745c5610c9a3a2a861c2970caa1b4a860c4bf15213da62c7858b07623da285cc3251c5142de2ed90909d6b3ad430650b583b2162a7f4c63f1fd142be0ee8fc59f8a370a836c31d028e41b2851c19906c142862618dc2a13b195c35850978caa18f42dd8e9aa0a71934829509184f618227ebc4bf1fad42360ee907b852e0aba404c31d10113abe757868aa0e71b0c3024399805a00641cc506d89ee418631486929f3f3e7c345470586320a8c199831087330e641c78704a00f09ec1244be1a00e2f8282fc0371b9a4132612cf9318494166221860a8f23113c3c850538b7619ba812c7510ea61e743458619090540462ea8032974b2e942414fd78c823cda6f7cdef0afd3f1614b90ae9f8302541254f9d8cca18e27c3c5bf13913d966ca8e1e9eb701fc6e0848b091a0e3c086802e9eaf132426789369e7303041aa4f238c26389a78bc6610c713bc61d78f5a952f18ec31e8a969ddf1aec5fb4ee7865633da772c18d06a53afe09a8f389d5300ac00c81109c9312fc72486729d47041c1584e9982120ac2338c1090ce13a0617b8bc49ce7194c195869a9cd7041c729c13502d139263ef87971ead20163d388050d31391e36486049c6f3b1c3054e238cca16e270ece231de9386e1948e971c2e3bd270cce911c6e3a5a6fcc3991bbf0e3c2c44dd383aa071c2c54cef99de200a6e8ce250d352f8670f87df0e961e5c5f04db78c4211fa6d7d0af0ce5315e33f8c569b4b3e742414da19c1e0ad26cacd950fbd367e22c90429b2f00bc155845388d618e215cc2b908a535e622c8f351c3211f26b6cf930fbd35ae08d8d6188d604126acc50d213d355e2e0909e9a6f00640f54d318d92156a692c6250d25348e05f81b48f6b1ed43394d159e72388c7474d138ffa387a681c04f084d33e66d08dc299ef3d2c6e14cef8fc23a5a676c63b0c7e2a0a670c18301893356146903a99a30ec42134c7d83b20ad262bc78d0fbe3a5a624c3290fc530963ef904c98231f7c3364bfd890a) (ReplayFast.packedGroup 6 0x33ce6c686971b2126062b385888157050427b401f99e60eac1d6801f009201e44c08fe10aca02ac05680b1225a460420891c4a3030c740a388351f5d45be08690f9828644da7f7c5e91ee53e8e40088030f2e1f847b191cc99e747644c0c7cf003d091e3258fef1ec503764cb850d1329007e32280dd17f2007c36482471301007e06e801f044a43e40248fa3003e08948e2401f81ba33cc00f90f9875a3f8406f8eb38bd2182200fccf301ba2fe4024864503ce00b41db808d1d660a4c00f4eb397f207142b185f3237d007e0ec839d0c12176c00f845708ce3acc4ab91530c96387c06687df0fba1e5c6e2916f23021a6a759ca3f144e2b7c5b38dbf08f9007e02481e7039200a400f807921f133ce06e856317f208fc02e4ab98cce453431c489991322ae2449ca9d17fa2dda06ec0dd044a224c36489818c1a3ad4759489381ba08940248ed50c8a476c1d683ab1fc202c406f83cb0c1218342ed868f0aca47142c5907f03b2079c2308deb057208941fc804909122d0c09a839d010233cc33f89811126475419487e312d9475653691d5166d224e5868a5d11262bda4c0c4bb0c920e740408e1f0fbe1f743a587871b8a1a6c4c083291d1e257a8edc0dd044a47660248fa32389475e54280111519475658e88938c82224a4c0c981130e1764282841a99e7271c4b7898f1356190434188938bb233ca07cc0f91125474e23084f499e7141467951d1898613244d74b6f96520ca45804b6796ce2dba8e7c2e701fe18e28e6c9bd002226d270ec7df0f2e38744db514f815e02b41a940dd8092453c06e80df01320a4c20f82671ded472e1eb83f11855471e249849b1bd50ff6334845281bb453c30491c71f46107c2e1858b1fc202bc056835301ba01240f380290392071476a8957106a0bc408f83fd0b7e25528e4c5d10bde088a8e3d14f009247162b285d11d6e162a8a6c2a52299128e51a84bd1449125e25184970c7146064fd8329141145be8c1850d08fa28728a9d1c11261453e7a0823f0b0e017602e85cca29b0a9c017514784ee081280dc64b22dd2cee6b18d9d05fa346a588c6990d3e194458883291675033632580cc9b0b15a42c547798ef244a255ccaef065a2ae2498d14f1262132c5b64d69828a13ea6b3c3291c4e3a9c1814cf3889e1072553c66908d60a9c31c40cb80ba1f3c0658f410d863f3c30647eb8d362a9c34c43fd9a4230c46798d771ad21fac6a840cb864617a402e8219042a01f42ed87cf0aca032c2c4858b009e0eac0ec823f210e0ff425d8b31800225fa1fec205075601f410683fd12fe016c15c497f9b8200bc086848c87fb15943228489090e05ac0b48183026a3b946e4810101f618e432482f705c20ff44bf8b31131a25747e2897092ff25bc68a898e87fb257c68a897e819719141918f770bd201742e387cf0aca08942c4858b047e013c1db838d07023f3c0ec820d09b2032c5738adf22820ff4652cca5102e2c3425e8b00994b130c8a943fd85ee0ff2065c04f076e0e047e782f7010f32946b38d851b12032c20b842b010d3e164e991531b7e387600889be9b7f1e7c3ce87530fce36fc4b743899c3e0e248a94d878a1233ba56fcadf1953130c8a64b8b99522c02553ce7306522a9c2868aa497071a7c7ec8b830a1a2e2a654c39f15ed1bfe33991c50dfe471a5f8c09708452cc61948bf106052b9e5738b29097a2cda573c4c3228d2b7e5bb84bd171d2ace3288ade81f3413407c87d29127224c82687df0f2e0044559901b15d12ab619482fe95470134088489986560ca455648939562406c573488f823a3e12394cb310a1a2cda07cc7290fbe0ca43cb8aa300222a9207bc0f701f218e243fcd8707fa0e1c6c14779831205921fecd871b0635a46548d8b0866032c20b808787fa1de4043486185ee0b8a41dc4690735205e74783291c3902e60da816280bb176c3e783230aca19142e8807f088602e42c4858b071e013c0ec81e30bd217bc1028fab10fe1044349860304960174045802f018a0514237852b09ed017640b883b05ee0172420d0191d2d20ee4308841107622168c08e7290ff0c8c7899040902f223c43f8899110a224c1948fd9100e1ddc1af819d102d0dde0de837681730c8c3228f7680bb017405c835305c1419e0d780c50116419a8a4c46f09ed45162618a849bbf19bc74b91448f9f0c8c2b2821b0b9a45246ef81470f9e0c4c13c86af032a379a6efd1c90aca086c2e685d10886377c20851c98aca086c2e6911b0c064102677ccef1db1471e6d78a84a38b36bc546472986561f4a19ac3350e51470e191808b0516092a48cc4cf1231470626184cf121d46fe33285b2a17742ec1574f15896a3c54257511583ba44528dec14709f546ee17b82e0a37302bc0568354a36f44ec33651b5863a3dda8d9c26b06a946c6195835ca35f07744a647358d7e1cd27aac5191ea946b6852869aa357142469851a9863a0d2409f83108bef0d1c2fb86b2a34f148c35b4f518d7e3d443585127868e449c18751a5833a151a8d1c6cb06f946863658e0d06fd304e609857ea33f199431c84b18ada12c28cdc5d7233543be22c87df0fba1e8c6e290ef09c9344e3258d12a33b140c4d6519b8c7a07743ea8e0f8f72383c15a82af020e187c8c2d185091d43d625d8f7c958f13f456390f51641466635e85f10c09)))) (q (q (ReplayFast.packedGroup 6 0x15740d48eb502a618323ebc5ef23ee182a0aec15d0ab916362848f9b06bd128e28c8f52873313fc2808b16817b02f404284bb073202f40428931097647441ccc3ad1e3502f604280bd13a608be26489c6817b02f48ed8085097608bc1cc8fad15ce45048e88467094619fc2b2858d03b236346e583f9161a2e2c5b3476d9ae20f7461346498992259a1ccc9710766471465c8085097601ac15c422f8eda02f62b28589017a02141d680dda3a224c205ed1db003e03740a380bc81bb159418e816702d203742c68dff0fad037602691c507320edc672897e817b476c2b2858912e20ecc4bf91c5017a477a042c64501ba46d4588801f19a2391411789d319a203747928461045e19147bb831d0aca02142c581c903b218e43248e1f0fbe1d2c6bc8e8f0b7e2a6a6bcc5bf1625021666880dd045e19147bb831d12de19cc3ef874b131e02147484cd1800203742b2801f1af2405c2118cd1080a1914364858b1d6a079c0d791d89af315948b1422f803e35e41178e45875a109a117cd79003e476c06e8f250c8a3ddc18e8e45045e25b40ec84610aca26746e5898c845f1594322858d07560ecc4ab896d000226744c682990652273c328822f06ba1dcc3b8875f1b8a3cdc37f422fa01209ec1174f379c4e04d4284854a9c8b15942c480dd0c8a3ddc18e80011af23c94804856507663d046c68eb7081a39142e64f258c8a3ddc18e876d8aca1db42c54d798aca162406e86451eee15948ed801f073a25c421184091e4a25b44ce8f370652273c7d191cd1fb21e542ed8e7b1af13cde18e898c9e4b108c20290170c8a3ddc0008f671c8b176c2f780cd035e46aa4b8c5651c8a162a07cc22706b903762b2858901ba476c07c8001075a0ecc4bf897113a6256423090090aca0004322858b03b23ccc0e48f250c92387c3ef874b138e3cdc53c8e8f15f13cde31d85d90a0a3d0c79b868314bd25c607c83ad12e12c263408683161142d61d58463091d416e75b8f858bd217324c8d0b51d1d25261138ef481bb03e42b289490aca162406e8d65073a0fe44ab89c50cfe25b432089a9089e26426e5c329102e3124747820d026a1d242e684f71b8a1a7e2ed85090d3d2d9e52e8af7089e19044c8c5d90a0a416a117d1eb05ee0d3c11749718766264206ec56501f203744a4c3ad0b1103762b280dd0b111db66c691e123be071c3b640dda3b63d8c07c894901ba0ecc3ee8dc50aca19144c8858b03923adc2e685db203639cc194905712e126468f78f40929300044bf40dd873a476c07c89491ec61f7c4c883f91ee6176c066850923a603724c8c9970f0e2644282911e92ff0ecc1d5831d238a01fc4bf912d23c2051c18a49498aca16242b283b31292162c0e48eb723de17342ed80cd203614244048b669af317345c1c20d1de92d9e41a87ea92ff01fc110912d12fe387424490f888a719942294b118aca17a42e68819237d2c1e03d807d06292506347816a9127224c5b68505168d224e281850716a903e607c91db0aca35942c5858907f23e8420481d903920e740278eb70b9a17a45838a9d16ee2d9c449810912812c1e2ed8d7916222c1c194898c960f2c1c5c19142962329b43948aef1b222c426bcc31d062a04d46bc4619889e140c8aa84190c32372a6bcc9b51af226f2383c5d9089e14143834e1d80fe478a6dfc19506212816347860693cb140c4db47eb86560ca44f246ff86520c021c4ca050a06282207cc0f923b615946b2858b0b123e840ec81c9073a0ec420481e71d6e183430481c50d1e176c2f48e1d064a0c3c1c48f851b7e1bfc8eb829923f10e261928f630c9603343ee8dc501ba0e243f54e1da0363e1470e8672a3f32c240088b028a9b140c2a651f58a06141458b51f1815202d414951eba29a415a8a4c1452291415e2339056a2e33b4c27c511b818645c207cc56523d6334407c86030b163adc2e640f9a3d6007c8ed856523ee109c1ce84230812385472d911b133e03e42c581d91e663e146df8dc923ae058c0838d9481f347ac00f91db0aca47dc211911b133e47c432286930812385407c8f630c961f746e28f670bb647d43f551f784ce09b42e640f9a3d6159407c86030b1617346688eb681f347ac88d899f01f22b1e2048d64933f15945fc85e91f9e173207cd1db133e476c8fb80f9132e140c56351f7a3b6446c8f8856523eb162c0e48fdb071319a443040f9a3b6192c88d85651cb6007c2c585891e663f3c1ce8dc90b9a058c2ed8107071203e28f5c5650c8a47ac34986031f423dca8f5c31d23d547ce133822297072e0c40087a3136a367c4de4d658aca47ca117cd65194208bc69951f38b1647948e24e5b817e396a8f5d1eb1e8147c68a78eeca3df3adc8f0517181620a4a0e4c635039245c28f6c18b01f6047a8f5c5651f4236328f4c18d1b913cce0148f32a3cf3adc8f2c04f0b11478e1c7802e8edb030c11145e38bc61dbc3b651e18aca17342e885ed23bf0e64208401fa3b6007a8eec28d0c19476e365832119850e5e1cb841080bb159402e4b07970620043a587a312da27147479043160d1d363a682ae9567389c3e88ab299db190467651d99a62471c2ae51d584ea08128c0c445079504f609e8165030a04127bfc6531efd3f8658a832715c53896194835e9b2338947474d8d8aca3dcc2e881c72391007e2b2801f0b11) (q (ReplayFast.packedGroup 6 0x7b60278243077600b40f643fb8d86190c7a0804f0cf618341fd8f408cf7471c7a041cf9fb63d040e7820b002e00b41dd41cf8c86197433d8205039e005c77d4f9d88be3e7270bc6330c5e45e246dcdc31c2e36f2463cb070c6a4802460c8db118e13f446048db8a02141446d521f80f201f477e50a5a14a20ba90ec6bd0c0945c605b80b300fe01ec8b84b0786322c1a00dc0270026006a652c2991949486e1778ceaa4330a8c583485da42e21728c2c0b5016640c41a646778c6219da7d8c4d30775196632c8fb09ef70c64189485d9e0221742de885699eb115c30e9184875b0eb467a8f7a84770c6c11d826b062a063406251938646464a6fbc5650056086c1558f451dee37dc221814d0821485e03e807f1ded48562948ee2a35b0ca48d68e2497d72e9c5f58beca42709e42e6520fa41e2a0a904c3eb07e20f7c5f1920917d1484620285ca97d70f645f5520f874a29da856c7bd215a187c2c051fd8baa304a888d111138143962c08b6b8c3e0aba0a9c1530c8e25320a9c6450c8e4392097d20f23fa2dac26384cd025e04b408381530c8e26ba906c1470e092dae097812d241a2dac32386431369483608381538c8648340d881531daa2e62907d20f0c86241a907c4c3241d464e6ff9192a41f191c47e520d85ee2f728f1c5d723c5482e10d8fbaa413013c764520784aa07e2902c0e5049d480e2979084a40301f403f85d09d9319143238ec896d7190c2608109152524be5b584cd125d24e625f84c7127147fe6918604a3fb47f426191fd0c8625b40848906a3fb19143218647136217044da51fb8cce0baa8fcc56b0b9941ce2f590729b9f373c36f8606a3df15ac2fc85cca00f0c9c6de835d041a401a8f5c6471bb5478e0ee8c12a3c33e4c6084217842e37da779c0171de536de6db8f7ca0f309d4167907896232c440174d238892348a405c4091015477e33085310d6930961cf85070baa17046124dbf831e36fa8eec65f0bf216ca88ac467072d3b6632585d7222926062868ed8821703ac0b8810a807b00f44c04f859f1a13446dbc04d09152cf6196829d05fd2bb62b58f84956f17a479547a1967a2bb41968ab68d3314346e287a11b6e1a628ecc3a1006d4296852903e99e31b1426b8e12906f272c884896c85af20dc098812519e10746104820505ae07422fec0f1027108762fe821d0b99475e19081669fbf3f7c11151d39fbe3822368c0150da10c0614e8300990701d40398c82a39b161c0f646d180560ee20d2cc6918b2316c63086d118c5044e0b891cd034a044a8e6c12118cd471612982828a870c8c7d5426f81ae150a0e6c1cd04de080a0c2d129030a059201fc03f02210b1607081b48583015402b82c4801f0b141608055001d468e20484fa9b9f09dc1044c139b9e18446094dcf9b9e19ba8bcc5f10b6107b602781ec9fcb15b41e385b49bdf18f47f286110c1e37ba160c2c1058a05f473f4feb9fd6389a8b7c44108211eae3d58913097e243a3d5c4cd098e287a289c51302721c5c3d5516b8ad616ca82cd0590bda172a8b1c40f09e9450e18f828d234545060278e1c9e4f14a47934e118ca638443e84e5d830e39720eac22303aa172a797c0c91e5e1fb288fc5650b993eb67d68772a1f317ac2e650e186760bca86bc56b1e89416e31b8310a09314143c6436181b20d827f7c1471fc70c741884fe187f2172a7d6c75f1f470a641804f9b8d9647727a6c12302423052369c74b0d060a6475186d29e970a7419382c09e7b0c6c79e4f379e8a086c87f4f258d1e180c12746d583721b540fb415f8242057a733c0970849017e18d805e97ef1aec5fb4b098cfe2c2254bc641152d0086320802080c7015473340038e621b9c031800303f13ace31e90e09c8b18f47f14dff85160a140624dd18a021f52672c6bf19c92fde32b86b104f22fda6e5c5250ab5367e7a5866e8beb17d47a64d798a464212691c26d1fa50cf619f833d018906ce0d9837c99cb14742ad4ca5a2f238923fec7fd209916e62e688190b712fe603c807f08492d9e03d807f09f52c468a683fc950f0b4c31c40b980f601e405480b301711d3614c83290e99267e046842280370c7403d807d016602d46f3801a9303036c04c4931a26a2a1a1d5c567075616221ccc3991632141c59045ab89fe435a1d9c5ab0c71054e19081b102d5032e0ca8352810f13d427d8f29031e0312042d12d1261007e043801f075a3c2a00fc085064619147bb8001010a0c8c00f858f03c6476c043900103ca3704247810d130200ba00fc085064619147bb91db010a0c8c04390010002021400f8323075621fc1d991db005e04340b4814502a6032c30441538c8a021419183ab0766007c43f802f021a05a40b5818323b60a1c0a94931a2de00ba43fc56903c6162a043c0871d6624c44cf8086876f158c7d08fee810f02148ed801f010e3d045b383231622092a1c0c0af1a45021e042801f0646476c17b89311e8219140f28f7717f2092c10684d903b208942b285891f420edc1c0838d010e21fc8a08ae7194a2b7a668c1831b912fe604291db16cd2e2e7e7860a96cf08dc02e4b3f9fc22cfa588cbf112ff171c3044971805e050c89949318f9e02123d2c66922d50b663d28d9e810b02148248bf90ac6013c82d41a98652374474740bd85b218e2042c645017a1b2404284bb23b6) (ReplayFast.packedGroup 6 0x39741a982b7054e31741ac83630b8a14fc8e782df022631625f5c26318f2110c637844718da0e1c2248c7504b6318c1308c69014a03a417c830b18b6138409d871f0e6610025f4c2630bfe31e205ec2a701fe02f23f5c44717c609b43f58aea93e3095406a8171037207e4727849918ea10bc83a81ef13e12f9e24c8c7318ee0fb46384be381ae2f9c5f740d798e20fc463b40d381a6035c5f149f180ee27c25f3c0ad00d92f962b585c70b65034606a80d117c731744f38bee913322646344ba3886231c25d0c2b704051be607286f88a2b145463847ff800a001c3ff442d98e210b421783db18d92e7e5f783df18ed2cfe2d386389673165c63b4aeb80b6038c0624aab893a31ca494c929058d27c663785c718c5279e070806c92530f641e68bef1bc631aa113c2270501243616a8c6691330b3c63341ef80ea07ba426cfbf18b51fb61eb8c768fd7217463b47a184aa015c80e43db895231d21e1c49d18e60f6c63b416d82da0f0c62e8ed701fa03ec62d817b02f231d463483650cea02bc8dc834d0a4244da1e1c16f23da316a1c1c59b070610ec1e147818646022c0b5477b8d7a17d43054727922a1c562ec89288e23175c2ea8a1a8df7175448646f1898e13345b446ef936e0ca44c146eb964a0ca457f46e78f422c4c1938ae08dcb2b7459c8327161d1b7e36f8ab5065a2baa36fc32b06522aa233dc7a106560ca45554599893e125431c45558aaa279c4f9832d142115563f589f1064e2802094cd1f181a04a467144a791322cfa243cdc315b902ae29580aa87f712b431c43d38d7a477a1e7c0d51d1107460e88bd886eb17a4302422d8d1a18120fec6431d0107460978bae839f0a3c0e7837503a22fb45f18be907be09045d141d1879e07441ba81cf0c8a1a4434686470c0a2e8c5f19209076a08b40fe43d185ee3e0a1e7c1cf17d90dd6321828d05ee0dd41f58bdc86eb0a340e8836d8c860bdc5ce42458b2217820e8c28f00d9073e0e783e307ca07b45d341cf839e3b540e8822d17ce0fc45cf422d80923b220e8cbeb07ae0fc45d041cf8d1a181432286910c8e07441da81cf03fb108c2e3824c83a32f9c1f881ed173d073e3228647076a013c24341a18bd245aa09bc6df039a2bb2067c1c903d1032631a85c507ed020e2999171018900d64af90df133100c62ec8234804f138c1fc8420801b1b0c30683d107f61b0c3028eb50c1a17a411680c9079e0f44018803507be0f5c0138195031e30d460484d3039e306c2cc826105761fe438787111c9e1e042aa81fd184600342e383c308663132013c6c30c0a17a411680c9006200d41eb83df0c1a0f3c1e880270bda3ad400090730c86134c0628ec7039e037c60d8599057a2f94299804f09b63d043bd83b508123132018c0830d8608b4064803107be0f5c600403181061b0c11680c900620f6460240838d86183411680c9093a0f3a01ac0010d8618142f68eb50c1a08b406483cf07a2009c7e9803107b230548398643006a30e4108828f0522037c8dc84d317e60adc5f2804f009a3d045fd83b508263cba01ac6c30c0a17a411680c900620f641e8860d079e3ad401a82bb183e074461840358d8608b4064803107b230c4361860d0c0a17a411680c9079e00042f68eb507a2009c7e9803107b230540b880d7085a016432181d1183e098437d8c0b031e134c0628ec701be2fcc5f28071009a1bdc5fd870b0fd900c600086c30c0a17b475a860d0bd208b406483cf07a2009c7e9864318a634b40678d8b06ea37a4108816d0326063c6cd8cff1a3204940d08e630e1a1b9c0188cb306da091401a8d3a806303c409280cf006204dc04182251cd23a920d0c2b70576373c6ae413781e21bbc37586f10e161c543938e63034204da1bac6c30c1a181411680c9079e00042f68eb507a2009c7e98d2d019e190c14780df09a632cc5f28031009e01347a08cdb076a04ac209837487a31b0c11680c90cf621341e88da907a6314a1e8c3d9079a31021e7c2b901c6019c02183cf07b60f441eb8da6879f129c6d483cf1b71129e1e683d51b5508b624c84a71c25032606480010d8618142f68eb50c1a19ec15c8c4b0dca009c839822d1d8e38342698027018a037c6578fd31a5609ec284864317ca013c026849d1e82336467e83b51e9a104c47c890921523cba5f2cbe51e82471c0f34be5876a121e1dd838f0845009e0098027242e3ec2116c0c91b6219ec62586e505721b0c30285e91d6a18340c981950312063c67e8d171b0607441168d5a83a3190c0e7848703a108b6069816d1b3234ac09280f100e6098415d8ead00c61c2c226822c8cf71b0c0f6860c81931b0c30681ed01910fee07182418086019a0f6c0e300d9032600086c30c0a17b475a860d10ba3f4c2f49073057203246228c0f07c630ec12082bd01ae14cc2ca8193031e134c6198bff180e073c0788c1903da0aec21587f918861c242e387171e063082120c6c30c1a18142f68001048213c40c78ec71bd2037c26984231aca0ed2120ced10812170c2698fa1076907b629985950326063c6198bff0df6301a064c6c30c861a4c1f886e509a6000436186050bda3ad4306885d1fa6349c1fd83b5082607b469c80c907760e4c1c78423005a1744120867a8193033c026804919a632b40958be5019119ee361864307760e4c1c790772391))) (q (q (ReplayFast.packedGroup 6 0x31940648c6104d203ec7628aeb01ca2fbc62e812501fa018c5d18c790b5a081207ec26900522e8207dc0a518ca03246308269001631640be807500aa026c0148429088a111c7668e9518ea31e43b487af1d821a5c15b85e70b22082a064c00b18b20aec0de817d013603a438d40a5801631640be807500aa026c07480c918de029463082bb05d21bdc2158c70814b029462d81030202002c62c817d00aa00a45d4811301f6030c2148445088e082c7ee8c7518f20adc3b58ec081f72ea40528c5b0202040c089802b079503260528c5b020604040158ba9087e03246308113079503260058c5901d20aec72687310e1a0462052c00b064a083409a81a500ea026c0058c5902fa0154106813501923b343868fdd0f5e00a40528c79048a002c62c817d013603a40148747056e081a052c2770b5a0292064c00b0052032441882a71ac1032663c843d18ea173431a8dfc814b082c15b87f88017026c0748ba901f603f407f8c5b00e602940b6800b18f209b413c827304ee31946348c6318c2034417e805702f231b42548c750a2a31bc09d84351cc1002e05280c918ca099c1348c6318c207ec396800b0b2239ba005c1fb0e5a02940648c6504d231841338c63037a084c0058c6c842702940648c6504d2318407d8c5b04d631a41338c6305fa03f418b85db1bfa1ce463a8c770d2e165c58941fb81f6316c05280c918ca09ac634826718c60bf41348c61037a026c10940c981fe03f40148ba9019231840bc8c6d0226046c1034179973e02940578f0c819303440b680a501f6316c039809b019231d421e817917de2ce44f38c5d00ae034474a86d703de318c138835118d105e60b6805701f6316c039809b0dee1df474a8e4f02f231b42cd9099001505e663b84a102df0fcc63940c984a2015c068816d014a03ec62d807301363a5436b8e4f02de31a40648bef13ce0d4462e416f84e2318c0de800b076505b607d8c5b02f605bc63a8c5d13ce2fbc064c4a918da0f7455540a581f6316c0fd8c6d014a05ec1ed40a5804600745f1816d018a05e462e82c7019231e437c8c650862031c0528c6101f6316c039828b0f4105e60648c7904a205e2145c0c918f2029459c8c6082f303ec62d816f014a31840648c7916720294630809b004600745f1816d018a031c0fd8c6d02f231bc07f80fd175207bc63185c907f507ee0648c79004600745f1816d018a031c0528c6101f6316c039809b0b3610ec4948c5d02de1dfc84d4179819231e4011801d17c605b406280c7014a318402b80fb18b601cc04d843702f21a540fd8c6d0b3624a462e816f0bc907ee0bc8695019231e421b8023003a2f8c0b680c5018e0294630805701f6316c03980fd013637f463a817b06ed05e60648c79086e008c00e8be302da0314063817918d20294630805701f6316c03980fd013603a40fd8c6d023637f41ab8c7505f205ec730813a83f7032463c80a518c2166c0fd40c997c605e463480fb01fe03f45d48383051618e408d80c885170e0c0b68ba917c603ec07e80ff02f231a41458c6f0046007406280c718b6026c07482df06ae0d5417c83591c1a319414187430e2e04ec2558c748517170c2e3828b0c7107ee011801d17c605b406280c702f231a40528c6101f6316c04d80e9086607ec1e18c7483f7015c039817b03f63b3415b8e6506ae0be409d4383804600745f1816d018a031c0bc8c69014a318402b80fb18b601cc07f80fd01362ea434a86ad0d5e18e463a817b0b8631bc21a837789c23b343d6851685171ab416f83f682db0e0c0bc8c690516319c168816c851710a40528c6100ae03ec62d807301363a5437e87af0e660a2c63c8377087e0e121bbc0fb18b601cc04d8429014a318402b86fd0e660a2c6378c79085201cc04d80570dfa1ccc74a87af1ee60ddc2708c75088a0e16636859b0bc10dde214802b002a10041ff838508260ee4635428b8852111c224844318da31d463784e10fe105e61458179070603ec62d80a518c203f407f842d00ae2ea425586390b8a0dda0bcc28b070603ec62d8073013605e40528c6100ae03f407f842d0dfa1ccc1fe8e6501d22ea463a843918de138409d82fd18c6171431c8401070e12b4636443998b6015c2e3837786ee318a216cba9085a31d421c843518da31bc28ac5c307f510b65d484a918da10b42198c6e885b170c255863887fb0e0c07d8c5b02f20294630805700e6026c2168ecc876712a4636428b85160e0e0698c70851731e407d8c5b02f20294630805700e6026c1288ecd0dee1eb43be828b18da0e0c6359089173d0a2e07d8c5b02f212a42508c7518e61a5c28a425181fa03ec21e843b18ea37f463640a5921a0292089c5a70b5e18e204dc09b022622641538ba904ca097463c8c630b8a0ff2089c09b04a202960148202814716941d9409b98c2096c631826118d2044c185802b0046007400a912d04c631e40148ba90b8a026c63a846b1b2e12ac082409b98c2096c631826318f2171c637826118d2044c1858c5b05f209546328023013600742738c5d18e2029405180e90a7e138409d90bf0e3d044e630825518ca2f8c011825101360984634801d018a096c631826318f200a45d48e090b8a0a2c553834c81373184638825b18c60954632826118d2098c63c809b04a203a45f18ba9089231d45f48beb06ae) (ReplayFast.packedGroup 6 0x1042497c35f1d423a5a494c2150b9d24362e0899891a746044694899864a0b9242cc327060121366e28fd89063331c7a68ce6870b0c9c14e8385105d1ffe0ec8c488fe319440d446e58652344a36fc6df0dc91fb62f592148fd70cb43e8444d8baa11322bfc19d0afd1eb628190d88f43191c7ce47998642447213ac6cb04e91e4635e8f3a82f319940bc47858ad6477210ec56f04391dfe0e591cc8efb19947f247478cc2480a3a2c0711905062e22f8f84829f062c0a746198c7e1862311c63f0c451d0e18e8970810f119c043473d9c722aca39cc2a7239d19f6361867c8e6719047a1472d8c7e409238fc5d70f091c6e2eb873c8e33140c715470d8a06455237cc53523051b5e27f8fec8da70a9488546ad8a0a1e42352c5c11f0d19d60258e328c2f01241c7841f0771179e09388588bcb33ec6bf45b1821e043425845578d92155a2d7c505074a12fc8f045a98c761f5479f87b90c2241422bfce251d420eca2b6c7bd0c76141482885d50c2e1e3229ccd6d0ce5045626981151c81047e360811e8a5b0c347e0912c8a2f08147ed8d848a2b14b4842450f9e7e19b430b906289cb0c8c7d341d783fe075a270c4d7091912b6366855c8957116480784e508d7041c8c5444d8a0e4352223c50722c9111631d8c568877191c7bb44398986309208cc31f0d9604621ddc3b507760124211443780660e7482987df0da61f7221ac665096910ce0ba81730ff910c6043840d01560312216c31d028e2d0a215c6430cb6445431c4429a3fe18321c9c0751cbd06d607281b4858f12d40798f14832708840eb411f858e1ad208ac45f1efa122c02683b900560e4c1c684af096a064c08f81151069100631d8e9a87ff0ce4163912487fb0cb44ff43fb8a520fde2338f6c87bb427c29b853920d50f4e32087d90d161f043a983d287b7175c0ee87bd0e960f4e5b5857e8787157c308902d0b9904ce06886332345014e02a805302650e1e194891f1ec6344c3f48539070d0ece2668f62870f1ddc71243859c222004403874b0ebe1ddc7488e2520de1bfa1c1c641230d0df680c8f6286ef140c7eb43678a0619043cc435189923d8a18bce0d0d96007217ecedd0ba100fe22482790d5e065418b8351064205ac1b382fd06ee01ec706864701ea00fc07342b38566109a1bbd0ab06a10d9e1a8832102d638ec85543658d9a375a1a8c279032a1abc18b8353028e1654224831d02d60c2c0a186c90d26018c3138aa30ba23aa4213841082e305c40d1431782ce475c85842fd8d5e065413c84490422396403d91d71bcd0ba614c90ba85bf1324226850f21c50b5e19e83d30be90b1e360837b06f2348c35942b3809a3aa41dd428b80923bea141c56504df479c2c5412d8bd61bb201dc12d04de394401d404582ce01140b2428180963a7a13bc7d50c2e15f213ac31f1c7d099e2f582518cc2465a122c5d90baa28aa113c5d1049a110c83f4223805a088c13981be84271024784420f861613ba105cbe515d9081e10d831b0499080e3de874b056615fa0fdc6411bc107be55b8aed096e424a0dcc5e921ad06de2f78efe834b0e9401b417d875e123a0bcc56d078e16c20b7c939125d05b603f84411fa104ee0c78dc882531b341908f7082330a341bc410385ae04a207fc0d50e8103f6078871881f742441ae40e98436174206bc2d306ce1a941aa40d3805e15cc11080d188121742064c02f1b8202961d3848e81372df45b28b6c80c70c7471f405b8c6a18b4171404184f23f5200ec32106f9002e0248e1c8007000c06b8bee8007002c0018c77013631e4638844700c60f2a001cc77013631e43f58c6518e2217402d80030b2216b46308255003a1d1439781f9036e06e462f8041005e018e1c683e318d500760528c63013631e43f58c650b5a318412a859118e203444f38c5d00c60a0462c82250192317c4f8801d18e503260208eb6814b026c63c87eb18ca16b463082550b220344737872f0e8a089c62f806b808201aa04dc9e70bb63d9c0b5406393ce3174001835118d23a14633401d87da31da001c003001731b43f68c70800703fc5f7800b18b2000c0bf8c75093205bc63b400380c631840158023003a00540058c59014a0aec634809b0192164407e8103056e2f8c633800318ca0d8c1a6912d18e2034c0f78c631f7e3582001c00b18b2029463382bb18d203fc5f780c90b22026c07480d101f60d9462e81251dc2000a07dc0c90232168c2d4809b01fa16440058c59014a0aec6348103056e00ac00a801d004600a45f18ba901f5046604d80d101fa03242c881ef18c6002c62c80a5057631a415b8c790f42046403983591099046606887a10506001c81c8744820709ac1388c6518c603440f7406381fa029415b800b18b201540148e9d039a080c6328c6304ea0344634817d00c63f7419386d7238903fe00a806a81fb2f9c638842f18e903ee6cb834c819300ac1e580a5056e002c62c809b01d2005401480c3016210a4222843f041631d46378c7118c205fc03b80d3057631a4633820f00ce19d45f7812518b902960058c59013603a40528429088a10fc63a8c6f18e205fc03b80d30e8d029663880a517ce31d2052c0d300560f2c2c8846b0016316404d80e9175205fc217874700e61ffc62d8c610202044a031c0750016316404d80e9004600a45f1817d014a)) (q (ReplayFast.packedGroup 6 0x7fc21a85a71d3b191c74e41ff83fe05e422f885d02363a7e6db802e8aa334a42d98550967f3a0422f86470976199c42e84b3095e046c1e38b3f0962168c74ecdb715712cfe33382dd167d12c622f885d237e36dc2584e9b8bd2391a742c66705c60b8425486769d031704738c4c3136139a6364885d0aae10a47c04e058c9613f42868e049cc7141c8ac46eb8b821baa492c5c1124939860c584d11cbf0ee478d4a598b82296272ec5c1153139662e08b889cab17045b949378b8224f22bcc93718922c2a1c5c1091c3e3d9481387df0af218841c54cdf9e8e337a728cffb08921bb2721ce8f1f7a3aaa720c345188938ee2248d5c9c6f140c8674e33821a00ba715c5050a062d1270ec67f1c85359618d8f3688d311a46b24e1181220ee2085c12102151c0617987009c1b13fc22c90031d2137fe2688d749bfb134478d4741887a1d02380cc4b02523edc0ca87009bd314243804de5881e172a6eac199235537461918dcf812e059a624c4c71891371e1968dc51cf61f442848dc70601335e2868cd69b8f04d42a54dc1839a46fa2fdc6cd03620072256c1b1095910fe2fd9081087e3caa1cbc6bd0bd60e5c3c84db58d7a36c63238dd699a7198466944378ac2193431d84369b5b1af48f54cd38d7a334a62fc32510e50e5e1cb8c5e8d7304140be802e8cbf197c2fc86b89b4b1b041b48be49b430cec8c2833c98bb31740b44d9b803a43841bf4d9988123ffa6cbc1071af136161ce90bc9af33ee485184e48dd30c8c3744b11832212e20c2d1ed030906ce3608525162206cc2fa4b1185221b0458842518e8e0942588ccdb0bea469a000c00116211ec600087b09833000460c411f8002047a606c00118190ffe00083fe8f4b00043d249f1800227c233ac0010ce92f960008be48ba700042e94a8780022a1a5f4c00117d116c600085b0886300042184429800210a2296c0010a590bf600082fc82db00040b64d6d80023d3a258c00109613596000919e862f000418b41b7800206da128c00104a1002e000800a9ac300048a0404180020102064c00101911dee000877a8477000411d4d5d8002464a55cc0011571356e0008f58810700040414d3b800244f269cc0011bfd0cf6000833c8beb00042fa4d238002348a3a1c0010e85021e0008086810b00040424d2d8002387219ac001066934ae000914c9a4f00048334d1f8002468268cc0012259345e000913299ff00047b44cfd80023d6a2a2c0010a8933ee000904e99cf000472c4ce380023f22273c00109cd33860008ec6835f00040d74cdb80023832062c001018900be000802e99b300046e04cd38bd6086c62f86b08e6b135439a4cd18ae245b2663cc631e89084e2f584090426332c0ea862d04e21e4228ac00106421af42f58ff30d26189428a8791067a0a443054cb38002198c7a8451d8002405428e86611ea130461ae820d04f641022d7cfe90c26441201bc507074a16bc3088613206600da2bdc44d182115de2bd85771b5d32be19180971cce05a41fc8da08b7315ac2dc4cad8bd63952644c5091e91320e35e8ddb039e2f8a63cc0010d7a35e471b439784e207541cb91d298ef41e46944c758526037c0b34c5f9e12317c87c4bfd80023fcc3a3825105222f8a1cbc62f072e13b4788421186362ff2044c001234605347b6840906160bf42e782110112108a639c21b21fe03a2638c5c9062931be000831d028e3ffc207913298db0eec7034c6b88923b4a3f6c6bd0fd931a60008c0d22c600ba069c0010772468c0a680d298cf318c31c4c6589ae1cd2631c0011db931862f5921c98bf15c48b74c5d99a205aa62dc6811ba931661d3848a98af000404b84e5050e0a3c7dc8169183210145f84c4d8baa30d2625c6cd064239c2624c1091b592e5609281211729311618e8db498870c947f74c3b89b6104207cc32701f236f261cc1d91e8130d63408dd08b5f17542d744ab89fe12aa619c48915453096364860a9847332c3198f6c9843088418a404d809a40125fec21b1eea0c4c31586350546065434986a91e890c3631c830d1fbd0ffe18c833922620ffa08fc33d023d1cb64e585bd139d09ce2e585d104e63f7a2b4c72d0562186c3108da485af1a245fe41c58ad207142c5425185ae0cf41284c1fa222259a60dc3230491306603d8ce0982b01c403b8c8889db13b42208396981f0c6c1874b119b82123a3d2c7a516213036237846d005d302e07484431e89302602381ea980f19fc3418b14980315cc10c85cc97ff0c6c10d824a8f6301f43d84bf3a03219b25f7cdc31b8e39ca469c8d31bc92fb68c7896e97d713dc31985cc97d30d3c8968fae950f453454345d3816e103427c84fb042218cc2e94be78c66172a5f2c6b31a461ad25f1c6bd1fcd2ea610d911e8b6718c431a85b294732ea45ac85d914712ea62eb85d514312e8e2eb8ba18baa252a5cfc1d91d1d2df6221907c96cb16f42b091d892e304d44b847198a1a1c6259cc6510a1a389a589c6810d062952559c20d06052aae2f5909c954f0fe455b475d864e1d7442c49f1a29a00bc2b988348b5317042ea85a88f5b0ca449746db8b821b6c3d649e78a1a1b924b8cfad06bd068e25d8f7d01b903ae193829d1b8633dc7f887df0fd204840ba80eb02be1d7c3bb870b1b7a0c041ae872500ea094c83780d50dc6142c0d149398886) (ReplayFast.packedGroup 6 0x47ba62ac859187a36f2099c20d02650e5e35e85eb0cc21fb41cb4c538b7600da628c6bd0bd60e5e1cb86b09883140c5854afd8a0e2bf229ec67f0c76150429e417b81e205ea61fc5d50bae285a4cfc409133e10c261ec20d026a04ca5adcb5b0bb228ea5c2c67f0d022e1261bc245169930c62ea85d71405044e6318112985f1424616c5db184506468f68faf03220c42602c30f06aa2fee187818d06291fee65c87fb0b950f9e1f38c0517f530ae8f98a048a1f183c2874b5996b20cb41958ae496b32a841948aae968b051c236840f09f52c460618f38944315c4111c22308a520c651085d50bae284a1cfc831073e2dc2510ca210bb22d121cfc39f07462d62418c3a107462d1a38ac5d70e29203e1e590871972030c0ea47a1a392172a234c6310c6e06545884453880e174221ac40d1e510ae63fd82b887e713446fe838d08690fbe78083ee8497107c2e4824a87cf20c4095812519790f861f0880f07e60f9c1f68c3c87df15ac2298469005d0fa62b587a087c3203c1f783e907c2314a1f7cc4107de36a2265c4cb120e132448044cb899e132c4e2480f901e30ac1f183e518a930ae62883eb1b7130167a68c04985317a46e08aec87ab0f546c08c37185d2d3e2e685cf00fe318a407cdab1b4e0fc461f45e5969e17941f883e31851179661883e51af90f7e1ef8cce879b17941e6880f18590f5665b8c2d07aa30aa667cc311b160f646c143cd999e0f346144d7b818639e2659d1d505cd2d3e6c58c2d07d635ea3ecc63f0fb21f041d1857d0c3a3fa2290c52119651f1e3e3866e8cef19dc5a784fd16a534ee0d780449a532c6c1d28b2293d727a428189ea883b0e7420e4b69a19a2b2a13bc66f0fbe1f843de827689071ef43cb857d0c3a120a4e8cdb30022041c4e8447988f22da267fd21f19c23b0c0624cf383b2401a1a4c34922fe13fc5bc48c1a012230266fc507142d2bc62828af0995f294c2818a56886710cc87b46d5812e1b52639c20d1679315e1918606982b01b476a905522f5302626c8d8e8b2b18b42ca4b7b8672368201bc4bf006d1cb61918c568d4b1a943964567863631ca1a5c6bf06950ea62b383a896a301cc60a40a588c60292013c4fd004d1b562818e48844f089c2e642778c7a09da296c0570da9144e33f8fea822b196c08a4307860e14b211dc079047505ee0bd85128c330e7c30c443188ce10c228bc2690a2d2cfe32090c2964b1a0c6f64ae1a26234ea568c6df0bae1552499c4c3099e24ca540cb730a062e22539cacb0a062b5252ccb0b09fa2c121a4d17f16d10d1e1a4834719c527461ce8cae933736cc7cc8ecb0dad05e60bc89af0a0a26824a4c68f049124de0a38fae894705142514925927a248c19589268d530634354490d828600ba373c5311dc5052e0a586e709f218dc6df46e7829613ea33dc67b0dcd16962d28aca91332ccc2818b2483671abc0d942e59c560b945a8481f80b62b742dd8ae08f3326642dd899a8efb2dd425f8b8c8df3430454046f1a2c229f42838a728a3f02bc05680b1035a0d5c18b41ab8356147a375cdc30fd21ddc5f790b7236119de280850516f5181e891801e8be7117c8cd453d8fde3714417832b0a7a3a0a1efd1cb185a0f7c6bf45b38c961a6a0a4cc0d029213ea07fcdc30fd21ddc5f7843d1dce46c40ba80fe8b5b193c14b8109098e409a2d3d01f1efe048477345a589fe2b422ccca670a0a29822bcc6f921d213fc514404b811e108a023c047009605aa02dcc6100b5147e28f855a8a6706542994551840a451c82341c98c6a07221d4c3a90b1114962c783a919fd07260e4858a80b719ac00f805a8697198c1a585250d690df67b187e90eee1f7c3af832906fa252475544b1820e337c62244af8baa412221fc3450717198c3c842e185c2273202dc05b0d490d4e2f68cda8687336c3cc434188be12e2172c50716d10b862dd89d08157119c055428b82de16ec100c6f1120507560ea85ce80b7016c33382010e0a04fc14542dd8d96018a145c6cb10ba10fc2f48cdb0c0d080602d866715da17a40d08cd5103107fe22b84f482f3140c28389a48227191c230863881f70d041a180c4819b1a3430640a384923024125406188420a2c211405b81f6117c32383530cce01842ed85f10b4a0334284805b0b5a12e416e80a280b703ec03085db06a617c42d2866b05ee406c192845f0cce21743be82e305c2016c33b84a11d3901862f980fb02f219ac42e82f705ca080403090cb1a560f2422f810f1ece123c026804902d63064072860880c319ac17b80fb06a6199c030850903fe344c24e889880c303ec172845f0c8e199c08980610c8e169c2cc4113822612ba172c6670b661544173811b096101862b5806081f703ec2848e9b06a62434333866b09b20bdc8cc85a50c96344c3728325103e0b9415186eb14b2249471b838b0af1207e2548d8107ae36222f9d1990b4903ee2f48e9b0cd6136407d45b1839e396a2d2c5c1139903ee40f8e9b06a6243433582f70b4a3d8c67987e90eee03ea2d2ce591cba24dc71b8e5487770eec21045958c66169c25c45518cce34a42d984a105cd10d60c58e5e86a712ec3358e9b1d022cfc0ff85f10be6191c22f843505ee0d4a21ac5ad0b4a10d408e82dd20ae3a1a1a9c85d1d0a06542ca83531f2e16c487e41ff82f2117c42e82f70aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b645bd41938642064c0b541198642046401f43379a4a1ad40c78dc909e2108a08cc6c11a4a1e4201fcc29064200fc19b811906d60da482084e51bb63a340e382811e59046601f866b023112b674b86730cde193c4b9411985e604621abc6d10ce90cde614803f012e475c14691431d1a410218cc6cb1c150c5e0df85cd0367088401741ab881246f20a5c4091996202c0a3814b18d5064e8eb80f51546412c6e4403f985219ac3658e0b240200fc09481a7035a0bcc0db9211063104a63658e0b24020c840948337032602c41798d1e83270cdc9008335036e4842094c3211ec218ac36584ad1fc60a4409f81aa807f1b2c70592010cd6147c01f8129095a0a240c9816d1a46172a0c9c66b0d96382c01f8129036500fe3658e0b2402147c2ba803f03d20c847b0819312160d5c0d3831717b62f045e28c1f0a7e2f5a18bc66b05e506ce190910c83571b2c7059201036e484418b419398521b2c70592010a3e19ac2568193034e06dc9088cda83270c84335910c825306546678356807f404c0d88c29064215d47c08d31097600fc0c9867302521f7a0c9c1930a4606cc37c403f812e450c01f8cd4825306c47c084bb0d9a382c698866b0fae1c0428481b1064219ac17985fb02520a4419281ab145d1b460168d3688d73a442358fa280173bcc368800a97432e843a14c4b828e31bc087804d1f1530a67cd8bfd8aea2da25fdd1e313ed2da60f4820295b317d4908497389922b623fecd7b008233ec2e6431f8d960c7c5b447d38fa630bc3fe4347873a160204acc5519961d9c2ed8972811f0c6c10d8207012a023c22980791a322b845fd83470bea10142e7423b8636086c02f820708a601e404a8d1915c22c4411d43078436114c18d8d651e7a0c4c7898306925310248b8846720e23b447b6818f0846023c04181b712512e8e7398c2f105d08e636485e915da182c0e782391eed2e861108ae0970314246114b6988121a4c314862709ea13ec665818f009606da589c63d0f1a391458981dd196d2d6e4c08c5d2085022620480e90ace18cc0444a2388c2276e6658f6d0bb6361a426c3a31bc91eee7da884d0f750526154814892e7201c73949538546254a4aacdfd1afe20d21a5c663069617ac7f98c7892a73cf485c805e929b09ec36c49198ad62ae213bc5d5074a09da308c20d155909de31d82770c22183c7fb410b81aa042a0f9c1f31cd9143e264850e921702fc1388b5a8a1f175428745a983ba37ba287c5a90742143a35fca85006e29e22b7c4c31231156e2eb85d513b106ae3668ded19ca06ac2ad862b06ae146c67141938d7e372a0a4c5730325005600a814883af15bc0eb440b8ae2102a0d5c6cd0355114e2b884529063118c62c477d89fe43ba35cc0a50d71052605981488e4f2da463446db897e1b6a2e9c0b10ba50c1e03d83068477037c11d437f85e60dfa101cbfd04051c56323912e8df3336c81d42039f36080a2fdc5fb18960ccc179447b8a0e17548734353851a3b6a101c20306a611ec37c805b23c6256237cc96f08f740bc23d448380b63a5c38a87de88f7080c02d8e970fbe19fc1a98f4109063b645d1847a89071be4241805b1d2e1f7c37887158cfe3aca241c05b09051be602d864b13b2276c2bd84c712150d4e7a089cd040640bc02d8f4106a5080e101866d8ad630a20bdc43d02f5120e5d186cd0cfe3a5c3ef832106a611ec76c896312c2113428383a5090604bc349447b9296250c4a6850721cd0d4e4d389b10a0e2e82145c9530b762552101d02f1e8218ec1a9820305c20a2c33f8f630fbe05e45d1878c84070d4c89d8f410cda20c47e587150406307c25f913f136e3b644a642038b0a3ed437c877d1d2e1f7c76c820308f6288a256c321095919b61a9913b1e8219b43ef874b12e605e45d08959139a42344b744ad85e60de21a9d13b0cd61c9c17981b1025212b41a981951a6112b60948325095a12ec0d883211e8219b43ef8de9145f1e8c3cb909f136e12ac4b28b8107b628ba18cc31919b60cd41bc47278cd61c9a5b4c07b00fe13e2393c2f30252312c0558f551f6d0d4e366885d0c1a0d4c723471585ca2da237dc7270e2a1bea72cc1dd12a92da622289cc906320c433784bf0fbe307c61f874b16d241ec5474e558646330a724d00908c22ae271bc31d222d38ae192827b0f2531762ed8fe096fb15942e88b7d223d157600a810f18b9124e2ad84930ab9075e15281d69ae708840424d7181c6093a4c7c5eb223d0f66341898e84b735c46b983d9184d078612d81e09bdb1b343494de5898600426e0cee90e1d2e8e5d18dc09743192c33f8e9708021f7c6e08eb3174137064a985d9134d089e10c82269b732544281894c8cbf47bc8e9865e9b571a9c6be4a138a0a140c509497392e625e2629cdab232125ce4ba897712e6314c4bd4db38812468c27c86330d4e332a6d5c4fd0a0a268a65bc6810d0627e211ec40904792db65b683a516a91e1665b87849b53023421240cb8c5a18bc66780ca9b4f18f47674da18d021a0c5744d898c6615c41dc848e9b0717342e785710821102e2058d558bfe172a12ec25d04b635526c0c6ab22de172a6bfc55f1eb92d6e0db85cc8e231c445ad422398c6088c01740cb9dca032c27b4d7d969e01f46318de5005d333e13c82710b99044e8048112997b15842cf4cb79032) (q (ReplayFast.packedGroup 6 0x1dcc6088ef48ccf025c1918fb902d206644b846558652025c32a87730e961d7c7488e6b1f4519567128eab033209ec6e784e5026a1ffa2b4c63f0ad1182610681d9102d0ef633f90ec85af042416b83bc87c3129c02086de85730ae41f046038caa194457141058c6618d408245e38c7a242a1a1c265087a3b0434b85e2866706b406241b78d960a8c5838705066604fc56485ed068606da2a5cfbb24160a0a279c3210c8a1b04349447f832a339a1d8c31d068a446488b81430762088423f43b18762163a23fcd5b22a21d0a215c68b21b61002208c74b0f2e1042214c1d904051046158862108fd097e19485bb0f5a386c8f182cb213e1b6406a817504be1d02147c05b1db1033e192894d0145030e6fe8932818301fc6fc80cf08223c2c7a080c3016203042218b7d11a6182411b86cb0525033e067860d0d863bac303424396b229e2114c9ff0bb22bda0f7c2ef0cba0bda067c0cf09e610a413382291ed63d0406784f304ce19141218f670b86162414781ee84873d047e786451e26447a067c5650b16090c34780cf1ea50ff61fe89ee8487090c3018cc2848737e42b28f0b0b9a013c68b8fce819f3d043028cc30b86090c2208267019e10ac00f44298d9218142e182670886162483e8fa10d9218142218eb50c1a01fc33380e5085230642a546679a62003400f45b9920e23dc5f988f2851f196c00f41ef8c7237ac0808d60832326744c6832913a5002e005856b21fa19b2005c66d0cce2adc2ba8a470016103c0f7400b948e199c2b59201156e2bb4323866b08be1b4c31c8919054e043c6db848f0016358410185b9042a47ac1918191049e2504366840d051e30622dcc6670c8e17a457688190b72474c25091ba948f15ac9008ab7080e117c3238ef1123128c66e28b38945f318400f4611959a140c56b43c38c3e18441e14a1f83ba3c12509c6411d5d02be05780ad0699282e3ef87dd0f4637145ad4a01842a09324b9c16b12e605a24f2ced51ae201b2162c68f128205a40c182c49387282c8ba8a3092f7016c165452590fe00bc0f2852492e7060c0da41ff87f214240ff496b8c8625aa28fc51f189d25ae35d8dda92770a9c6b54027873a009a48ec5651995246e534819d12391e962c4858b009e1e92489c64112d1242e31f864114fd234e0db8604895f18f4257480b873a412a3fec9c50a0626d20d0c66715da20640d04799989e2fc41ce83f905b10e0e0ee83828ef719fc3418a008e031be44d784ff13711be627e919c87b319fc1ec46eb91f60e9447e435386a623c2366c10f009a123a35acb8f0a062dda1e3c56b078e101c1d3839a8bef0e8c53745a99de202121d7c83116620ebc08784908adf2a4c2818a828aab2ca42818b368a7b0a8c79e45338ae2234a256cb5f074a2dda202ca1319be287a1b5c2a3068a3cf21a9c1dd11e50b864f289c6857728dc2818a268517175c2d441ab927606aa117ca950a062a12105c5db1e5507b610c8128832302442ae414b87460e8458b41378a0e2c8a020c03f008215d4335814b026e0a3c5f88407080a313c178824107be0f2c6f8820a8297025c19184e50d563af205fc66d0d4901062ba80410b7602fc3648e6906ea25ac25d828b215e25ea05fc04118c219b401f85bb0aea270c170828b0f3225ec2eb853d0dd5010601f866b0aea0104364901705e207a405f831d236a18ac31381fd0fae32b40c88c05176e07345e7814b17a60aec4ad81dd1289052e18e8b1106aa36fc6b640bf8cd600fc02082f10cda28844078edb03da0f7a020c57503d219ac01f82f10ade02fc00d814b1a6a307c02081930aaa30220c9c31d220e0ffc5d040419b162c448dc85331dda364c304853f0082348205fc66b007e0bd42b784ad0fbe0dac11783531e0215ac57681930c8e441c22f83e90cca074c7ef8223017e1f5c08681010d1e44a20c9c575045e00fc1a7866b09b2064c5688d7486d728842048423156e3b541b5456f8d7a3f9c72d856f063a440469282670c4e3c6487c85f71f7e31d22b7cfa904cd15568e091e30add08be26784c9045e246c76c891287ff0e9c203842086a700fc1a78d77161200fc2ba8ad10aaa0ffc46891e306a51aae0498d028a3f025c1918fb90a3e059a33ac2152081197e0a183148bf710246364523880e00ba1ffc8d11d16304c548437f8bf2197c24c85b8836306c40a541ab964213f4591414b863a06ac319814a86f7191c2308d9908123bc48d18f6d028a318c66586ab04e50d4e3f487770fbe1d7c1a984fd148e295407c8a6486a71fa43bb87df0ebe299c52480f914ad06c618e81b120c206aa0d8c1471b65064e589857923c605be868917d14f904a68a48726807f00fc1a98bfd007e06c43358c6102521c0201fc03f0b760c8433586cb1c7e3d8417984d917b20dd40b7411f86421b046928db503260ffc6d281a7035a047c1908e0b0ffa0de208fc3210d82382c6928ad9023d064e81883210d820dec705819286d7203c1ef403f864240a401f43399c7a019a19bccd918cd04667fc83210d8234946fa862b0232382c6ee80971f72475c07a833723d2332c3578f6c82331b0419083392352449c8928e3b0d6500fe01f86c1064204640d381ad201a34946d2877a823300fc36083210cd60dfc01f811905220daa28fc0f515450dae3a38b7a83270ce419f8193011a) (ReplayFast.packedGroup 6 0x193c02d88f48de31a5400f44f3803e241c8e884f30cc223e48cc89050c9a387c3f487770a051b1e5cf88f68d6b147447f4655863a11847b58147036208448b4462d8c9e455a308c5d7143d0f1e22f83c68a6715ac299431f9d620c7a2fec31d1895084e170821282ef05dc2fe401580520052301c8c1012917e603e8d728b9f15946c445a38c5a36022c2c6471c9115e61918cfe8adf0cac6ab455586520f0a215c63b0855153602d8e9687db0fb47a0453f8f2e1e8c1294525852a18e2281c79121722f8a141c283131d13961d48524892b0bdc65944798a0a466a22ac1dd164910be25787de88533a3c4794417a09611847c58157234506ce08681b2836f06dc01f439188c20e42202d1e50b15100e3b68d7487e30af4656801e87db2e2c88f43e593fe28fc1948a0e87c7256c4a281dd12f10f5e5f689cc87a720dc5e2435386a6240a1e5c8371a690d864188e9e833f067c1b0854c86af159407481e303ca37dc207802e86930ca43e9431988b2282a172c46114ae288c7788c6285c33c840d8425388b22742120c75f02df0c8c04b816f0dd108be32687c70b3d01ae03589e483970ca44bd41ab8c9a097a07ec32b214d03867da87c50ea60abc30d83d2818f193430140a782ee03f2021c0431a9501567fa83568087010c02a8d450482305c1f88d5080db03cc619405580860f940368c168087352c0218d4d07da3542021cd4b016202a45e781ab1aa20fc41f18c171a8a038c06d80e100860e3424c8d41192e34741e584a1092a353c29f817519d20154053825704b2094c6a18d531a7e168c78e83091572072a053cd4b085e01c40638455014e104c20b84db096e35220e5c2571a8617e472541ab9a96351c1eb8d5082f307148ad40af815e339a04dcbb10d2502560bc870107f605e404a82b703560c740d881cb069201047d5809a839706ac18e8fab003d06ae380809502f206ac1708409065a25042ed8c230b9e142410687d11d4e2cf204aca4718c21c04117865d02f23eac3218095044a06c420482e5039615cc2e28c2a85cb0344319800d1ed908be117805b0ff908be00f822f02f206c42018179012a06c417283190af21554214856f03ba1f8c61e8816863305e404a81b11d2e478c3ee8caf0632371419490b3185e16ca201c2e5012a22642028a6308060ca470c83dd08f20df2117c0950d6a2a048f1822e88530b942bc83290aa904ce349904b01020564099871e863324cc172c319085202548ed82e5007e016c8f186f086330c6438044298e020c84363889306331b2c6ec8b6706321b2c3eb899e8357261c2818982812b1c0404a81ab1b7210a48b8831e885304646fa8ff9035a069c31385f5199510166208afe88072a3c2818a7e8397119c13941ab812a10142a188930806016c0d587df0e96072c50286f108523a3a201c03f23b60b920e5cb41241a00fc3e782e4812b02540bc41ab91260374339416f82d2083475f4137828e086c404409593f61ff40b789fb012a072c04b890b026e0c8c81185850356076427284030e0106ae3448c13035645f22c2c6f90646242c81180970b0a076427284038846100c0558ce08b0b1a24609913e835719cc6e6858482df27ec04a81cb02de01042aa861113d606c404d416f93f602540b7809b03560fec35a41ab813606c42bc8555064619542b7416f93f602540e580970d1205bc40581ab0812412c55b839d00662cd20b7c1cb026e0a8c10d83230d121ba418a81d9028e304c0b7480b930e27ec04a8c8312991616344880b0b09253609b879315be1d0454a479386463a5c3d683290fbe1fa40cc875f0eee373c533835c8397242c09b889914c6072c3c98a49161625345474a6784f604d455990409493242c1a48323028e39046228dcf15020c940cc892e929b242c1008741853219cc8158daf0e821fa23c9c1cb121622641a48a7303622c2c4a68a8e8397242c44c83490a06072c53981b115fe253453f41cb8a06242c5318899069204dc0e584e504f6292433987930fd20c943bb8c451af22bfc083902b14fd29261008a628397242c28183491492299c0e581c701a12926485834906460a040a38c831491299e48581ea94c72dc42818b86826f04dc3fe49eb8af215bc4a6c3270ccd15e6580850316190aee6068d69005d04de15d81ab026e0e2604b840908450aee02d82bb1682242c0208348857705e402d890b190601040d88a73150215045d18b0b10021d7c62a4095812a15e420281b1042502564fd8a630af210140d8894d07120aec1948a670a1202544f58c2d12f502567b686330129299e4fd8a630c9615e420281b1129a0e241948e2710021d7c5338c5513d5299e02d909e94c728942818a3494af051423791a29493242c191889915022bfc32a8a7e948f25d42818976826f47d409b8b1a940b281457e8af4940b140c57841ed8646093c124809103d927ee32186c30d260c8c6dc49f784f628124a6c9f70a0627ea4a0c653065a1a6c400875f167a30f43ed493394c6140c533433f867e477a485c3231f56315a469c135211d202610888088fff086c18e86e920821b3e3678f130d56331a3c0c6411d0607ec345819904f61d4c7dc8c7d09c91d060ec87771b2d1c16191808b240a1e02369c6410d061a2c3b38b2503b207ec77a827b041a306a333c667020e3a443a4874b1cf6))) (q (q (ReplayFast.packedGroup 6 0x21e01685730432021a03ec02f1a32085a02ace11091d013e024863500aa013c09e82a5054e01fc0178d2d0b121b4202ac13d00920a9c152804f1a5a01fc0178395221e0c8c32380c9079a0c8c7b082f6809f012431a82a5054e013c09e82a30cd20c8c22f86470b96174403e8215005e0154244838d0d26411425a8449023a1ec404581510af218d42e585d10f6208dc07341518a32349a073c4490d4e3b4c0a8905501cd01560248635054a0a9c027813d0b96174403e802f23d620ec22f908b0932128488783c5042a19a419186470c0e015406485791e4a055c0ad8197059217920dac07f0a4504f6087804f80920a8c009804e810f173449c85d08027004c19180910aba43cc3828a010861013e7c68049054e0a9431a832308be191c0278ffd005e0dcc696838d0ba208543828087027a3d843bc888f225104f615382a30276223c6e440c99daa35c4033404f80920a9c1528635009e0c8c22f848f02d234b411f85d0809f012415282a700f600bc85a81ea80930124146833b106a15cc22f848f009e173c22f848f1f1a0c8c04b80b91f72032409e81b50496108a024c37b09a60a341f486690646117c3238ffd00920c1c63343bf87f624a2024c33b106a117c24783231ffa01241038a011dfa17241918705010e15721bdc33b1ef90a3641a828d0aca15cc19180a30b8a40ea1a5d001005d0cee3348835021a1594191845f0c8e01547fe810f18cd0c1e08d82a7005219a424a83d081bb3c9c8f4402390ba136406e802285af0cd418842d1a04216da167c4e717c90b361f08402858f18f448940818a9237cc0cc84bb02d61244040841c84bb117c16341bd87460b5a0ddc68b1b4e1d4c5b540f1821215a2076ce8f130d01e636191ea804b050c229907718c62b8435485cc8047363c03d807d1a36358c0788d0105aa0b446af8d9d037a008c0768cdc8047363c0788d01059a01f46b182d505a2097403d8b3b00f232d40118025056e06ec7e1845f106a122c2c38f308377357c69e8737037503c603e8d6300f6346c6c782b70ff203c43848717060e0b3c7818d9c860f01ec68d87f90e1e393c03e8d631c9a357a129c3ed1ee61b2c1a780c084832e94083872d03b243920ffc61503f7016c33741ab8c8207ec592868b04f607643b38b83049104ce27e850d22bd045608a812f026624240ff81ab11f614146328900835704cc484812f0e6a04cc48481ff025e0454409890109fa23fc4b5837a826704bc5bf8429025e045404a86c511fa141c47d864309fe23fc6ed835311e223cc481907711ee0a6434482af0e9e1d243e0873f1b8a39ec805813311f20e7419483c30b0504be097842911e6240c08a8689120e170460983530c8e204c0d58905086e465447b87ff11f504be09788fc83ff045447e809509fe1ad20d5c12f11fa241c214800b120504be08a84710a0e13fc04a88fb1e4223fa08ac429120604bc47d811503561bac0ff890723a2404474d890483ff04bc214890303561bac47e88fb0baa23cc2b48429120604bc47d85d5022a12ec41089090cfe18f43f781ab11fa23cc23986c31dbe384c482865d0ac22cfc47a41ab8852240c09788fb0baa23cc5bf8907001624142dd8445121236b41a991fc822b10a409782410d86045409788fb0852240c0ff867f035617543ec88fc83ff0904484865703561b0c3218429120604bc47d85d50e6a045448083a1089e23f47c9878307ea0efc0ff89050cb217c43ad8e1718ed07fe214890307422d9435687c307f21e74793801111fd06ae12086c3057a388448088fd0356242433f81fe835710a448185bd035507fe09788fb089e10a448185d50c7a1c6430c84471be607fc47f4241920e04bc4798429120623ec2ea891f12121ccc1a986bd23d61bac80881aba3322412097c8f30852240c12088f90676241c020805b23c623c404b812f0e8223dc0d581071b2a076410341ab835623f4323824111f20cec48384291206010402d812f0ce61fa43bb88f323c623c43a088f71f7235e40cc81d91f9a0c9418341ab848223e419d89070852240c020805b025e19cc3f487770fbe1e8c3cb88f323c623c43a088f704a62f8425888fe825f0cec4838429120623cc020805b23c623c419181ab020e43d48e8812f1eed06ae25d824111f20cec4838429120623cc020805b23c623c419182f7069647447bb81ab1f02155c5d788f702a208421a5c43b099506ae214890311e6010402d91e311e220444068239069624140d589088b730ca4333433b8676190c21489030b72175c47883231f4916e6484824111f2190c21485b921d623da2dcc67f11e60ca4592878106a50cee32188f30852240c35d907712d623dc47883530bae2c92120c8f30852240c80589070082016c12091e311e1090621489032016241c0db88f70082016c47988130676242474b88411c321f7c0ec810704810cee36081190dda0cec72881a70c0235722b1c1d90af113ce261853888530fc40f3cf0b073a159427985b90cb61b0c25d8563012a23f4322858b080a10a423e84571bd639540f344298b1607643cf875309e61b0c3229077085223da2dccc0309e5158e5bf84f38996241c47984f311ea30e47e244f3920e13cc378890911e61be43ef874b0ac6016c8958c390b71158e327864d11ea24142b18f4121fa1b1a37cce1f0ce6) (ReplayFast.packedGroup 6 0x206c27785c504e50376038807700ea326c5a88e090052037206fc54301be20e20a5c85910f9037e26a8fab063a05440ae8109029621a41f880de82bb0c74039807502ba21b40b588ac82bb1b140ae918882d734540ee83f110a905460388075102a20743d987630e7e1c7c1f8882c81bf01c403a81090e36052c4594047808e217c26a8c1c808f402c41980df008e402c470807300ee22540a888d51b6a23bc1ad87a90ece1ecc16e88b482a30424260882a82973de43d940df808e239c46c8c1d0976134c4b389af104e04244154047a016011c057c147064201bc039807700e201d4365905d20da18ac5dd8bbd1756110416b85c701be40ea023d1db11d2225403b807100ea22d43d987630e7e1e3c38f8879063e09d446588d5012a3e3a019c19d1f31003e0078013008e175402a800f015e0e84019800b146502be02385050b82143a023c0550082252c009800f808200fc02a80950296003c4d783a3008e2afc50b88c52142170426187df0fba1fa43de87970eaa1ddc03c847d16ae187431081510ade2fbc77391b10b02380c2c8843d0865011e00789af074602542ea85c109e5003e0f581ed03d60e8c36d861d0b8212fc33987df0f7a16040ec814b0fd21ddc3f387b7012a067c3ee87550ebe11643108041007e01544a5832302d6401c0078047015e060a023c5c100820cac16582df0ade3b9c28891b11c06176c284819904f602ec6008047117d060e5ae81b915f105ae55e807902d62b12007c32307461b6c30e85c1097e19cc3ef87bd0b021e5c24280390fd21ddc3f387b70fba1d543af874b08b6117422c86210c26010401f8183058207cc8ac81db042222ac00780af03ea06d407f856e842304dc4d141f394a2276409b8a7083d701044d085c1012a143a0a5c095008200fc02a866b15ce07ac0a58b17156217541d0864f089e00cc70f8b270fbe1e1c55384188297010401f81ed140622e455783230c9e170436d814b1c3e187422c87df163202bc3de875f015610d409b8b1f0b02338457281d918e609220f6c5c1006d07ae01f866b15ce02540208b1b1a5226bc2ea85c10a7106d65628a7915f233cc83d4185864604dc58c850d063218d43be41838ebe0c9c7a58dbd033e07cc1ae416b9ec61fa43bb813716b22a841658d131c4a3aac2ed8509033209ec6008047864607b4023812882a3010455f832b118623145a985bb20a6427c16587e9087a177c3bb835d125e03540ba87210b5a259a057c03f008201e635e85eb0e8e1fb413386e71b06334c057405582a2010402d8c6123c601ec03c85d712ce002c54d9113073a015427e84171519054603d8c610aea05440b5818316ba06142b687de830b24fc41184cd103e19ca0c1c00b00f105ae0a8807900f631840058b8c82a3431c03d8c6114f204f61d0911280f701ec817807880f701e409e807b00b60a3c0a8816b12ce221c27e82e514c905ae241807a82a301ec147805b027a192c33f85d70b32100203dc13d00f601040a8816b130e1414572416b80f204f40208151220616640ee8e8f0e921d4c6e387e912420ecc4bb4151827a01ec2eb815102d61154521416b8bae18ec33f87ef027a192c03c8f9f1b8e0cb44b38cd714c9054633f8a9f1f3e293a09ec5c10c9619bc3ee8dc50bae19fc2008ed900f601e44b3850509fa039c4418a5105ca2952073c3870a6e42ca03dc07908be01ec2b88b4521fa010400585d701ce24c4324891e81cf19fc03c85d7218a19dc8cd407b98c2006c18e807900f6043c0868d190bf22e8463189f12426301203dc07918c2006c073845f091e19542e085d71db201ea073c45f00823bc4064c5a9005227c203ec6551f1501ee4b39135088901e603d805b012a31842eb91e312ce111403c8a85097e23443408683151a0b8452f407b8b823184335807b0c923b6456f407b98c202542eb828b12ce010403cc4450d7d01a6331850280cf10842138093036901562228e07151a1a0446884bb1e3500661c690fa8027013c191845f0026019c7c6848f02d2025c034866504ea06143bc84b900320e3402a406980260c8c0338169012e117c366848f00d201e402785cf0ff609d417a83de80cf117c03d848b0646004c3668067021a01e46d6804f0c8e181c13a843b05ea0c8c811807d069e032487d834b1ba20b341df90831be20542064c38d07a901f6631813d00f901ee086807908be0c8c00986cd009e01ec3038275204601f42b880e904363dd410883950626395c6d1407b9b5a013c03d8275069d01ee13a848909760c8c009845f0d9a019c08380791b5a013c17a860700f6129c36f83e10016170433d91b70ac21f7c3de91d904862d648158af880f735bc61383eb1aed019e73a806701b6059a009c013021a043c03d804f0646191c13a80c905de3c4c6318b4f0432172c696807b005e0e5410d840f1b9202b471883cc8193004c0ab8323049e043c086807b01ce00bc71f86c30c0e1b42009c275002501a66f1806701b605aa00cd18918ad004e8c4804f05ea117c2478f8d1b5a0c8c3238693003e060c0098019071a0f7c064806901b60b12009c45f091e0ee402a801321e2081a0c1cdad23123e3432383230d26007c02782f5077e025c7dc8973058a0e040c18bff06aa32ec21183e107d232e412d41519bd615cc113413d871e03a2073cebb049d)) (q (ReplayFast.packedGroup 6 0x36fc28e8936817b1e1c03b807110ee23242ec841b236a141447240038e961cec0ec877f20f643f444f803110cd0006000818f007619ac18e860703d100060c1910700de1d2c0c1817d0c8e0004016802b08c620c42038571074e0e6c24f8336800301bc0c1803b0ebe1ecc3d187bd00e601dc03880bd0c3e188414b80f5044233640a483ad0002075c1ce805b01a6053c00182ad0b02324c63f88dd0b8e0c2c2758c95068632420a7c06f01ea0884000807300ee07d420f8cc1055a341a0a4c06f036603d614b861f00de053c0f881ed0e8a03d40178f410292075a0f8c06f00e601dc03a8d0b0ba203d463141ed80de107c2c781d7029238ca0ebc1ed0075053e14b861f007601bc1d6814f03ae107c000814903db010445241d780ee01d469782ad1999053e0388075191e0ab400141498076016c0378029029215cc0eb831703e2216c2ed822e817b00ec0c187dd1b8a1f943e487a30ebe1d2c03782b1020e0eb405e863308ca336418b82210292176c0f881ed00b6075c42d864d197a43e40a741ed815e00ec02088a51ce643e447540bd83061d2c057803b0562041c1d6806f06b219ac24781ed044200bc05e841f05ee01cc03b81431a2102f6037874b00760ac4083848d02fa191c039807700e202f46518c850b8e17241858cab0c72328424d8ca70d2e43f4020871511d502f60378221005e1d2c057803b0562041c0be864706b219ac0fa86b916a2172405e82f483eb01bc110890c83db060c3a580af0562041c247806f02fa191c1ac807100ea07b464c8745063a050c0128ba105a6319a0f6c06f00e601dc03a841f1a1617440eac14318c505f631b82950562041c052817d1a31063e0098182831b01cc03b88c902d623720c1c75f00de063409d818f117a060c456808903aa242c46741d58076063c0c688bd0082016c09d87e90eee233444587a30e9600ec039807703aa07641578c130c42076e34484e8831f063409d87e90eee1e8c01d807300ee01c403a8f35031e076c0f681f311ba041410d804100b6025c64e41f383b201bc04481b500de0224204875f0e961ef401d82af02a2010430f8e6700b60d1a0f6c07700e61e8c79a875f015e0d640f541db80ee01cc3d18f350ebe02bc1ac81db03d722fc09b81e791561ecc44441db80ee01cc3d18f35036e23740eac03b015e04144a98040836f1d7c01d806f00ee01c4204808902a2010404b805b196106d63af80af00e601d44408f8910b20c0c44d887d064a0e2a0c7c90b027705747a0884900ee01cc3d18f350ebe20e4422884b0f660b8409d415d9092063c39d807100ea0574435886500ee01cc3d18f3510e21d7c3d982e110d1063e3d1875f015e01cc03b8075119e232479a88dd04260b844758f89116506363f487770e7600ec31d807100ea06340c78507036a06dc7a088770bb208cc3c6827b0cfe2f8c47541b780ee01cc3d18f350ebe1d2c39d80af03b200c4438886520f61ecc15a8867096221a20dac07700e61e8c0c78f350ebe067c0ec81b4833f02bc1ac8f41033d06d6209875f0e9606d40db907b0f6622943e7889c836f1e8c3af80af00de01d4448887d01be36f41ab8880836b06d43d1875f015e01bc03980751122037c322856503ca078c3e78c0d11023e2444d83050cc614920dac03b031e398c08a419f91ba04dc0a8418f8ebe1cec4678f4103b200c4436888b0f661f3c456403180e201d4018418d8f0e057c4244047815e0d6410d8d65026e011a0b5c50109d1053e057807300ee01d44758aad11660b8446e8f3521fa233a057c843029e02bc01d803f10a902be01d80af0a9a210c0968862829f02bc01d83f1109e079c1d980dd98c2218a057c8430fbe476c0a7875f015e191c13a80dd20ba054206ec75f0e7601c403a80dd02bb1c7c41c40af8ebe02bc0ae816b115a060e3d9888a82d700ec01f875f025a016c36587871bae18a4313815f02d61ecc45b89db115505ae01d889b13b622220afc07700e217547c8415d8076483401f40af815e05420a7c14f0fbd0566452907b1121053e3d1814f205e04120a8c8910f6622ca082c7a30ebe01cc03b80df02a21ecc08241518f461d7c45687b301bd053e01d81b70d9601cc03b88dd1e6a36c4467413b90d21e8c3a5873b00e601dc038807503b208d415786890bb2188445584e91b1a102445741059e6a22ba06fc07300ee222c79a888c81bb00ec0db88690f662192023cb111b0500ee42f804701be463401d408d828e2d1418e84610bfa1b340558be88077210c01d807300ea20fc4318f8906521d7c3b9884f1c5e204201dcaab02ba03742a1813b0d5e02343a291390d76190c002809d00de01cc03a852920fe342478f85cd1b0634142b986930126088c0b08d0d020a32fc01d849d1a1d023689c86570c8601cc03888190b92171c40d819523a6339c276808d1902322c2528e23104a321a09dc0dd0cae150c321813b0b8e427440d820f23a504ee06e81590d761a5432180a1013e01c403a815109e2063c277814f027632ec78b8c7b01ea1a4c2e1800302aa327c6468dc102bd054632b864300e201d4777909d17ee06341a682ed19320b2483440dd8d76150c32180dd02a205742a1807300ee01d468582710bd607520aec6570f21056635d864302a3056434940dd8cae190c03b807100ea326c5a880dd1dde) (ReplayFast.packedGroup 6 0x3ddc0cf8627039e147c82c81ae836f0ca474141b59c8638b40d441b38652143462d813307f2082a0d6c5d70705034e31f850d01a503ee3c6868b100202ea077c8470229034e22c8512804318f434587530f1a20043ab86510ac20084739901f06563dfc74183bd01de177c2ee812101a5022e04580910a7a0a8c07d8f7503aa302a0c7c7ad0332063a018c21b0061009e22c850d004e00420cfc2870ce9063e194846a831b3dbc66b417d9e4224a20b7c5f50b8e36a20b4c2a9184104b602d86d4823f0e646d0878c81f33d2c07c81e111b5017e2f582831752017a058c1e9079500767cd82830d820cfc096866b003a40c4179811e803b2da4058801c82331ed42a3401d8a2a1b040b4817d003a046469c85ff08161acc2d186b682d304b433582f3035a0c843608379050a05bc7fe818d018902c605881ad064205a419e8183802640320b4c0b1035a02dc0c140b182fa05a40588182831b02c46ed85f50c4a189c35884411aa9060e2fa8cd482fb0c8481141699a7219ac0b4416f9fea19846d2416986421b046cd400d801a402c0b4416b812a284a0b4c56502d2242c361921b0cba384c8f88fb3039205ac1418645092e0bac7769077229d05ae32282d50a2e07142ca87a482d31b0c306415f8bb61fc20aec97d12da267444289d281db03b44b341598aca086c7d08ef6817739cc417843d06560a5c3bb87530dba0d741af907b1c0603540ba80ba81eb016c07a41518d023c1a0a7c6c306e9052e18e8147050210b20a4ca8509fe26fa047c3310ed6023a082c149020a0fc40fd864d00b63a5c0a7814b1721053e74d8104829707ec326805b0ce63a5c6ef84c323c62dd40278a3c829332b4082cc61020a04ee335801e820b0414027805b0ce63a5c26481299712015451b410580b619cc74b8ca881ff018c1cb40fd97f6294a07ac42b0c1e186c73b40018002097a074c00101fd037e000872081bb000429640bb800202ea069c0010dc502f60009074815f000437e40a180023b3204fc0010de9027600086f6811f000474a408980021fda03bc04f09b101d61d085f680e7281c4888a2880e3307433e406f898a06f202fc6bd0bd60fb2026ca1d00aa2d8a024c1090821011e33290948077194c5fa4031863a242c82086e9039e1b3a003c10702dd001632391b4800718fc77c4001807600043ef80030a9a0372001c83d000220043ef803b015e0d64335864f0cde03741958e730bb600142c885970006447c6dd82f50085001600087df015e00ec6e187730eae001c00280a1013a027c2f087cb0e161cbc0fc82bf1cfe049c1af4003807600043ef905310a900060188001007601340ec80710006011c1b5854d0546012446b4047809a07640188003040e017c0388001007602bc1ac806f026e024403b8e1f0976334c0578359026e021c13d831b0436011c2ed826d180a18d40748cfd114203f446b406f815e0d64047823a80071d7c057807300de000c0a5888080df01340ec8071006200043af803b0a9a01bc3d988b71b5a22b2037c04f11150136000803b00de1d2c02680750112004c0184089911641ec4504077806200ec3278013114101d601880010e9600ec1b5854d03f6434c44d406f80ea1d7c3a580af00e602f442c87b310f901360188071011201bc02681f30bd62472037c08900ee01cc3d18f3508e200c43a5810501be0dac83d88a2809b02240388031009a19142b281e503c60c8c72a81290d4e1a8c88f8f731afa08fc27880f702d1013603780890a3a00043a5803b009a01d603a81fa80df022428e807100621d2c037836b06ae0132044c031015e0d64069813700e202243c3875f01ea05440af81e681eb01c40448471000200ec1db83f110b6193470f84bf109d0226018806f011207cc11e86451eee0efa069c07700e61e8c79a847100021d2c01d80df11c641ec2a688a280e301dc03987a31e6a11c40188001015e0d6401d8f4101a606dc038810511c6153411d40d380ee01cc3d18f3500621e1c3af80af06b2067c0af81ea80e33d042388031011e06dc08240318e7601c407a80d3006204ea07ac07101ea07647a0807700e61e8c79a814900e21e1c3af803b0c7605740af850710ee054446e85d9063a051c3c68b930dc105260ec80710f0e00ec31d80f51e8205740af850710ee23ac2ec8f9481eb0764436888b03ba3d0446740d380021d2c01d886520f60abc0ff8866817b220483d889c80eb1d7c3a5807300ea185418282af110101c632380010ebe00ec03880d3236a02f40a840d38c8e00043af803b01a60544472831d0dc223ac1d9882c81a700ec05ed0530016216a038c03b0cd60a0c00f404d8076003c0ac4001831e013400081830c8e46d4432803b0cd601540698890809b00040da40038ebe1ecc41f40018ebe1ecc41f81830f461d2c39d807300ee01c403a818f0002000c02681d9056a0abc08386211f1602f4018823503b622fa069c31d0c0d02f6039807710d605ac438404d800600040c7803b03061f843d1874b0e7618ec03880751e823a8c026818d0e3e21ac6268870809b0c740378f8b028e2d14087810d1a32308401740038002063c057803b0306191c3f087870e760d6431d806f00ee01c403a839d00063d0418e80bd0e3e21ac2ea9011186a106c42d88710a0a15ac0a38b450de621d40268d190b0a)))) (q (q (ReplayFast.packedGroup 6 0x6b40ee874d135a00043618063130901b602b89b9022a01cc0ee806d00de26b2036c0010d8a01cc0ee85d7009a135c03680710cba33c2038c00109ae3b7c0388ad30c5e1584270848b020e0e748bb82b480db01b4846408788e204240b5407380e626e44a78013002e00043618115033a01344d68109194a41dc4c240778116081a039c2bd0001016619481aa80af000400689ba80030004026cc61137d000634a8001003e26ea01bc09b1329000600b89bd0002003c08b894f12ca005c01b8001137a01042ba809b001e045c02b86c90c96077486281b51d362cba01bc017137a026c000800f236a1b245528ae914aa42bc84684bb00d900064de81050fd21ddc3ee8dc50fca1f243ef875f00b60adc325809b00ee000401b8a0710de27e43d68eab039642cc0ba825901aa10f402c809f07261c5c00481c302721bfa01bc9bd020a000434a801f01121f746e2805b013601541478a5514ca1eb46ea90b28003005c0008077137a1a548da8095003e013401b80551512456449a40378d2a007c5158017137a46d451484bf00b600dc50a8087064a01ca043c01705460c7490c89bd020a1f7c3cb830f1fc6087c110814300ce0e7423e84570cd20c3463385c90126108a039c0170136281c8da89bd00b6192c0394001802e01dc4de805b0c961a5404d801f010e000418e92191eee015450380cf00ae064c192807380e6367a067c017137a0c747bb80550136281c5149219020a1f7c02d867f0c7612bc3c68a1507ba033619281928003021c03b809b137a0004503828f14c900064de8087001601dc32580cd10de27e4516800113b903364de8087001604143f487770fba37143f287c90fbe1d7c02d82b70c96175c1478a55151623cc3d68eab039642cc2ee8e8b03363a240ba827d00b1021e34a801f137a041404380898fbe1d2c04d8b2d160a2a24747829900c9021e00b8077137a1a5433f809b0c760c7490c801f14562cb47bb8b7921fa117c2b98571126a16a40ce84cd0e0e2d3203bc013010d01ae00b832300d63ddc03b406b8646408c1d78c0100d60ae2043c0170de226f402d81050136022408b808711762cb45748993165600c401b8184810f005c04481170de20c8c04380cd204600c404a89bd020a1f7c3cb874b0f7a016c325867f14aa261c57d824106ee12fc09686210aed033646f80311609021e04486f1137a04143ef867f019a021c52a8af308f62bea043c087064626f402d864b0436033c29e40cd802e0c8c08b89bd00b62d8c5bc8b05010e12fc10d853d1c56028a044c6f101c6033202cc329155a0c0c30f82a1053e04e438e8e650f5e022405085e100b21682071c2f9064626f408287df0ebe1d2c02d809b0c763a3c74881d9020e1cb4071818f023d038e04d89bd01c62cb42ea8b1881c704143ef875f0e96016c0c740cd8de226f408287dd1b8a1f7c3af87bd00b6026c5448a6514f60ca43c983c3034a29c205ec017236902be329832d0fd61f6c34d817b0585026e00b90aa80f7005c83b406d86561d243a58dc50ee6163441740658fd21ddc3ef875f1c4a3aac1e78aac8043008407d4057986e09142eb8a14808703542f0876f0f5e02bc05e8057057d00fe71b83b10d563ada011c1cd23f1005e066804300ca18ac0368625007e0b8c1b8807b023a005c313868d0c86191c2da83c9094212a42ac802319b500fe03d806d0086005c313862506c6026c5ce80e3007e16d204dc04306d20d8c03d806d002e189c312809b094216d204dcbc117b204c408a407b80da019402180170c4a18ac173836323f501b6032804300da0dc416a807b17862ee408a86910d1a04940908ba71e1e026a03dc06500da0b5402183710c8a190c02d8115039e07a441b8bbf176a04940908b9b1e1e2eb2036c06517ba016c0e786450c8607a41e940658cda005a021c043039e16c432182f10c8a07a45e2803507c631848d983d706562f4a021c5b10c4a18ac321804304d609a44304043839e446c70a91f115d619140f4864305ee0db40fe8bc1006a010c1a94051840201543d54017802e1a4460a403f80ca12840e84017802e190c0e7864503d207f41b682f706a600d401f80e51782010e0928131033a2edc5ec8c1f093a34c201fc62723ee0a4a00bc6270522005c9008250802f190c32281cf03d20a2400b86250c56191c01f8043022a20dc5cd8bc50a760d8c5df82eb025604c408d8bad179601b48b98bc9084e0e7a021c1cf007e19140f4805b179a073c01f86450c8e0f5c021815312c5010e028805b056e005c312862b02220b8c021836900f504460e7805b056e0a2400b853b17a201ee0e7864506a6131c3258359022233bc80d8509030209840fb8d310e6201ec3b4894318920cba088c5db045901460e7864506a6191c4d884c70c96005c312862b00a20d8c175811d0c8a073c5b4885712d2336c33890711375014602d86450c4a18ac17182e700862f6419284a105962f542cd89c8807f190c32281e90c8e0bcc5e2883707c60d4c01f89b10b5a25a200bc1cf00a23f6c13486450c8e08241028017005204440918b9b173a0d4c16a853b172e2e545cc4123839e048c02d81ae8247073c3228643106e04540fe8bc5175a04ac091837105aa2eca0d7c2690c8a2f745e682d50a760f9c1a9405180a2005c6fd419f92160c8c811843b0d92) (q (ReplayFast.packedGroup 6 0x29a057c32b0ec2200c1808b3d1c7216cc09a820d0a12176c5f54009853a0cac7a582c3015e3aac1af80d504aa049c0b887250e461cbc38b81f91cde05dc00485e71acd02be14e87730ee21d7c6e280ae81bf286c2838a2681a32e0400040cf9d4e0c02065c949042a15e2045c2a301823dd40458001026a2ffc71487730ee21e8c6e28f230f99030e32087ee8183051c10d81371ef6470c2e983348097012c87d40079d1e3a440ec8006804b14740004017802e0092030c01700c102ee00b8c50813f005c1cb409d802e0fba049c01706c9023600b81168113005c1394075802e2a1a039c0171eed01c600b8fde80df005c6ed406d802e03da031c0170a89015e00b836e8097005c73e4049802e37aa01cc0170d2500ae00b86388047001400cc66b145d0016002800f0b82026c335801900820ed40248e970fbe1e5c01183a30872213401c80008047005c00285c10032003c01181170055008e00b866b000a17040248e970fba1d543ef874b003201041da809b05ea3184011800f0a6a0cac02580751ade46d41a7404b8656192c83d901f03be3dfc36c810b1b3d012600c800500820ed404d8c610046003c2e0863b018619cc3ef87e90fc21d7c3bb8049159e2a145a491e323fa175461a8a2703b200041918137200e2c0a024c74b089a2b144958e9914f100de00b8117001d00ae6308a45159e3b644f44023800a003c01580370082004c0c584a3004500de002809b13260e8c261800f0056147401b85c10cd601041da857b163e00e628e82f51eaa0d3c5ac8d6e806f192c3278aba805700142e0809b000200646308993098621343ce87e7209a3f1c55d4019800a003c00c810f021a01040098023802e37f47308ef31a5a15c48da87a0803300147c6800e800b026c0158019156a29a40028b330992004c01a8fc4800b026c00c802b20ca19ac002834f0dbe134417a8927099e35d200cc02b0046419400c802300561af401b8063155100de0158023003236b417c80370b7e1e1456d40378056008c00c8a4b1b5a2b5414c84c907c636ba00cc09b005600dc00c8039064e004c4e18f5719ed00e600c8023005636b435e806313f9006608a864f013619ac01b8f571c3e1f9c3db87df0ebe089401580230cc2012400c80391efa097472b84a90f1500e6330849d0bd61c0a00cc2f500720062024c017044a1af407f40399fe6005c22f8ef100720fec33080490e2a33446338573021a021435c880f026a12e442c8509130e29648d24049802e117c77880390cc218d402483410ff632e41b984250b961744139815702b60c240cb816e8093005c22f8ef107f6198429785310932012483b8d190d4e06fa024c0170c6a3bc41398cbb00920dcc89486170d1e058c1678be28093122419c83cc8073005c330845f1e020f1c1f48d1906fd006600b866108be3df4245825d0a6612cc086838d0032480431c918106c2074c8f74037804641940154023813600ac024804b006e2a6402b8023099e24f2011c0170c9e008c7e28cf90fbe1f743f480390ebe1d543bb80f9236a2c3a02bca3b11da193c31d8b890992008c7e28cf90fbe1f743f487e100721d7c3aa877701f22c3c046800102a21c4411880cd06b900de025809b0656015c03682971eae008c7738cf91fe21f743f481210eaa00da036c9670c92246c7734057802e012c195809b009219ac01591b505ea0d3c036805711e6133c6ff40578a6a04542678dc306fa22c402b406d93be27f448a8297099e448407586e480af0a5c19587df0fba1fa43a58dc50eaa1ddc05d8e73105e18b48d8835f0bba177c749817f04fe037a025c09b0056012456e89ed0096015c56a84c906a21f9c3db8ad515ba229c04689230066000202bc01713da46d4025ca4b15520df426789228093004c015403799f20a5c32782c10eee3b9c5f7832b1a26091c8d8843d04b205d406a8c47013900ae630809b1ce200ac54c809b1ce200ac479809b1ce200ac525809b1ce200ac63080230fba371401b8ee7105e06640ce80478a1234c44b34037813639c4534802b98c2008c3ee87550fbe1d2c015864b008e089402480371596169c4c9404980461fa43bb87dd0eaa37144918829124a249c417914b23620954074404798c200ac325867f00461f7c3a587e90eee1f746e28047124620a4492892d122a249c417907b06ba406c67b8175046209fc13e843d06ee037a023c64b18c2008c3f487770fba1d543ef874b006e264c5658f7f207e048480f403798c2008c3ef874b1892012474c8aa90a0e16941708ac08057318456e893d0b5a2dca011cf63090d00560008023002a0e440158037001a007a01bc565080a00dc6d58726806f005c7a08dd31bd61a8488f402b9e823ccc35e8565080a00547858e01005600a42a880170f9e159413a80c101961ce41a7402b805600a490b82ba802b15942028f41242e0ea4204891d01a2071c606802f23463db400a814d0f62012c3d04023802e159420292170002015c43f8c0d008e0ea448e80d109ca246401b8022808f015c2b2840510fe3c2c03680131c01008e011804680db34b455b40578aca101456383b7075616143364037802e171c78e810109f5008e0bc80228003000401b404d8436303c6028b1104f2360a000c00112c9008633f86410041000602b811500da0674039804d0cfe) (ReplayFast.packedGroup 6 0x14e001899c80a3000c4da4043833a25c2020d149000100fe2308000806707641918039086a02ac013cce1019500762868022803308e457685e90d9247cc305400b8bd21b24305849300ae3852002cc430001000e002813b0005001602f8003800600740138019063a002c0018005134e14147b187e70f6e00cc000814722ba344c2a3803f064a06644cc831302ce3ae4101403f806600040138f630fba371400c80031a2620bc1928c4512f100ce0138f630fce1edc3ee8dc50fbe1e8c3cb8019000600144d3885305f2002c2868e0513023e64689844b08a205cc13280a11cca266c4d882dd133200cc48140278016000c2668902800b000c002801d98c22732002c01d1ec6007400c800b00061f7c3cb87a3000a26c417080270001001600c800500b6000c42b800b05c200040668d58803b132400540198032000c01f89cd003a266400281050fd21ddc034403f800600644c4800b0cd604bc2bf803781362662011c3f70001002e0118003001600dc4b4803f1332000c42b81050fbe1d2c05e89891d1e0a640328521139900fe049800a806f0fc4005c023020a1f7c3a580030cd6259c4e088510016265c01b8041007e261c076829918c201944e3403f807e007a020c03712a2000c4e0802312ce04143ef874b1e8226940ec85d901da0ad407a81070296314a01bc0031382008c08287df0e963d040ec87cf01d9002e00189c10046259c08287df0e96152c2b28991130d000e00580130005002e001803700060234005403b82120452005c00b012a016c01d8277012a23ec8ac8960807719ac02882f7001604143ef805b135e2f7c25789a08017002c01d804100b604143ef81d9215a0e7462780028077000c2ba803b012e0acc396403b8006013c020400b800602340018051008204143ef805b12ce014c34a803b064a14f40058055008605f4000405593261e4c529400b800615d4335800a80a7259c0018041020a1f7c2ba866b071200040218053150a002e005806a80a7320c00140519f36000a021c4fd097e14fa01dc1050fba371402d897b1c7235642ed80d08007026c001400f87f2002627a80008007014c007800300aa00ec021877b0012261c25789f48013000c02a80430ef6003c0048051020a1f746e2803b00ce015431d89e30ab6259c073878c80a7003c021809e801f003c001805500a63184508405380a2000c00781050fd21ddc034805512b1003e00180550086251c001805500a2016c007896713ae19244f383490001003e2ba8051020a00ec3a5808e80070144082803b0e9615d403e800f0006014c047c2991d1e019401a405380a2014c4eb40038006014480b852112b2003e0018051202e010c510805b00761ef42eb800f011d014e02d8052811f00ec03e86830006014480b852100b60f6c759804314421e5c2ba85fb000205244268053132501f60018051202e14840218a2100b600ec3de8575128e175c1ed8a5f088a01f407e85fb09fe000203ed0171442016c007d1071a562552001c051020a016c01d804300fa000c1ed877b001e251c033c74b0aea18ec14c8e8f00ca1c440338437001628f203ec51d0cc602ea033c71101be1e32007c03b001e280a028c575000900ee2ba87df020a0012007cc61000630c42ba80050086016c8f1877b13e611ec4c9800b086e2832004c043001e015450481050ef610bc50140038006002c479803b0012275c530813d14d500ee53c89e3027a2a6a004c043001215d400285c1099e0e84082901120be1f7c3ee8a5b0ebe37142aa40098086294453a83290b7600ea001c05112c2010c03e800313260e948088e9b14d5000e33f80430c76019c3b987750eee1e343f08003020a294c0048a4480fb297c5428683074a141c8a285ae80cf010c033867f1d3601f45298a4114b6141c84b407d9d5609ec76d40678086016c222850701fa014e194803a80a317542eb89d90bae010c02081050fba371402d86c913aa275c4f187ad191242ca021c0bd001e01540218951012a0a8c27e800100fa043408786690225010e02185d5017a003c08287e90eee016c2ba8055014e00040298a17141210fc0948051064a0d7485b82ca80a30c7490c81050fbe1e5c1518fe3061e064c0a1822100a226bc8b3806680a7010c0538001017a003c18e92190546041402d80550aea014c37d843f122e14346ac877d064a064c48740538086029c00080bd001e0c7490c81050fd21ddc3f387b70e261f7c3d1879700b60adc02a82f9099a014c618843f14223e642868d59033212ac19281931325014e2668f5f10e62d2c0ce803301b2095c08c80530302142c04740a7817a003c02d85750362311461f8c3118be1bea021c0bd001e04143ef805b00aa18ec222878d0d0200047208c45122e28dc62f8a10807724bc6ea909e80130cac327829d014e02bc3ac8f4b05861fcc004803b0fb61d7413187670ebe201c3b98e391d5610f402140098c9e02bc3ac8f4b0fc20a747b180a70a8218ec004832b0eb20b0c34384dd09be42a485287bf01aa049c0e081710e56481a057c32b0ec2200c05783011c72137400040a78656029c00080e30ec2200c18084dd1c71038e0538001053a193c343863b0fc21d643378f4b0b26165c3df84df0075029e14e832b0c9e136c05787e10eb23d8c3378f4b0586165c8d6803b024e))) (q (q (ReplayFast.packedGroup 6 0x1414016402fa312013c02d80a508be3bc48c4804f008201f46308f8d01aa02ec08a89f1013624ec0688131008500b60918152805301a428380c1005202f400e8e1d0bb603040128073013603b44fb8de0803b007403486510ca604ac0d080e8805300a404980ec80530ca405e80ea803f04042ea85d9000603547a0805d0c12259a00dcc61003e005e0208021063a000c05e8017007e006c63080330d0201b409480290be6259a014c5d7021e1a042f9863d0d021f543dc8cf50fea1e9c03480f90a1a410c04083f9082a2adc03b8da68037006c00b8c61006600e4014802d0c620a8c68c856b15da2adc2f4821f072a4372016c017003600cc63080390052027200dc12b017a005c01f804d0082000c2eb863d063a318400d80330d021fd43d38029008a014422c80df0ca240dc01686d7052a0632016c0bd0006010401e8966805300a40168573005d011605e8017007e000c020804d00661a0400d80850ae201d4022896680eb33648cd4045817a005c01f80030082013401986811d6620040348b3921fa011200bc01700db01440018041007a015200bc04d017a318401c845f1de2005c1ff80c8807f0254010814d0c0600fa026c11505ba00cc0288681017a000c02080e3035a0152022c0e9065603b2017c02f04422d3c2e88443187500fe18e811d007e1b3418e811d009a05a47198b42802f0c7488383ff010a17e400b81688083008402b403d8bae00cc34084ff03ba00ec5094033823a00ca01cc8c7003500ce630803300fe02a405980b5016e006c0578093010500ce18e803918c20104049803302d2013401e863701ce0c4418a802f04e234ea01ec31d00da01340b480210002051c2a78553028a059c0b28045007a02643a1802f237203cc03a8103022901b6319863518e2051a019c1330065010618e803918c201b40208141015e051c2248be680db0c7410f8315062618d49094041809a0c740b480a102ce059402287431a3200bc18a804101ce03cc23f8195028e045406d85c900da126c06b81028143028405781891da50286050831d01860394056831d018a25fc6f340c592fe0c4a061c0c502da061c82d80008143069c199404d822204dc0a3402198c20234010403381220002010c143063a008409f4031897a1e62010c135014200c401080f50a1a01340dc85671aca14f409583f90bb6031c402835a80431f3c00185d5006205347cd804d014219fc6b2853d0066176c0108699018502860508143823a0c7409fc04d04360c4a050c0a10f9e000c18e868109fa086c01880ab0baa013479e8d6506260a542f685ef027e158c0a140af823a0522010c0a10202008405741538c7a06ea0a8c0130251053627e850101e9009633f8681004a01a20a5c1450291000627b8000829313e4000414789f600020a2c409000105062068000827b05040004137881e0002099c51b000104962938000824314ac000411f8a32000208ec14700010446236800081cf11bc000409188ce0002019cc61003b02442ed801d009a359200ecf9b01da242c54b806901d602344b380d3000200742828110803b01a44858a971f3603b4075808d12ce034c00080e70652000c33f80c102161e343f7869d100239ec00e8555002604840198da681a70ca433f80c109fa335c30980d28123024404689668123024400084fd1f3603b44858a9700d219fc06081330fde0c9419583290d3203a446980ea812302344b3809102230e2407c40918a0a039c7cd80ed12162a5c00180690cfe0304257809081cf01a406086130ca61944074812b156e0c8c0be804f07f201cc07c80e70e1a259a048c0911c39034e0d98651025503066308069145e000c2eb85d500b603e4046838912ce000406088a90f310076284801c8183004c073409190020c941948e7301d614f4074408b8a120fdc088407992ce261c60f8b2480ef1584095404d80263e6c0188079009a0c6c7fe80c10436013418d8249050e09347fe80311f3604f403b809105fa30148d984b708d101360188f9b009a01e61a28078809b00c410d808d064a05647cd811d15da04ac18d80032046158408f85d501ee03d405580ff0ca2030400080d30a1a0a54045804c823b04dc08e411f95da04ac001856103b2025408f81251b4d047e576812b0006076408f8561012a04846d3411f95da04ac2b081d9012a3e6c0618da71b8a047c59c81370001050e81e8068827b0aac32f403186361f3c81180308277051400040078e961d7c00340038006272a058c003016104e6001815c8263000c1f2412f800608a2096c00307f904ae00189ce8253000c41b412780060642092c0030959048e00191088243000c907411f80062db208ec0031709046e0018c068233000c51c41178006129a089c00316dd044600187288217000c44b410580062bba080c003166d03fe0018b4681fb000c56140fb8006286207cc00314ed03de0018b1c81eb000c5aa40ed800629b2075c00314b903a60018a4c81cf000c54140e38006271206fc00313a503660018a2481ab000c51a40d18006283a066c003147d02ee001887a815f000c56b40ab80062d7a053c003162902860018b8e813f000c5bb408f80062bda03ec00313fd01ae0018b0080d3000c54e4067800627ba032c0031319017e00189a880b7000c4f040578006255a02ac00312d9) (ReplayFast.packedGroup 6 0xa407087bb0a020012009c01f001e002c014865100060074003807b130616e48d781a88017000c0078c61136d000e00381150026042400b80030d1216f41d185b70f861e7400c86210901000e003811518c2002c00a8109005219442b085bd07461314662879b0f2a1f043e48dc50b0216742cf81df07824324001869a80330e8c24080252191001e00c800f00363184005867f12c600244b483a30bc602544b384bd022a067401189430bae40d42d580070041003618e800c8053176c00f8604804b1a2423b847505a20ac200ac2b70029004e012801280433184005867f058e025403c878d0ee600841af86ef1c4a0d9c4ae4021803600740108086804f31840054001829e0002012c09b03dd008e2a180008043026c01a401f8d86000200ec09b1325006e04d895e802f12ec33c8000802b026c177801399d60002005c00b002900367d58000801700244e6800d13560e94283896f0baa002a006c001001a25bc4e68115002e00644e3800f136e0d9c34083d9012204740094019857a000200bc0010bae150c4ac4015801e26da008c001001a26c2003c091000d00260068000800f1424286802a8003003c04d800080070a6c06e400180aa000c0048007012a000459281d91e8204a2004c003012a0024000801b001601aa003c0010012000c04a8007001703c408a40078042014c008806a800701440298ced0002000c00d801501f2002c27f8007023e34c40aa814a8017318403480eb004a00740058114802b3184014400387e2000c3648053001200643a787490e961f046e28773003e005c046801500f9007e046801f06523894755819904f634c434f8c24803f0fc400186c918c200540664019803200ec748401987e2005c032401586ea1844095400980a60024028401198c2027c19480010da6023404a400980120152005c329036e00cc34e8199008d0026630801b00020024191808d012a0044005839d074a3c2c0014011873a313a005c11b01560164047400980360e74000800b00123c2c00181e9074a004408a82f7021233240398161084e017a008c001012a01e2005cc610036046c1b38114801307642c78128800f01cc04a4001800200242ec800718c2046406080cd0aca006c8ed826f0b1601f40688aed223e07640af812a8013001c00081190aca318405580fb0182006c8ed858b025e03dc0ec802c8003001c010800b0002005404740019f36002c00380090002005407b40098646060a000c00b00120004037400980220c8c0058007001100560378f9b0baa000c17b8014801300242ea8a2f0005002604881d91f36318405580fd0cd2012406088171c86083413d805d014500060488001024a04840134001801200040a0813d004d00461938323000e318400580c10022000c81185d5015601bc04883850a1200240008141026a04f43f18ce103b2032a008c2b7000e31847cd80211e82094c0ec85db0271002e7cd802100ca001c630800b0156027c2ea800301823c2c7a08323073a076402e8e0d041a08fc0838e531a29002e0058007004203fc08985d5000603041f883b71e8226bc09581d91b222ce2005c0070016318400885d500060fc400f4011811a03d2005c0c1053203ba003c00b0072318451780030d12030414c8007013e2b7c1d1803b2191001e01c80c10532002c3448011000e04ac5768ab7041a0fe40a280e305fe14343b287670f4e201c79184e2802300e40088f9b00160be4089832900620402003c651018200447cd800b007200647138007100100662dc808a8023002c01c82f918c228bc00185d70d121a1406c80cd22a603541d18019156e04ac2b08651002200bc31184570046051c2848135007a19a4044863500c100f617c812d00ce033c39e40118ca21a2434284590a1a00443118b610f2a0bec518401987f20b640a2400b80720be46308a2f0006175c0cf80d9019a28841dd81450016131408a400b88b2000c1d182f90d121a14005812b0ac219440178622801719945768019043a002c0384039807201cc1918a2f0006175c01e4039945e000c2eb8039007b006c03e403998c20084053806b130e00c60188097028a108a017c299018100b640b822b1c8500ae08e8000802705140a3400f96fe00ac009800f017d004e009802b03d22dfc00782f3005a00ac5bf8f9b016100b60158b7f002e003c5bf82f50056318408b834f02a234ca015cb7f145d003e007800d145e003e00784d31c69003e00781070006005c086810f0056013c51089f117f2217405d8d85021500ae04d8017001e19a4027845f025207a417b8c61178e00ac6fe84d107e6049c02584b505b634ca015c00300aa015c02f847901c5003e016918908be123c1ce8f8d009e005c00780030bae259c4c381dd005d003e8c48c61002e000c01685d708be123c1ce8f8d03460454334804f001e3bc4052902f007202e40ee8d2b1c1e1dd4015855f0b061f143a98e8f020a0674093835e8073005c1ce8a97000619a4085806901d634ac076819d01a638943b9802b0f7a157c2be86a500c604ec49d4033833a06da007cc610236000c2eb8a97006601a407c8505089e1e246f9878f0a12143400784188067318408d80030bae07748cd8505011e00be17481a10d4900b68c48c6108be123c1ce8f8d0006013c06a805b019a19fc017811901f6)) (q (ReplayFast.packedGroup 2 0x1e74240861d1cb2160a007c0031315002e00189c8800b003c4d94003804e000c00386510052001400f8009022a0424008869b10021d2c748800a8023007c00480370652002e03d8988800b003c0088003801e004c001800b000e26840028023235d0016007801d0052194444281a912ea260c15185bd0baa) (ReplayFast.packedGroup 1 0x1200040018005022a002c1d18007000613140848023001a003c14c8e9121921d3c3a886890f82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25688 : (runProg 6 (evenMask 217) (s25688,get4 s25688 0) p25688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h64 h76 h78 h84 h90 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25688 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z5234,Z961,Z961⟩,⟨(R Z1897 u53 53),(R Z6759 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2866 117)⟩,⟨⟨Z247,(R Z4259 u90 90),Z247,Z247⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5377 u90 90),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2160,Z6919,Z2160,Z2160⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),Z5549,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),(R Z7288 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3413⟩,⟨⟨(R u7 Z725 7),(R (R Z5104 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨Z2584,(R Z7750 u28 28),Z2584,Z2584⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4010 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z5271,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6822,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z310 7),Z4331,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1254 57),Z5420,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2224 107),(R Z6992 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3242⟩,⟨⟨Z547,(R Z4800 u76 76),Z547,Z547⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5609,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2433 107),(R (R Z7451 u28 28) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3469⟩,⟨⟨(R Z779 u14 14),(R (R Z5138 u20 20) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u36 Z1724 36),Z6002,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2637,Z7799,Z2637,Z2637⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4138 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5313 u90 90),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z6861 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4524,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5458,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,Z7062,Z2255,Z2255⟩,(R u126 Z3294 126)⟩,⟨⟨(R u78 Z629 78),(R Z4903 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1590,Z5709,Z1590,Z1590⟩,⟨Z2467,(R Z7578 u28 28),Z2467,Z2467⟩,Z3545⟩,⟨⟨(R u1 Z827 1),(R (R Z5172 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1768 36),(R Z6310 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u36 Z2680 36),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4186 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5341 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6888,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z365 71),Z4643,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨Z2310,Z7181,Z2310,Z2310⟩,Z3351⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5761,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7668 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩,⟨⟨(R Z887 u20 20),(R Z5206 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1829 36),Z6602,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R (R Z2848 u53 53) u56 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3895 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z5240,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1905 117),(R Z6774 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,⟨⟨Z286,(R Z4271 u90 90),Z286,Z286⟩,⟨(R u120 Z1217 120),(R Z5391 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,(R u62 Z3191 62)⟩,⟨⟨Z456,(R (R (R Z4767 u20 20) u76 76) u84 84),Z456,Z456⟩,⟨Z1484,Z5565,Z1484,Z1484⟩,⟨Z2401,Z7335,Z2401,Z2401⟩,Z3424⟩,⟨⟨(R u71 Z740 71),(R (R Z5109 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),Z5842,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7759 u28 28) u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4025 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5285,Z1079,Z1079⟩,⟨Z1977,(R Z6840 u28 28),Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z318 71),Z4350,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2233 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3246⟩,⟨⟨Z555,(R Z4853 u76 76),Z555,Z555⟩,⟨Z1557,Z5615,Z1557,Z1557⟩,⟨(R u107 Z2439 107),Z7470,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3491⟩,⟨⟨(R u78 Z788 78),(R (R Z5146 u20 20) u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1744,Z6030,Z1744,Z1744⟩,⟨Z2656,(R (R Z7810 u104 104) u116 116),Z2656,Z2656⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4151 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u118 118),(R Z5320 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),Z6866,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3018⟩,⟨⟨(R u7 Z336 7),Z4531,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,Z5466,Z1368,Z1368⟩,⟨(R u36 Z2259 36),(R Z7085 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z638,(R (R Z5060 u20 20) u84 84),Z638,Z638⟩,⟨Z1595,Z5716,Z1595,Z1595⟩,⟨(R Z2478 u64 64),(R Z7591 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3563⟩,⟨⟨(R u65 Z845 65),(R (R Z5178 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),Z6370,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2764 117),Z3789⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4199,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R Z5346 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6892,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨Z1392,Z5513,Z1392,Z1392⟩,⟨Z2320,(R Z7217 u28 28),Z2320,Z2320⟩,Z3357⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1640,Z5768,Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5212,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u36 Z1833 36),(R Z6634 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u120 (R u117 Z2852 117) 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u53 53),Z5246,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,(R Z6788 u104 104),Z1919,Z1919⟩,(R u57 Z2939 57)⟩,⟨⟨(R u78 Z290 78),(R Z4291 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 Z1228 120),(R Z5398 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2188 u110 110),Z6950,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4776 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),Z5579,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2411,(R Z7356 u28 28),Z2411,Z2411⟩,Z3430⟩,⟨⟨(R u71 Z748 71),(R (R Z5116 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7765 u28 28),Z2613,Z2613⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,Z5292,Z1089,Z1089⟩,⟨(R u7 Z1987 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),Z4397,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5433,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),(R Z7025 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3258 u125 125)⟩,⟨⟨Z564,(R Z4866 u76 76),Z564,Z564⟩,⟨Z1579,Z5630,Z1579,Z1579⟩,⟨(R u107 Z2446 107),Z7515,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3503⟩,⟨⟨(R u78 Z800 78),(R (R Z5151 u20 20) u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1757,(R Z6162 u116 116),Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R (R Z7825 u104 104) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R (R Z4164 u20 20) u84 84),Z88,Z88⟩,⟨Z1129,(R Z5329 u90 90),Z1129,Z1129⟩,⟨Z2045,(R Z6874 u104 104),Z2045,Z2045⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5482,Z1373,Z1373⟩,⟨(R u107 Z2269 107),Z7145,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3322⟩,⟨⟨(R u78 Z679 78),(R (R Z5066 u20 20) u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1602,Z5732,Z1602,Z1602⟩,⟨Z2487,(R (R Z7595 u28 28) u116 116),Z2487,Z2487⟩,Z3569⟩,⟨⟨(R u65 Z853 65),(R (R Z5186 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1821 36),(R Z6442 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5365 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z6896 u104 104),Z2136,Z2136⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5532,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z7253 u28 28),Z2336,Z2336⟩,Z3376⟩,⟨⟨(R u7 Z710 7),(R (R Z5088 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5777,Z1649,Z1649⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7734 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩,⟨⟨Z917,Z5221,Z917,Z917⟩,⟨(R u36 Z1837 36),Z6724,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u120 Z2856 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3990 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),Z5266,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6811,Z1945,Z1945⟩,(R u57 Z2943 57)⟩,⟨⟨Z296,(R Z4310 u90 90),Z296,Z296⟩,⟨(R u57 Z1242 57),(R Z5407 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2220 107),(R Z6972 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z519 u43 43),(R (R Z4789 u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1530 126),Z5600,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2428 107),(R (R Z7390 u104 104) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3445⟩,⟨⟨Z758,(R (R Z5121 u20 20) u84 84),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5970,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z7780 u116 116),Z2623,Z2623⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1104,Z5301,Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z6854 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4428,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u107 Z2241 107),Z7049,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z621 u14 14),(R Z4884 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1583,Z5642,Z1583,Z1583⟩,⟨Z2458,(R Z7547 u104 104),Z2458,Z2458⟩,Z3522⟩,⟨⟨(R u1 Z814 1),(R (R Z5165 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z6226 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2665,(R (R Z7844 u104 104) u116 116),Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4170 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5334 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6884,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z344 7),Z4623,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1377,Z5493,Z1377,Z1377⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7156 u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3333⟩,⟨⟨(R u78 Z686 78),(R (R Z5072 u20 20) u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨(R Z2503 u110 110),(R Z7613 u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3575⟩,⟨⟨Z864,(R Z5197 u90 90),Z864,Z864⟩,⟨(R u36 Z1825 36),(R Z6554 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u62 Z2792 62),Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5372 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z6900,Z2149,Z2149⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5541,Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z7274,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u7 Z719 7),(R (R Z5096 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,Z5817,Z1654,Z1654⟩,⟨Z2576,(R Z7741 u28 28),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R Z940 u20 20),Z5227,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6745,Z1871,Z1871⟩,(R u117 Z2862 117),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),Z5236,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,Z6761,Z1899,Z1899⟩,(R u120 Z2913 120)⟩,⟨⟨(R Z268 u14 14),(R Z4260 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5380 u90 90),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2161,Z6920,Z2161,Z2161⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z5550,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2360 62),(R Z7290 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3415⟩,⟨⟨(R u71 Z733 71),(R (R Z5105 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R (R Z7752 u28 28) u116 116),Z2585,Z2585⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4018 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,Z5272,Z1070,Z1070⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z6824 u104 104),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z314 7),Z4339,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5421,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2225 107),(R Z6995 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3243⟩,⟨⟨Z548,(R Z4807 u76 76),Z548,Z548⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5610,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2435,Z7461,Z2435,Z2435⟩,Z3470⟩,⟨⟨(R Z780 u14 14),(R (R Z5140 u20 20) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u36 Z1726 36),(R Z6010 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2651,Z7800,Z2651,Z2651⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4139 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z5314 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z6863,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4525,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5462,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2256 36),Z7075,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1591,Z5710,Z1591,Z1591⟩,⟨Z2472,(R Z7588 u28 28),Z2472,Z2472⟩,Z3546⟩,⟨⟨(R u1 Z828 1),(R (R Z5173 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1791 u43 43),(R Z6342 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u117 Z2757 117),Z3782⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4187 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1148 7),(R Z5342 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6889,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z366 71),Z4647,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨Z2316,(R Z7192 u28 28),Z2316,Z2316⟩,Z3352⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z5078 u20 20) u84 84) u90 90),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1637,Z5762,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z7683 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨Z897,(R Z5207 u90 90),Z897,Z897⟩,⟨(R u36 Z1830 36),(R Z6610 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R (R Z2849 u53 53) u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨(R u117 Z1909 117),(R Z6777 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,⟨⟨(R u78 Z287 78),(R Z4275 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1222,(R Z5392 u90 90),Z1222,Z1222⟩,⟨(R Z2183 u110 110),Z6931,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z4768 u76 76) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1487,Z5566,Z1487,Z1487⟩,⟨Z2403,Z7337,Z2403,Z2403⟩,Z3425⟩,⟨⟨(R u71 Z742 71),(R (R Z5110 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z5845,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,Z5286,Z1080,Z1080⟩,⟨(R u7 Z1981 7),(R Z6841 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z319 71),Z4379,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),Z5426,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2234 107),(R Z7000 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3254⟩,⟨⟨Z557,(R Z4858 u76 76),Z557,Z557⟩,⟨Z1560,Z5625,Z1560,Z1560⟩,⟨(R u107 Z2440 107),(R Z7472 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3498⟩,⟨⟨Z794,(R (R Z5147 u20 20) u84 84),Z794,Z794⟩,⟨Z1746,Z6038,Z1746,Z1746⟩,⟨Z2657,(R Z7813 u116 116),Z2657,Z2657⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4159 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),(R Z5321 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2032,(R Z6867 u116 116),Z2032,Z2032⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z337 7),Z4547,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z5467,Z1369,Z1369⟩,⟨(R u36 Z2260 36),Z7104,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z641,(R (R Z5062 u20 20) u84 84),Z641,Z641⟩,⟨Z1598,Z5725,Z1598,Z1598⟩,⟨(R Z2479 u64 64),(R (R Z7592 u28 28) u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3564⟩,⟨⟨(R u65 Z847 65),(R (R Z5181 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),Z6386,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3821⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4211,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1163 71),(R Z5347 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6893,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3071⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5515,Z1393,Z1393⟩,⟨Z2321,Z7224,Z2321,Z2321⟩,Z3372⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1642,Z5769,Z1642,Z1642⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7713 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3611⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5215,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u36 Z1834 36),(R Z6646 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u120 (R u117 Z2853 117) 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1049 u53 53),Z5258,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z6790,Z1924,Z1924⟩,(R u57 Z2940 57)⟩,⟨⟨(R u78 Z291 78),(R Z4294 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1229 u84 84),(R Z5401 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2216 107),Z6953,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨Z514,(R Z4777 u76 76),Z514,Z514⟩,⟨(R Z1497 u125 125),Z5580,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2423 u43 43),Z7370,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3437⟩,⟨⟨(R u71 Z749 71),(R (R Z5117 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5891,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2617,(R (R Z7766 u28 28) u116 116),Z2617,Z2617⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4043 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u30 30),Z5293,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),Z6849,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),Z4399,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),Z5435,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2238 107),(R (R Z7029 u104 104) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z571 u28 28),(R Z4867 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1580,Z5632,Z1580,Z1580⟩,⟨Z2451,(R Z7522 u28 28),Z2451,Z2451⟩,Z3505⟩,⟨⟨Z804,(R (R Z5152 u20 20) u84 84),Z804,Z804⟩,⟨Z1758,Z6174,Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z7827,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4165 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5330 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2048 36),(R (R Z6876 u104 104) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z341 7),Z4582,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1374,Z5483,Z1374,Z1374⟩,⟨(R u107 Z2271 107),(R Z7153 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3323⟩,⟨⟨(R u78 Z680 78),(R (R Z5067 u20 20) u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1603,Z5733,Z1603,Z1603⟩,⟨Z2490,(R Z7596 u28 28),Z2490,Z2490⟩,Z3570⟩,⟨⟨(R u65 Z854 65),(R (R Z5192 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1822 36),(R Z6534 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R u117 Z2771 117) u125 125),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4226,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5366 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,Z6897,Z2140,Z2140⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5534,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2339,(R (R Z7255 u28 28) u116 116),Z2339,Z2339⟩,Z3382⟩,⟨⟨(R u7 Z713 7),(R (R Z5091 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,Z5778,Z1650,Z1650⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7736 u28 28) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩,⟨⟨Z932,Z5222,Z932,Z932⟩,⟨(R u36 Z1838 36),(R Z6729 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u120 Z2858 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),Z5267,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,(R Z6813 u104 104),Z1949,Z1949⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 Z305 7),(R Z4311 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1245 57),(R Z5411 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2221 107),Z6976,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u107 Z535 107),(R (R Z4792 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1535 126),Z5601,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2429,(R Z7393 u116 116),Z2429,Z2429⟩,Z3446⟩,⟨⟨Z775,(R (R Z5122 u20 20) u84 84),Z775,Z775⟩,⟨Z1706,Z5974,Z1706,Z1706⟩,⟨Z2632,(R (R Z7789 u104 104) u116 116),Z2632,Z2632⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4130 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6856,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z328 71),Z4440,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,Z5442,Z1358,Z1358⟩,⟨Z2242,Z7050,Z2242,Z2242⟩,(R u126 Z3291 126)⟩,⟨⟨Z625,(R Z4887 u76 76),Z625,Z625⟩,⟨Z1586,Z5645,Z1586,Z1586⟩,⟨Z2459,(R (R Z7559 u104 104) u116 116),Z2459,Z2459⟩,Z3528⟩,⟨⟨(R u1 Z817 1),(R (R Z5166 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),Z6246,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2668,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4171 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5335 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z6885,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z361 71),Z4624,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5494,Z1379,Z1379⟩,⟨Z2295,(R (R Z7165 u104 104) u116 116),Z2295,Z2295⟩,Z3337⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1614,Z5742,Z1614,Z1614⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7616 u116 116),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3579⟩,⟨⟨Z873,(R Z5198 u90 90),Z873,Z873⟩,⟨(R u36 Z1826 36),(R Z6558 u28 28),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2825,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5374 u90 90),Z1182,Z1182⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z5543,Z1459,Z1459⟩,⟨(R (R Z2346 u110 110) u125 125),Z7275,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R u7 Z720 7),(R (R Z5097 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,Z5818,Z1655,Z1655⟩,⟨Z2579,(R (R Z7743 u28 28) u104 104),Z2579,Z2579⟩,Z3644⟩,⟨⟨(R Z942 u20 20),Z5228,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,(R Z6746 u116 116),Z1893,Z1893⟩,(R u117 Z2863 117),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5237,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1900 117),(R Z6762 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,⟨⟨(R Z269 u14 14),(R Z4262 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1210,(R Z5381 u90 90),Z1210,Z1210⟩,⟨Z2162,(R Z6922 u28 28),Z2162,Z2162⟩,(R u62 Z3181 62)⟩,⟨⟨Z436,(R (R (R Z4763 u20 20) u76 76) u84 84),Z436,Z436⟩,⟨(R Z1472 u30 30),Z5560,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2362 62),Z7295,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3417⟩,⟨⟨(R u71 Z736 71),(R (R Z5107 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5837,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z7755 u28 28),Z2586,Z2586⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4022 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6827 u116 116),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z316 7),Z4347,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5423,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),(R Z6997 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3244⟩,⟨⟨Z551,(R Z4820 u76 76),Z551,Z551⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨Z2437,(R Z7463 u104 104),Z2437,Z2437⟩,Z3471⟩,⟨⟨Z783,(R (R Z5141 u20 20) u84 84),Z783,Z783⟩,⟨Z1729,Z6014,Z1729,Z1729⟩,⟨Z2652,(R Z7801 u116 116),Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4147 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5317 u90 90),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z6864 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z333 71),Z4527,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5463,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z2257 36),Z7079,(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u78 Z632 78),(R (R Z5058 u20 20) u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1592,Z5711,Z1592,Z1592⟩,⟨(R Z2475 u64 64),(R Z7589 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3547⟩,⟨⟨(R u65 Z840 65),(R (R Z5176 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1802 107),(R Z6362 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u117 Z2758 117),Z3783⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4191 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5344 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z368 71),Z4651,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z5510,Z1390,Z1390⟩,⟨Z2318,Z7195,Z2318,Z2318⟩,Z3353⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1638,Z5766,Z1638,Z1638⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7688 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨Z909,Z5208,Z909,Z909⟩,⟨(R u36 Z1831 36),Z6614,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2850 u56 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z6783 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,⟨⟨(R u78 Z288 78),(R Z4283 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u120 Z1223 120),(R Z5396 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2185 u110 110),Z6934,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z473 78),(R Z4773 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1490,Z5570,Z1490,Z1490⟩,⟨Z2404,(R Z7338 u104 104),Z2404,Z2404⟩,Z3427⟩,⟨⟨(R u71 Z745 71),(R (R Z5113 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5846,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),(R Z7763 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4027 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5287,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),Z4383,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1296,Z5429,Z1296,Z1296⟩,⟨(R u107 Z2235 107),(R Z7017 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3255⟩,⟨⟨Z559,(R Z4862 u76 76),Z559,Z559⟩,⟨Z1566,Z5626,Z1566,Z1566⟩,⟨Z2441,(R (R Z7481 u104 104) u116 116),Z2441,Z2441⟩,Z3500⟩,⟨⟨(R u78 Z798 78),(R (R Z5149 u20 20) u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨Z2658,(R Z7823 u104 104),Z2658,Z2658⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4162 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R Z5325 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u36 Z2035 36),(R Z6869 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z338 7),Z4559,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1370,Z5471,Z1370,Z1370⟩,⟨Z2261,Z7112,Z2261,Z2261⟩,(R u126 Z3306 126)⟩,⟨⟨Z644,(R (R Z5063 u20 20) u84 84),Z644,Z644⟩,⟨Z1600,Z5726,Z1600,Z1600⟩,⟨(R Z2480 u64 64),(R Z7593 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3566⟩,⟨⟨(R u65 Z849 65),(R (R Z5182 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1819 36),(R Z6394 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3823⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4215,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1165 71),(R Z5350 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4692,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,Z5516,Z1427,Z1427⟩,⟨Z2332,Z7231,Z2332,Z2332⟩,Z3373⟩,⟨⟨Z705,(R (R (R Z5086 u20 20) u84 84) u90 90),Z705,Z705⟩,⟨Z1643,Z5772,Z1643,Z1643⟩,⟨(R u121 Z2547 121),(R Z7716 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3612⟩,⟨⟨(R Z915 u90 90),Z5216,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1835 36),(R (R Z6682 u104 104) u116 116),(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u120 (R u117 Z2854 117) 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z5260,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R Z6791 u116 116),Z1925,Z1925⟩,(R u57 Z2941 57)⟩,⟨⟨Z292,(R Z4307 u90 90),Z292,Z292⟩,⟨Z1235,(R Z5402 u90 90),Z1235,Z1235⟩,⟨(R u107 Z2217 107),Z6958,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3211⟩,⟨⟨(R Z515 u43 43),(R Z4778 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1498 u125 125),Z5586,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u43 43),(R Z7378 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3441⟩,⟨⟨(R u71 Z751 71),(R (R Z5119 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7769,Z2619,Z2619⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5296,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6851 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),Z4415,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5437,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2239 107),(R Z7032 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3260 u125 125)⟩,⟨⟨Z599,(R Z4877 u76 76),Z599,Z599⟩,⟨Z1581,Z5633,Z1581,Z1581⟩,⟨Z2454,(R (R Z7529 u28 28) u116 116),Z2454,Z2454⟩,Z3519⟩,⟨⟨(R Z809 u76 76),(R (R Z5155 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1759 u100 100),Z6178,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2663 u116 116),(R Z7828 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5332 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),(R Z6879 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z342 7),Z4583,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨(R u107 Z2274 107),Z7154,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3325⟩,⟨⟨(R u78 Z681 78),(R (R Z5068 u20 20) u84 84),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1604,Z5736,Z1604,Z1604⟩,⟨Z2499,Z7601,Z2499,Z2499⟩,Z3572⟩,⟨⟨(R u65 Z856 65),(R Z5194 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1823 36),(R Z6542 u28 28),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u62 Z2789 62),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5368 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2141,Z6898,Z2141,Z2141⟩,Z3107⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5535,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7265,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R u7 Z714 7),(R (R Z5092 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,Z5782,Z1651,Z1651⟩,⟨Z2560,(R Z7737 u28 28),Z2560,Z2560⟩,Z3616⟩,⟨⟨Z935,Z5224,Z935,Z935⟩,⟨(R u36 Z1839 36),Z6741,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u120 Z2859 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3995 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z5269,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1950,Z6815,Z1950,Z1950⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z308 7),Z4315,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),(R Z5417 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2222 107),(R Z6980 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z538 107),(R (R Z4793 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5606,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2430,(R Z7413 u28 28),Z2430,Z2430⟩,Z3447⟩,⟨⟨Z777,(R (R Z5125 u20 20) u84 84),Z777,Z777⟩,⟨Z1712,(R Z5990 u28 28),Z1712,Z1712⟩,⟨Z2634,(R Z7792 u116 116),Z2634,Z2634⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4131 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z5306,Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z6858 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z329 71),Z4515,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1361,Z5456,Z1361,Z1361⟩,⟨(R u36 Z2253 36),(R Z7051 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u78 Z626 78),(R Z4893 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1588,Z5646,Z1588,Z1588⟩,⟨Z2461,(R Z7562 u116 116),Z2461,Z2461⟩,Z3530⟩,⟨⟨(R u1 Z823 1),(R (R Z5170 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),Z6270,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u36 Z2669 36),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4172 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5338 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),Z6886,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z362 71),Z4627,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1381,Z5498,Z1381,Z1381⟩,⟨Z2299,(R Z7168 u116 116),Z2299,Z2299⟩,Z3339⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5746,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z7625 u104 104) u116 116),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3589⟩,⟨⟨Z882,(R Z5200 u90 90),Z882,Z882⟩,⟨(R u36 Z1827 36),(R (R Z6562 u28 28) u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2842,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,(R Z5375 u90 90),Z1184,Z1184⟩,⟨Z2157,Z6910,Z2157,Z2157⟩,Z3120⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z5544,Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R Z7276 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3390⟩,⟨⟨(R u7 Z722 7),(R (R Z5100 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z5821,Z1656,Z1656⟩,⟨Z2581,(R (R Z7746 u28 28) u116 116),Z2581,Z2581⟩,Z3645⟩,⟨⟨Z943,Z5229,Z943,Z943⟩,⟨(R Z1894 u53 53),(R Z6754 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2864 117),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5239,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1903 117),Z6772,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨⟨(R Z271 u14 14),(R Z4264 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u120 Z1212 120),(R Z5390 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2164,Z6925,Z2164,Z2164⟩,(R u62 Z3182 62)⟩,⟨⟨Z440,(R (R (R Z4766 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨Z1479,Z5564,Z1479,Z1479⟩,⟨(R u62 Z2365 62),Z7314,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3422⟩,⟨⟨(R u71 Z739 71),(R (R Z5108 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R (R Z7757 u28 28) u116 116),Z2596,Z2596⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4023 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5276,Z1077,Z1077⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6839 u28 28),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z317 7),Z4348,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2232 107),(R Z6998 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3245⟩,⟨⟨Z553,(R Z4832 u76 76),Z553,Z553⟩,⟨Z1554,Z5612,Z1554,Z1554⟩,⟨(R u107 Z2438 107),(R Z7469 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3472⟩,⟨⟨(R u78 Z787 78),(R (R Z5142 u20 20) u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1743,(R Z6022 u116 116),Z1743,Z1743⟩,⟨Z2655,(R Z7808 u104 104),Z2655,Z2655⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4150 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z5319 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6865,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z334,Z4528,Z334,Z334⟩,⟨(R Z1366 u28 28),Z5465,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2258,(R Z7080 u116 116),Z2258,Z2258⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z635 78),(R (R Z5059 u20 20) u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1594,Z5715,Z1594,Z1594⟩,⟨(R Z2477 u64 64),(R Z7590 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3550⟩,⟨⟨(R u65 Z843 65),(R (R Z5177 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R Z6363 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u117 Z2761 117),Z3784⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4195,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5345 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z386 u104 104),Z4667,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1391,Z5511,Z1391,Z1391⟩,⟨Z2319,(R Z7200 u116 116),Z2319,Z2319⟩,Z3355⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5081 u20 20) u84 84) u90 90),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1639,Z5767,Z1639,Z1639⟩,⟨(R u121 Z2541 121),(R Z7693 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5209,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u36 Z1832 36),(R Z6622 u116 116),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R Z2851 u53 53),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,Z5245,Z1044,Z1044⟩,⟨(R u117 Z1914 117),Z6786,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2938 57)⟩,⟨⟨Z289,(R Z4286 u90 90),Z289,Z289⟩,⟨(R u120 Z1224 120),(R Z5397 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2187 u110 110),Z6947,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z484 78),(R Z4774 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1495 u125 125),Z5576,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2409,Z7339,Z2409,Z2409⟩,Z3428⟩,⟨⟨(R u71 Z746 71),(R (R Z5114 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5852,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7764 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4030 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5291,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z6844 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),Z4391,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5432,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),(R Z7020 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3257⟩,⟨⟨Z561,(R Z4863 u76 76),Z561,Z561⟩,⟨Z1574,Z5627,Z1574,Z1574⟩,⟨(R u107 Z2444 107),Z7506,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3501⟩,⟨⟨(R u78 Z799 78),(R (R Z5150 u20 20) u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1756,(R Z6130 u28 28),Z1756,Z1756⟩,⟨Z2659,(R Z7824 u104 104),Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4163 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),(R Z5327 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u36 Z2041 36),(R Z6872 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z5472,Z1372,Z1372⟩,⟨(R u36 Z2262 36),Z7142,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3319⟩,⟨⟨Z651,(R (R Z5065 u20 20) u84 84),Z651,Z651⟩,⟨Z1601,Z5727,Z1601,Z1601⟩,⟨Z2486,(R Z7594 u28 28),Z2486,Z2486⟩,Z3568⟩,⟨⟨(R u65 Z851 65),(R (R Z5185 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1820 36),(R Z6410 u28 28),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3824⟩⟩,⟨⟨⟨Z194,Z4221,Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z5363 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u1 Z396 1),Z4731,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5519,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R Z7250 u28 28),Z2334,Z2334⟩,Z3375⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z5773,Z1646,Z1646⟩,⟨(R u121 Z2548 121),(R Z7733 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5220,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u36 Z1836 36),Z6713,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u120 (R u117 Z2855 117) 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1054,Z5261,Z1054,Z1054⟩,⟨Z1928,(R Z6808 u28 28),Z1928,Z1928⟩,(R u57 Z2942 57)⟩,⟨⟨(R u78 Z293 78),(R Z4308 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u57 Z1239 57),(R Z5406 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2219 107),(R Z6961 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3231⟩,⟨⟨(R Z518 u43 43),(R Z4783 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1499 u125 125),Z5598,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u43 43),(R Z7381 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3443⟩,⟨⟨Z754,(R (R Z5120 u20 20) u84 84),Z754,Z754⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z7777 u104 104),Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5297,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),Z4419,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u107 Z2240 107),Z7046,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z620 u14 14),(R Z4883 u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1582,Z5636,Z1582,Z1582⟩,⟨Z2455,Z7532,Z2455,Z2455⟩,Z3521⟩,⟨⟨Z811,(R (R Z5156 u20 20) u84 84),Z811,Z811⟩,⟨(R Z1760 u100 100),(R Z6194 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2664 u116 116),(R Z7830 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4168 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5333 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z6881 u116 116),Z2083,Z2083⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z343 7),Z4587,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,Z5492,Z1376,Z1376⟩,⟨Z2280,Z7155,Z2280,Z2280⟩,Z3326⟩,⟨⟨(R u78 Z683 78),(R (R Z5071 u20 20) u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1605,Z5737,Z1605,Z1605⟩,⟨(R (R Z2501 u104 104) u110 110),Z7605,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3574⟩,⟨⟨Z859,(R Z5195 u90 90),Z859,Z859⟩,⟨(R u36 Z1824 36),(R (R Z6550 u28 28) u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u62 Z2790 62),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5371 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2143,(R Z6899 u116 116),Z2143,Z2143⟩,Z3116⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5540,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7273 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u7 Z716 7),(R (R Z5095 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z5788,Z1652,Z1652⟩,⟨Z2572,(R (R Z7739 u28 28) u116 116),Z2572,Z2572⟩,Z3619⟩,⟨⟨(R Z938 u20 20),Z5225,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1844 36),(R Z6743 u104 104),(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u120 Z2860 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),Z5270,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z6816 u116 116),Z1957,Z1957⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z309 7),Z4327,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1253 57),Z5418,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2223 107),Z6981,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z540 u76 76),(R (R Z4797 u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1541 126),Z5607,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,(R Z7449 u28 28),Z2431,Z2431⟩,Z3449⟩,⟨⟨Z778,(R (R Z5126 u20 20) u84 84),Z778,Z778⟩,⟨(R u36 Z1723 36),Z5998,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2635,(R Z7798 u104 104),Z2635,Z2635⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4135 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5312,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6859,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z330 71),Z4523,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),Z5457,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2254,Z7056,Z2254,Z2254⟩,(R u126 Z3293 126)⟩,⟨⟨(R u78 Z628 78),(R Z4897 u76 76),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1589,Z5652,Z1589,Z1589⟩,⟨Z2463,(R Z7568 u28 28),Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u1 Z825 1),(R (R Z5171 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,(R u36 Z2674 36),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4183 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5339 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6887,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z363 71),Z4628,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z5501,Z1386,Z1386⟩,⟨Z2302,(R Z7170 u116 116),Z2302,Z2302⟩,Z3341⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5752,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z7628 u116 116),Z2507,Z2507⟩,Z3591⟩,⟨⟨Z884,(R Z5202 u90 90),Z884,Z884⟩,⟨(R u36 Z1828 36),(R (R Z6563 u28 28) u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2843,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4258 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,(R Z5376 u90 90),Z1196,Z1196⟩,⟨Z2159,Z6918,Z2159,Z2159⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),Z5545,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z7285 u104 104) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3412⟩,⟨⟨(R u7 Z723 7),(R (R Z5102 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,Z5822,Z1658,Z1658⟩,⟨Z2582,(R (R Z7749 u28 28) u104 104),Z2582,Z2582⟩,Z3649⟩,⟨⟨Z958,Z5233,Z958,Z958⟩,⟨(R Z1895 u53 53),Z6757,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2865 117),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25688 ok25688)
