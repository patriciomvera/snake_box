import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 327687) (lf 747672311913824264) (lf 57349)) (node (lf 22542605918217) (lf 8486340029205837201436) (lf 107759119499332) (lf 22542605918217)) (node (lf 1062970472097415308) (lf 1080976068271767604) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 1103458883646619656) (lf 2007219) (lf 2007219))) (node (node (lf 112711552966797) (lf 1080989262411497483) (lf 828744804740546580) (lf 112711552966797)) (node (lf 12953460909) (lf 11543085096) (lf 12953460909) (lf 12953460909)) (node (lf 122610110881943) (lf 8855392018564662329398) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293449) (lf 1130534358286712852) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 131948911951896) (lf 738672809240461334) (lf 84023517546408279781031942)) (node (lf 532533) (lf 1008923970718318632) (lf 532533) (lf 532533)) (node (lf 1827030) (lf 8855401031261475225664) (lf 1827030) (lf 1827030)) (node (lf 3162431) (lf 1130512369261789222) (lf 3162431) (lf 3162431))) (node (node (lf 6375596055) (lf 1117019159478976536) (lf 101166076461092) (lf 6375596055)) (node (lf 13758931077) (lf 9150449846254446313516) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846502) (lf 8486529211176512684116) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 1130534361642156102) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 131948911951883) (lf 972852293282758664) (lf 1335443)) (node (lf 102815948431523) (lf 918820093004709916) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 1080981565829988404) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 134702523547656) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 837755296490422296) (lf 828752501322055700) (lf 3288473609)) (node (lf 12550824083) (lf 864791188308672552) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 136351656640566) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277077) (lf 1130491477735243802) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233353) (lf 954868679756480536) (lf 7969876227838769135638) (lf 48930482233353)) (node (lf 12953575611) (lf 1080989262411497512) (lf 12953575611) (lf 12953575611)) (node (lf 123709823844512) (lf 8855464081656258527296) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227975) (lf 138000118448170) (lf 3227975) (lf 3227975))) (node (node (lf 15033704604) (lf 1035913683047612444) (lf 792724799251415078) (lf 15033704604)) (node (lf 15503777987) (lf 9150593961442522431532) (lf 15503777987) (lf 15503777987)) (node (lf 13282160193960349040680) (lf 1008923971389489238) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408241) (lf 1130534363252768862) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 12482723851) (lf 7969660049559096819724) (lf 11074084997)) (node (lf 97318390243469) (lf 1080949679992815644) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 126450951569460) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 1130488178260787212) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 116553870016536) (lf 828759098391920660) (lf 12013756563)) (node (lf 101717107859607) (lf 1035930175722176552) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 8855392020763685584954) (lf 16711885015) (lf 16711885015)) (node (lf 3178785) (lf 1130496975696117792) (lf 3178785) (lf 3178785))) (node (node (lf 12483518610) (lf 1117004865827602456) (lf 828752502127362080) (lf 12483518610)) (node (lf 106115624206496) (lf 954857684640104492) (lf 106115624206496) (lf 106115624206496)) (node (lf 1035953273856082082) (lf 8486466156383682871372) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 138000521297968) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 9150359765465805717532) (lf 1071947978162110502) (lf 15235113123)) (node (lf 58829979639883) (lf 954863182198259764) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 15301640282) (lf 62129856929895) (lf 62129856929895)) (node (lf 3187075) (lf 828743704423596040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 1026937269984591883) (lf 828755799320117260) (lf 9740061023700435124228)) (node (lf 1564839) (lf 10469851164) (lf 1564839) (lf 1564839)) (node (lf 121510330671253) (lf 7822284278442500816950) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 1130488178797658132) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 1026915279751708696) (lf 8191327227616722354196) (lf 117108525670547)) (node (lf 136352328261814) (lf 112156226453544) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 131953878499386) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 1130507971080994852) (lf 3260715) (lf 3260715))) (node (node (lf 121506840682645) (lf 1080981565829988376) (lf 999887085186564128) (lf 121506840682645)) (node (lf 1613893) (lf 7822257251347178405932) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 963886874530332756) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 138001460625470) (lf 3440987) (lf 3440987))) (node (node (lf 1026915284114751620) (lf 7084369465202851627036) (lf 104465953521726) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1116994970222805044) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 136354475212896) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 196619) (lf 828750301493461000) (lf 196619) (lf 196619))))) (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 7969759126551875895304) (lf 548869)) (node (lf 57727112241161) (lf 102265050841116) (lf 122052770775120) (lf 57727112241161)) (node (lf 7449747535) (lf 116554273030196) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1103466580228128776) (lf 2023603) (lf 2023603))) (node (node (lf 112161730035853) (lf 15435874311) (lf 6051225691885624573972) (lf 112161730035853)) (node (lf 131954281685164) (lf 112155286732840) (lf 131954281685164) (lf 131954281685164)) (node (lf 118211661586583) (lf 12214550582) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 1130494776001740822) (lf 3244301) (lf 3244301))) (node (node (lf 117659959222418) (lf 918834384642424856) (lf 747680008495218710) (lf 117659959222418)) (node (lf 434205) (lf 14362001448) (lf 434205) (lf 434205)) (node (lf 53332689952801) (lf 1035933474257322048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 1130522264866586662) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732825) (lf 1117024657037197336) (lf 7969876235535350530084) (lf 35736342732825)) (node (lf 125908377247941) (lf 112161729380396) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1035944469642133588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 1130525565817438282) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 954863182198259723) (lf 5682263784414951669772) (lf 1089541)) (node (lf 26941055131685) (lf 8412670146501176623132) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078755344) (lf 131948912263220) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986798647) (lf 1130512367248523272) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 963856087935844376) (lf 8191093040436098662420) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1008906378532012072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 8486367067296275890234) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 1130500273828397082) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 1035933474257109016) (lf 8191327228716233981974) (lf 1269787)) (node (lf 1581121) (lf 1080990361923141672) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 8855473088855513284672) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 1130534359763107882) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 10469310492) (lf 882806693175001126) (lf 1335331)) (node (lf 14564253893) (lf 125355869110316) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098570) (lf 8855464093750886432854) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359091) (lf 5682227753418909384712) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 1026926274868150283) (lf 6051207673089068548108) (lf 13221601413)) (node (lf 792728653582860428) (lf 8855446047466539712540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 131948912394292) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 1130494775330652172) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 29138736029715) (lf 125351036780568) (lf 891813891221798932) (lf 29138736029715)) (node (lf 105015642742935) (lf 12482723880) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1008908577555562554) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 1130512368859136032) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 1008922871206674456) (lf 828753601639006240) (lf 15944730714125)) (node (lf 5033730115) (lf 1035922479140732972) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 112157300310092) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473749) (lf 138002266783818) (lf 3473749) (lf 3473749))) (node (node (lf 55528894275619) (lf 864776894657495068) (lf 1071957877793341482) (lf 55528894275619)) (node (lf 99740291233317385855918090) (lf 1035927976698888244) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1648379043718709326) (lf 868442) (lf 1648379043718709326) (lf 1648379043718709326)) (node (lf 85763786211339) (lf 666607518621007880) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 106507) (lf 117653784674315) (lf 7969786150348663422988) (lf 106507)) (node (lf 1450033) (lf 94561490010152) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 8486367065097252634678) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1130494775867523092) (lf 3252619) (lf 3252619))) (node (node (lf 116558702747794) (lf 11543085080) (lf 7969687076654419230742) (lf 116558702747794)) (node (lf 4228341787) (lf 1117004865827602472) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034775) (lf 7896161332227578953792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 1130514568150859812) (lf 3211569) (lf 3211569))) (node (node (lf 990879889489084564) (lf 1026943867054456856) (lf 7969741127546529169444) (lf 990879889489084564)) (node (lf 55531042086981) (lf 8412553061706957799468) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 963886875604074580) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293535) (lf 1103512763341062206) (lf 3293535) (lf 3293535))) (node (node (lf 1368103) (lf 819740900128636956) (lf 1071965575314260038) (lf 1368103)) (node (lf 1495239061920055308) (lf 963875879145439284) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175186096) (lf 15301689444) (lf 16175186096) (lf 16175186096)) (node (lf 85769020735499) (lf 6125057697579801018376) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548875) (lf 11543085067) (lf 792708308187611144) (lf 548875)) (node (lf 57727649128457) (lf 8265006121918684200988) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 116555346772020) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1103472077786349576) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 868363) (lf 6125039689778361270292) (lf 253963)) (node (lf 3557187619) (lf 123151745187880) (lf 3557187619) (lf 3557187619)) (node (lf 8191327264458147414166) (lf 123157516910646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162383) (lf 138001058545686) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 100062672109592) (lf 792716003158392854) (lf 13745439023113)) (node (lf 35738356244535) (lf 737320) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 8412724209487914467392) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178821) (lf 1130534359494672422) (lf 3178821) (lf 3178821))) (node (node (lf 53328528744465) (lf 85765396955164) (lf 909817291662245924) (lf 53328528744465)) (node (lf 8412670172895966150788) (lf 8855392013067104190508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 1080980466318524500) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391851) (lf 138003205521488) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 6272559594774731063308) (lf 4630585349)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 1035951066443415604) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 1130522262853320712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1035913683047514136) (lf 747678907372978196) (lf 1812127763)) (node (lf 65425170161703) (lf 1080963973643681832) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987498068) (lf 105565599039546) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3490073) (lf 1130514567479771162) (lf 3490073) (lf 3490073))) (node (node (lf 85232590831888008332066826) (lf 12885426200) (lf 6125039693076896153626) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 868392) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024035) (lf 9150666030031676768320) (lf 6913024035) (lf 6913024035)) (node (lf 3391821) (lf 1103490772168654896) (lf 3391821) (lf 3391821))) (node (node (lf 2886000675) (lf 7084324429206577840156) (lf 972878685722574886) (lf 2886000675)) (node (lf 14497136836) (lf 1116987273641803820) (lf 14497136836) (lf 14497136836)) (node (lf 16175177957) (lf 126458199326806) (lf 16175177957) (lf 16175177957)) (node (lf 3252619) (lf 6493884492663606050824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 954875276826345483) (lf 6051225687487578062860) (lf 73735)) (node (lf 1062946280693858444) (lf 8855464061865049227292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522515988) (lf 16107044916) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056379) (lf 1130512367516958732) (lf 2056379) (lf 2056379))) (node (node (lf 29139004497941) (lf 136347495235608) (lf 101165002719252) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 1008911876090232872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 123157785346106) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 134700912672800) (lf 3211559) (lf 3211559))) (node (node (lf 2214830101) (lf 1080980466318344216) (lf 909828290536620064) (lf 2214830101)) (node (lf 14161584323) (lf 11543150636) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681061) (lf 9150611993433217990732) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408215) (lf 138003206307928) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 85767947190300) (lf 101166881767472) (lf 55528894341157)) (node (lf 13691871426) (lf 918836583665713204) (lf 13691871426) (lf 13691871426)) (node (lf 16108085478) (lf 125359358771296) (lf 16108085478) (lf 16108085478)) (node (lf 102258473893899) (lf 6493929528659879837704) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1155085) (lf 7114276875) (lf 101164465848332) (lf 1155085)) (node (lf 62126769446957) (lf 918828887084204072) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 7896125297933001785398) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 134702523645972) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 112155286732824) (lf 7969714098252183502870) (lf 1237015)) (node (lf 1126004372998078618) (lf 1008922871206674472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 954868681233039424) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391797) (lf 134701181108260) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 1117015860944044056) (lf 7969759141945038684196) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 9150422824656682041388) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407143526599) (lf 1035944469373599828) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 138001863278660) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120682653817520134) (lf 819740901202378780) (lf 118759604551760) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 1035933474257109044) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 1080990361923174502) (lf 974899) (lf 974899)) (node (lf 105557411561479) (lf 738665111048454152) (lf 105557411561479) (lf 105557411561479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 6040223755) (lf 101164197412872) (lf 77978150488493595035746308)) (node (lf 10994736873683535806474) (lf 8855301932278463594524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 117653784674356) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 1103475376321282056) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 85764591550488) (lf 720657311219318804) (lf 2214731789)) (node (lf 12550856883) (lf 131948911951912) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 8855473083357955145782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 137998776270870) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 963872580610506776) (lf 972878684648833046) (lf 48929945346057)) (node (lf 1432179870104240158) (lf 1080987063388209192) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 123709958095064) (lf 9150593972437638709312) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293509) (lf 1130507971483648042) (lf 3293509) (lf 3293509))) (node (node (lf 87046201075363972919820304) (lf 954848888546983964) (lf 972867686445547556) (lf 87046201075363972919820304)) (node (lf 12027664488512300269574) (lf 117659287601196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454227497) (lf 136353669906516) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162479) (lf 138004682096720) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 1035930175722176519) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 130304007577771) (lf 8486466129995403804700) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839151123) (lf 1035953265466703924) (lf 5839151123) (lf 5839151123)) (node (lf 1117028512710705334) (lf 1130534357481406472) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 10469212184) (lf 8781397857995132813332) (lf 14161191059)) (node (lf 101717107957927) (lf 954865381221548072) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 918836585679126586) (lf 14564384981) (lf 14564384981)) (node (lf 3244315) (lf 137999044902938) (lf 3244315) (lf 3244315))) (node (node (lf 102265051635858) (lf 1026932871938015256) (lf 101165405175834) (lf 102265051635858)) (node (lf 106115288670369) (lf 819749693805723692) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 8486457149184428113996) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 138000521101360) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 8412490002516081475612) (lf 972868784883367974) (lf 15235063971)) (node (lf 14497136776) (lf 136350985551916) (lf 14497136776) (lf 14497136776)) (node (lf 15906676909) (lf 136353804124246) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 5903624711100845686792) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 112157300195339) (lf 828752500785184780) (lf 1122313)) (node (lf 1958065) (lf 8855473069064303984668) (lf 1958065) (lf 1958065)) (node (lf 119311307530389) (lf 8412553067204515938358) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 137998105182220) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 864785690750451736) (lf 972858889278717972) (lf 46732801187861)) (node (lf 12886417590) (lf 1080969471201902632) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 126456320278586) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1130496975964553252) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682651) (lf 1008923970718318616) (lf 1071957877122252832) (lf 121506840682651)) (node (lf 15235342531) (lf 8412535047308448284716) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 13691076684) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227993) (lf 138004682702958) (lf 3227993) (lf 3227993))) (node (node (lf 125905692565667) (lf 85769020932124) (lf 96764003221552) (lf 125905692565667)) (node (lf 1679437) (lf 1026922976333217844) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1080987063388291168) (lf 62129856716849) (lf 62129856716849)) (node (lf 6039994379) (lf 675614717875765256) (lf 6039994379) (lf 6039994379)))) (node (node (node (lf 81000833945388945089052676) (lf 123152416636939) (lf 1071933684510949388) (lf 81000833945388945089052676)) (node (lf 11215908654132547092496) (lf 1026915279751708712) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038939215151126) (lf 9150503894947532996662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 137998642053140) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 123151745187864) (lf 828752501456273430) (lf 84022336846697872777953286)) (node (lf 532539) (lf 1080980466318344232) (lf 532539) (lf 532539)) (node (lf 15034212566) (lf 8265105220901695832128) (lf 15034212566) (lf 15034212566)) (node (lf 3359031) (lf 1130500274633703462) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 1117018059967332376) (lf 792723701350400036) (lf 2080595991)) (node (lf 125907840311491) (lf 864785692495446060) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 1008922871877861460) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 134703462613062) (lf 3375461) (lf 3375461))) (node (node (lf 127005875298467) (lf 7527109337371195686940) (lf 118759604682840) (lf 127005875298467)) (node (lf 990904631520952460) (lf 12885426228) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1666396739890462770) (lf 136354877866086) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123151745089547) (lf 6494001586253917896712) (lf 123151745089547) (lf 123151745089547)))))) (node (node (node (node (node (lf 90117) (lf 327691) (lf 8781397851398063046664) (lf 90117)) (node (lf 57727112241189) (lf 837755299711893532) (lf 1071964470836527172) (lf 57727112241189)) (node (lf 5436465227) (lf 1117004865827602484) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 1130480481410842632) (lf 2056439) (lf 2056439))) (node (node (lf 94568470126724) (lf 15301640199) (lf 675621313334919188) (lf 94568470126724)) (node (lf 16174686381) (lf 100059182432296) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 116560447045686) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 1130488178931875862) (lf 3326217) (lf 3326217))) (node (node (lf 118209782145171) (lf 136347495333912) (lf 828753600967917590) (lf 118209782145171)) (node (lf 532525) (lf 1035945568885194792) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 9150548936441364922432) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 1130514568285077542) (lf 3211583) (lf 3211583))) (node (node (lf 6375858207) (lf 15435874328) (lf 1071957877390688292) (lf 6375858207)) (node (lf 15369674949) (lf 105564659515436) (lf 15369674949) (lf 15369674949)) (node (lf 1071983720075411622) (lf 8855464092651374805076) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539301) (lf 134703731048522) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 425991) (lf 8781650052977196253192) (lf 1597587)) (node (lf 12550758563) (lf 112160655638556) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226540220432) (lf 1117010363385823284) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 138001058430984) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 864776894657298456) (lf 7305649324896429572116) (lf 5435957257)) (node (lf 3557187621) (lf 918834384642424872) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 7822284280641524072506) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 1130493676758532122) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421454868) (lf 963875879145439256) (lf 7969903249436533407766) (lf 10330573015638421454868)) (node (lf 12953575607) (lf 1117018059967332392) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 9150611986836148224064) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 1130522265135022122) (lf 3260743) (lf 3260743))) (node (node (lf 123158188531868) (lf 85769020833820) (lf 7969786164642314584102) (lf 123158188531868)) (node (lf 15503909063) (lf 123156845821996) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860028456) (lf 8855446079352376918102) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3441009) (lf 134706147213416) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221568645) (lf 954868679756480523) (lf 8191020978444014092300) (lf 13221568645)) (node (lf 130304007577765) (lf 10469720092) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1080990361923141684) (lf 14430134467) (lf 14430134467)) (node (lf 206716307046488) (lf 1130491476795719692) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161240211) (lf 117653515862040) (lf 792714903646765076) (lf 14161240211)) (node (lf 135802102669463) (lf 102261695397928) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 9150539925943575281722) (lf 15101272277) (lf 15101272277)) (node (lf 3211553) (lf 1130500274231050272) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 13690830872) (lf 738678305187987488) (lf 1286173)) (node (lf 106115221553312) (lf 963864884029063212) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876069) (lf 8855401037858544992332) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 1103512762401538096) (lf 3375445) (lf 3375445))) (node (node (lf 8338730055520019054755) (lf 94568469331996) (lf 792726998274670634) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 963870381587218484) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929871) (lf 126450951569498) (lf 62129856929871) (lf 62129856929871)) (node (lf 3219847) (lf 666607517010395144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098481635332) (lf 116555346771979) (lf 7453250294686092181516) (lf 9740061028098481635332)) (node (lf 1958055) (lf 9150666010240467468316) (lf 1958055) (lf 1958055)) (node (lf 9003002018649834406084) (lf 7896071254737473241142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 1130491477332590612) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 1035922479140667416) (lf 972858890352525332) (lf 117108525670533)) (node (lf 16644571321) (lf 1026932871938015272) (lf 16644571321) (lf 16644571321)) (node (lf 14832738461) (lf 136351925076026) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 1103489671851704356) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682637) (lf 1117010363385823256) (lf 6494001601647080685604) (lf 121506840682637)) (node (lf 46734412128323) (lf 7896044227642150830124) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616135) (lf 8265105231896812109908) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 1130522266477199422) (lf 3473755) (lf 3473755))) (node (node (lf 125355399856260) (lf 7527091322972686172188) (lf 1071961177267748926) (lf 125355399856260)) (node (lf 1495239061920104516) (lf 12482723892) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175186156) (lf 8855473108646722584676) (lf 16175186156) (lf 16175186156)) (node (lf 85767946993675) (lf 720650712538939400) (lf 85767946993675) (lf 85767946993675))))) (node (node (node (node (lf 155655) (lf 94565113888779) (lf 828759097586614280) (lf 155655)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 999917871512141912) (lf 26940786647049)) (node (lf 5302214727) (lf 1008922871206674484) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1130488177992351752) (lf 2056419) (lf 2056419))) (node (node (lf 918828892453707908) (lf 15435874315) (lf 6125012668180596998164) (lf 918828892453707908)) (node (lf 1466419) (lf 116553870114856) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 8486511180285328752694) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 1130496975025029142) (lf 3260685) (lf 3260685))) (node (node (lf 14362787991) (lf 954863182198259736) (lf 6494019608349008805910) (lf 14362787991)) (node (lf 368669) (lf 123151745499176) (lf 368669) (lf 368669)) (node (lf 53332287299617) (lf 1080969471202115648) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 1130525563401519142) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 16107044888) (lf 891802891542118436) (lf 53328528777241)) (node (lf 117111747289221) (lf 7896161321232462676012) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 8855473099850629562452) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309929) (lf 134703731245130) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 100061598367755) (lf 5903624713299868942348) (lf 872488965)) (node (lf 3288703019) (lf 8486457122796149047324) (lf 3288703019) (lf 3288703019)) (node (lf 1728595) (lf 136347495645236) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1130514566271811592) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 85767946993688) (lf 738671709728833556) (lf 1204243)) (node (lf 1499191) (lf 1026920777309929512) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 864793390150582330) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 1130507970409906202) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 105560230330392) (lf 972859989864153110) (lf 50031738724379)) (node (lf 4362592305) (lf 1117019159478976552) (lf 4362592305) (lf 4362592305)) (node (lf 6778806307) (lf 126456722931776) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 134702523875376) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 774704901304713244) (lf 891813892429758502) (lf 2617548835)) (node (lf 13356277897) (lf 8855473077860397006892) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545429098538) (lf 125358687682646) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391859) (lf 5903588682303826657288) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 12885426183) (lf 6272568601973985820684) (lf 11074183301)) (node (lf 1062946280693907620) (lf 9150593952646429409308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 46734814781461) (lf 136347495776308) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521802424) (lf 1130496974353940492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46730922074131) (lf 126450682626072) (lf 101165002522644) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 918839882200645672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570708) (lf 102261695660090) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227941) (lf 1130514567882424352) (lf 3227941) (lf 3227941))) (node (node (lf 1946378261) (lf 1026937269984591896) (lf 7969741125347505913888) (lf 1946378261)) (node (lf 5033746499) (lf 94565113954348) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 13690945612) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490133) (lf 16443179088) (lf 3490133) (lf 3490133))) (node (node (lf 29140078370853) (lf 918820090991247388) (lf 909820590197129258) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 1080963973643681844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1648379043718676558) (lf 16107044954) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 2684551179) (lf 5903633718300100444168) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 221195) (lf 1035945568885194763) (lf 891813890684928012) (lf 221195)) (node (lf 35737416605737) (lf 819749693805658152) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 8855301946572114755638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 1130496974890811412) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 100059182432280) (lf 6051252714582900473878) (lf 116558232961156)) (node (lf 3959775259) (lf 13690830888) (lf 3959775259) (lf 3959775259)) (node (lf 53332690034719) (lf 8265096213702441074752) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244337) (lf 134701180911652) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489084556) (lf 1035951066443415576) (lf 747687705076613156) (lf 990879889489084556)) (node (lf 46734412128261) (lf 8486340038001930223660) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 8855401042256591503444) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 8264961085922410414108) (lf 972888582535184458) (lf 56628540153895)) (node (lf 130305886871749) (lf 105559156588596) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175169712) (lf 9150666049822886068324) (lf 16175169712) (lf 16175169712)) (node (lf 1080949679992307723) (lf 6272631650169745866760) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 286739) (lf 116553870114827) (lf 8781442887394336833544) (lf 286739)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1080980466318344244) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1130493675550572552) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 16107044871) (lf 828750302298767380) (lf 647199)) (node (lf 3959873587) (lf 125351036878888) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 8486529194683838267446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211535) (lf 1130507970141470742) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346069) (lf 1080963973643681816) (lf 7969786155846221561878) (lf 48929945346069)) (node (lf 35738356244511) (lf 1026943867054456872) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212065) (lf 8486511185782886891584) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195205) (lf 1103478677137915946) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 819740897712603164) (lf 972867685371740196) (lf 53330676293657)) (node (lf 1630279) (lf 9150539918246993887276) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 14227947604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3441003) (lf 138003608223824) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 954865381221548043) (lf 6493920523659648335884) (lf 1409392645)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1080987063388209204) (lf 5704933395) (lf 5704933395)) (node (lf 16577781975) (lf 1130525561388253192) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 85769020735512) (lf 7969741118750436147220) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 12214255656) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210438565912) (lf 7822338323837052616762) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3522841) (lf 137999044706330) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897477251082) (lf 954875276826345496) (lf 7969732114849716273178) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 1117024657037197352) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 131954281152576) (lf 7181459523) (lf 7181459523)) (node (lf 3440973) (lf 1130512369932877872) (lf 3440973) (lf 3440973))) (node (node (lf 11208532131) (lf 7527046286976412385308) (lf 999900283486847014) (lf 11208532131)) (node (lf 118760544960648) (lf 11543593004) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177933) (lf 14362165334) (lf 16175177933) (lf 16175177933)) (node (lf 3375481) (lf 828739306377019400) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188423) (lf 112156226453515) (lf 6125012663782550487052) (lf 188423)) (node (lf 1450155) (lf 9150611967044938924060) (lf 1450155) (lf 1450155)) (node (lf 1531270608053633044) (lf 16643981364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 1103492968776024076) (lf 2056429) (lf 2056429))) (node (node (lf 46731190542357) (lf 327704) (lf 8781505944386189901844) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1026926274868150312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 125356808634426) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 1130534359092019232) (lf 3227943) (lf 3227943))) (node (node (lf 1946329101) (lf 1117009263874179096) (lf 101165807829024) (lf 1946329101)) (node (lf 15235326147) (lf 6863008545114027376684) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 125358016593996) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 138003608961118) (lf 3424599) (lf 3424599))) (node (node (lf 55528894275589) (lf 1008892084880834588) (lf 1071957878195994672) (lf 55528894275589)) (node (lf 1671371) (lf 954865381221548084) (lf 1671371) (lf 1671371)) (node (lf 1974385) (lf 1035951066711900256) (lf 1974385) (lf 1974385)) (node (lf 112155286503435) (lf 828744803935240200) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 24740152582149) (lf 737287) (lf 1071957875780075532) (lf 24740152582149)) (node (lf 62125695672337) (lf 954857684640038952) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 8265060179407863906358) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 1130507970007253012) (lf 3482023) (lf 3482023))) (node (node (lf 30238247673875) (lf 116553870114840) (lf 720658410730946582) (lf 30238247673875)) (node (lf 1126004372998013082) (lf 1026937269984591912) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105784551419033653416149022) (lf 8855392024062220468288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 1130534359360454692) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 15033171992) (lf 828759099465662500) (lf 2214846487)) (node (lf 14295802051) (lf 102266124582956) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 14227816532) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 1130525565414785092) (lf 3440993) (lf 3440993))) (node (node (lf 10847144912192706764806) (lf 8855256896282189807644) (lf 122058139484240) (lf 10847144912192706764806)) (node (lf 121509793800333) (lf 105560230330420) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 15435907174) (lf 811091) (lf 811091)) (node (lf 105557411561483) (lf 7969732104954111623176) (lf 105557411561483) (lf 105557411561483))))) (node (node (node (node (lf 1204357) (lf 125351036878859) (lf 1071957875511640072) (lf 1204357)) (node (lf 10994736881380184383498) (lf 9150449837458353291292) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62128917192781) (lf 1008923970718318644) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1130496974085505032) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 774704900767711256) (lf 6125057704176870785044) (lf 3288473613)) (node (lf 12282388643) (lf 136347495333928) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 126456051843126) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 1130522263792844822) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 102260621656088) (lf 101165136936982) (lf 18143619751945)) (node (lf 1432179870104207390) (lf 1117015860944044072) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1013431976714764448) (lf 123158187999296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342661) (lf 1130511270018580522) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972919787536) (lf 963856087935942684) (lf 1071946878650482724) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 1116987273641672748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 1080981565830021206) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 1130525566756962392) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 102261695397895) (lf 7305577262904345001996) (lf 4630814725)) (node (lf 95119232770189) (lf 8855401011470265925660) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1080989262411497524) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 1103463281961631756) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 94560953106456) (lf 6494019607249497178132) (lf 10403111059)) (node (lf 101717107957911) (lf 963872580610506792) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043093) (lf 112162668904506) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 1130534358689366042) (lf 3277083) (lf 3277083))) (node (node (lf 10470252690) (lf 1035940071326973976) (lf 972878684917268506) (lf 10470252690)) (node (lf 869299194036617376) (lf 837764092583641132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 954875278302806092) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 1130522265537675312) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 8486276978811053899804) (lf 91266445082662) (lf 12013854883)) (node (lf 14497120392) (lf 837769590141796404) (lf 14497120392) (lf 14497120392)) (node (lf 15906480301) (lf 1035951066443415642) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 6051198663690790535176) (lf 3473785) (lf 3473785)))) (node (node (node (lf 22541666230281) (lf 1080976068271767563) (lf 7453223273088327909388) (lf 22541666230281)) (node (lf 1400999) (lf 9150620974244193681436) (lf 1400999) (lf 1400999)) (node (lf 117112149942421) (lf 8486340043499488362550) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 1130525561656688652) (lf 1941725) (lf 1941725))) (node (node (lf 46732801122309) (lf 954857684640038936) (lf 999880487445594132) (lf 46732801122309)) (node (lf 136352328261814) (lf 1116998268757737512) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 1080966172667363386) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 1103478676735262756) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 1026938369496236056) (lf 87967910199328) (lf 86322065875085)) (node (lf 14161633475) (lf 100067101294636) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 9150666036628746534988) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342681) (lf 1130511271360757822) (lf 3342681) (lf 3342681))) (node (node (lf 125905692565637) (lf 1080949679992504348) (lf 8191327243009885143088) (lf 125905692565637)) (node (lf 44535388921925) (lf 1035930175722176564) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 15033253984) (lf 62129454063665) (lf 62129454063665)) (node (lf 125351036649483) (lf 5903651732698609958920) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 81000834017446539126980612) (lf 1117015860944044043) (lf 5903633724897170210836) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 1035922479140667432) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511405016791359471638) (lf 112162400469046) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 1130525562193559572) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 125351036878872) (lf 738672807629848598) (lf 84023517438318590189256710)) (node (lf 483381) (lf 1117009263874179112) (lf 483381) (lf 483381)) (node (lf 15034212566) (lf 8412679173491640680512) (lf 15034212566) (lf 15034212566)) (node (lf 3408183) (lf 134702523793446) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 15301640216) (lf 8781442902787499622436) (lf 4228112411)) (node (lf 125908377182403) (lf 8265006130714777223212) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 8855446078252865290324) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 138001997496390) (lf 3391845) (lf 3391845))) (node (node (lf 15503646887) (lf 837755298638151708) (lf 1071975470918910040) (lf 15503646887)) (node (lf 1062962225558880396) (lf 963882476215304244) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 16107044970) (lf 2023669) (lf 2023669)) (node (lf 125351036780555) (lf 828753600028393480) (lf 125351036780555) (lf 125351036780555)))))) (node (node (node (node (node (lf 155653) (lf 837764092583575559) (lf 6494019600652427411464) (lf 155653)) (node (lf 26940786663433) (lf 8855274910680699322396) (lf 1071967769371410506) (lf 26940786663433)) (node (lf 5436465223) (lf 13690830900) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 1130484879457419272) (lf 2023651) (lf 2023651))) (node (node (lf 112160656171140) (lf 15301640203) (lf 7969669061156398088212) (lf 112160656171140)) (node (lf 16174817457) (lf 102258474123304) (lf 16174817457) (lf 16174817457)) (node (lf 135804250415255) (lf 8855401025763917086774) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 1130491477466808342) (lf 3178765) (lf 3178765))) (node (node (lf 12215050386) (lf 426008) (lf 747680006884605974) (lf 12215050386)) (node (lf 532509) (lf 117654858416168) (lf 532509) (lf 532509)) (node (lf 53332690018385) (lf 117660629778496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 134701315129382) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 131948912394264) (lf 7969849213937586257956) (lf 1318945)) (node (lf 14295801989) (lf 918828888023990316) (lf 14295801989) (lf 14295801989)) (node (lf 1108012517094375590) (lf 9150611997831264501844) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359079) (lf 138002265931850) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 425995) (lf 1071931485487693832) (lf 1597603)) (node (lf 102266125508770) (lf 7896161312436369653788) (lf 102266125508770) (lf 102266125508770)) (node (lf 101553901350691461298487312) (lf 14362001460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 1103486371437723656) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 918820090991050776) (lf 738671708118220820) (lf 3288604689)) (node (lf 3557187605) (lf 954863182198259752) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348761) (lf 8265006138411358617658) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211543) (lf 1130494776270176282) (lf 3211543) (lf 3211543))) (node (node (lf 10330573011789929414664) (lf 1008911876090232856) (lf 972859988790345750) (lf 10330573011789929414664)) (node (lf 12819325111) (lf 15301640232) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 125357211287616) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 1130525563669954602) (lf 3293511) (lf 3293511))) (node (node (lf 15033958561) (lf 1080949679992406044) (lf 792724800862027814) (lf 15033958561)) (node (lf 127008023044291) (lf 8855464070661142249516) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076801067) (lf 9150593984532266614870) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457393) (lf 138004682096744) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 105559156588555) (lf 666609717644263436) (lf 10000375941)) (node (lf 130304007577741) (lf 8486511165991677591580) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 1117019159478976564) (lf 14430134419) (lf 14430134419)) (node (lf 136905775325369) (lf 1103472078054785036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 6040125464) (lf 7969786154746709934100) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1080966172666970152) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 116560715481146) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 134702523744288) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 963886874261880856) (lf 7969732118148251156512) (lf 18143888236565)) (node (lf 1597507) (lf 1008900880973856812) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 117661435084876) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391829) (lf 1130534360165761072) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 819740897712701468) (lf 7969786166841337839658) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 100061598367796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 15435874394) (lf 61030076833871) (lf 61030076833871)) (node (lf 3416479) (lf 7969660047360073564168) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061028098951421958) (lf 14227767303) (lf 7969759128750899150860) (lf 9740061028098951421958)) (node (lf 1958079) (lf 131951865233436) (lf 1958079) (lf 1958079)) (node (lf 9003002018649834406036) (lf 8265006136212335362102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 1103472078591655956) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 1080958476085461016) (lf 8781650059574266019860) (lf 85771907383428)) (node (lf 1531963) (lf 1035940071326973992) (lf 1531963) (lf 1531963)) (node (lf 1008927826794610844) (lf 9150503900445091135552) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3326251) (lf 1130511269615927332) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 14362001432) (lf 828753601907441700) (lf 121506572181645)) (node (lf 55530505150531) (lf 837764094731173932) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 8412679184486756958292) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 1130525565012131902) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 107764488405060) (lf 1026915284114751620)) (node (lf 1495239061920104460) (lf 918839882200645684) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507124990128) (lf 9150621013826612281444) (lf 132507124990128) (lf 132507124990128)) (node (lf 1026906483658555403) (lf 7969714090555602108424) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 155659) (lf 1080958476085461003) (lf 792708306576998408) (lf 155659)) (node (lf 57727649128485) (lf 7896071240443822080028) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 1026937269984591924) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1103469878763061256) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 131948912394251) (lf 828747003763834900) (lf 253969)) (node (lf 3691421747) (lf 117653515960360) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1008906379203444790) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 1130500273559961622) (lf 3293453) (lf 3293453))) (node (node (lf 117659959222418) (lf 963870381587218456) (lf 7969759134248457289750) (lf 117659959222418)) (node (lf 11658630516849915559964) (lf 7114276904) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1585320401457315920) (lf 1116998268757950528) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 134701315325990) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 16643981336) (lf 909817290051633188) (lf 53330676293661)) (node (lf 125907840311429) (lf 8265096202707324796972) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 9150621005030519259220) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 138002266128458) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 1080963973643681803) (lf 6051198665889813790732) (lf 1409359877)) (node (lf 26941055131661) (lf 954848890023739420) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 737332) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 134699301863432) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 1008892084880637976) (lf 6494001592850987663380) (lf 1543675923)) (node (lf 34638307680295) (lf 1035927976698888232) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 8855301948771138011194) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326231) (lf 1130511268944838682) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 1080969471201902616) (lf 8781650060673777647638) (lf 50031738740763)) (node (lf 4362592289) (lf 15435874344) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 1116998268758081600) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 138001058758704) (lf 3244363) (lf 3244363))) (node (node (lf 2885984291) (lf 6715389547731715719196) (lf 909828290939273254) (lf 2885984291)) (node (lf 14564253833) (lf 126455380754476) (lf 14564253833) (lf 14564253833)) (node (lf 1630363545428901930) (lf 8855473100950141190230) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424627) (lf 6051162634893771505672) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 6493929530858903093260) (lf 13221666949)) (node (lf 1062946280693907596) (lf 123155772080156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 868404) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 1130500272888872972) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46731190509587) (lf 7113867288) (lf 972878684514615316) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 954868679756480552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1080966172667232314) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 137999447359520) (lf 3309861) (lf 3309861))) (node (node (lf 1946378253) (lf 1035944469373550616) (lf 747685506053357600) (lf 1946378253)) (node (lf 13356277955) (lf 1080958476085526572) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 8486511192379956658252) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 16845832272) (lf 3539285) (lf 3539285))) (node (node (lf 55528357437477) (lf 954848888547082268) (lf 101166881570864) (lf 55528357437477)) (node (lf 13691871426) (lf 12214255668) (lf 13691871426) (lf 13691871426)) (node (lf 1648378493627318350) (lf 16643981402) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 100059182202887) (lf 6051207670890045292552) (lf 100059182202887) (lf 100059182202887)))) (node (node (node (lf 352267) (lf 117654858416139) (lf 101164465651724) (lf 352267)) (node (lf 26941055115281) (lf 837764092583575592) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761367) (lf 105565330604086) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 1103478675661520916) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 102258474123288) (lf 828750302432985110) (lf 954848892909928580)) (node (lf 34638576050203) (lf 963886874261880872) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 8412670166292385923136) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 137999715794980) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 123152416636952) (lf 8781397866791225835556) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 837764095804915756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798918) (lf 9150548947436481200212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 1130512371275055172) (lf 3342687) (lf 3342687))) (node (node (lf 10846928731713944436742) (lf 8412535038512355262492) (lf 111063023288394) (lf 10846928731713944436742)) (node (lf 112713566560397) (lf 1008911876090232884) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 131956697071716) (lf 974947) (lf 974947)) (node (lf 10469212171) (lf 6493992579054663139336) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 548883) (lf 117653515960327) (lf 101164197216264) (lf 548883)) (node (lf 58827831877675) (lf 8486367050803601473564) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1117009263874179124) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1103473177297993736) (lf 1728691) (lf 1728691))) (node (node (lf 9961593097067841011718) (lf 16107044875) (lf 720657309608706068) (lf 9961593097067841011718)) (node (lf 3691405347) (lf 126450682724392) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 125356540198966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 1130512368188047382) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 12214255640) (lf 909828289865531414) (lf 18143619768329)) (node (lf 11732417495893935570974) (lf 1035951066443415592) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123710025179297) (lf 1008911876761583680) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 1130500274902138922) (lf 3227973) (lf 3227973))) (node (node (lf 87045020344130017658339344) (lf 837755296490520604) (lf 90166933454884) (lf 87045020344130017658339344)) (node (lf 56630687883331) (lf 116559775957036) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500754985) (lf 9150666041026793046100) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457387) (lf 16442523728) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 102260621656075) (lf 828743704692031500) (lf 2483134469)) (node (lf 97318390292645) (lf 963856088204754972) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1117015860944044084) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 134699302060040) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1080949679992307736) (lf 8191102047635353419796) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 864793387331960872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498008) (lf 918836584605384762) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162395) (lf 1130522264061280282) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897410068490) (lf 963882476215304216) (lf 828753601236353050) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 16107044904) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459491) (lf 136352327729216) (lf 7181459491) (lf 7181459491)) (node (lf 3457357) (lf 1130514568956166192) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 7822194192156302082076) (lf 101166210678822) (lf 11476967587)) (node (lf 13289160840) (lf 9150666019036560490540) (lf 13289160840) (lf 13289160840)) (node (lf 16175177901) (lf 9150666042126304673878) (lf 16175177901) (lf 16175177901)) (node (lf 3408249) (lf 5534689829625983565832) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 6051252709085342334988) (lf 319495)) (node (lf 1450151) (lf 125354795368476) (lf 1450151) (lf 1450151)) (node (lf 1531272257522401300) (lf 7084387493895012302902) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 1130514566540247052) (lf 2056413) (lf 2056413))) (node (node (lf 29138736029701) (lf 94561490010136) (lf 891794095449096212) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 1035933474257109032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 1035930175990972474) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260711) (lf 1103473179177041956) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 14227767320) (lf 972878685319921696) (lf 88521223397525)) (node (lf 13624729795) (lf 7084369473998944649260) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1035940071595622476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490135) (lf 16443179112) (lf 3490135) (lf 3490135))) (node (node (lf 88253503491431971867082756) (lf 1026906483658752028) (lf 855780691592855600) (lf 88253503491431971867082756)) (node (lf 13691871426) (lf 963872580610506804) (lf 13691871426) (lf 13691871426)) (node (lf 62129856913489) (lf 8855473106447699329120) (lf 62129856913489) (lf 62129856913489)) (node (lf 116553869885451) (lf 675614716265152520) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 42334217805837) (lf 737291) (lf 909804097522712588) (lf 42334217805837)) (node (lf 62126769446953) (lf 94564040146984) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 8486421108292781178934) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1130512368053829652) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 117653515960344) (lf 6272631657866327261206) (lf 30238650343447)) (node (lf 1126002723126591642) (lf 1035944469373550632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913153249393756454942) (lf 9150539929242110165056) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506485) (lf 1130496976098770982) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 1035953265466703896) (lf 792723699739787300) (lf 4228128799)) (node (lf 15369543875) (lf 7822284272944942678060) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 8412724220483030745172) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 1130534361507938372) (lf 3490145) (lf 3490145))) (node (node (lf 10847144912192639614982) (lf 100066027552796) (lf 12348883024) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 1080969471201902644) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 9150666050922397696102) (lf 811059) (lf 811059)) (node (lf 112155286634503) (lf 738665112659066888) (lf 112155286634503) (lf 112155286634503))))) (node (node (node (node (lf 1335429) (lf 7113965579) (lf 74773770665992) (lf 1335429)) (node (lf 10994736881380117200906) (lf 105563585773596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395921) (lf 1026938369496236084) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007253) (lf 1103478674856214536) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 85765396856856) (lf 6272631656766815633428) (lf 5435957261)) (node (lf 12282388627) (lf 426024) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 12214681654) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 1130525562327777302) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233365) (lf 102261695397912) (lf 1071957876451164182) (lf 48930482233365)) (node (lf 1432179320012849182) (lf 15033172008) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 123709958095008) (lf 8486529200181396406336) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162439) (lf 1130512369530224682) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454621) (lf 1008892084880736284) (lf 828755801064947750) (lf 123708011454621)) (node (lf 12027736550504854511622) (lf 11543461932) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66528037642281) (lf 14362034262) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309935) (lf 1130534362850115672) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 102261695397899) (lf 7453151215494289850380) (lf 9463472261)) (node (lf 130303739125925) (lf 117658213859356) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 1117018059967332404) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264484952) (lf 1130484879725854732) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013723795) (lf 3489988632) (lf 828755799856988180) (lf 12013723795)) (node (lf 105015777091751) (lf 102260621656104) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 7896161328929044070458) (lf 15101272279) (lf 15101272279)) (node (lf 3293467) (lf 1130493677161185312) (lf 3293467) (lf 3293467))) (node (node (lf 12483526811) (lf 112157300195352) (lf 101165405372442) (lf 12483526811)) (node (lf 106115624272048) (lf 864785690750517292) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 8855392030659290234956) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 1130525564072607792) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 774704904928591900) (lf 1071947978161913894) (lf 15235080355)) (node (lf 1663051) (lf 864791188308672564) (lf 1663051) (lf 1663051)) (node (lf 1080994217999302828) (lf 123152416637018) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3506553) (lf 6124985639985762959368) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79790579942186610048679940) (lf 963886874261880843) (lf 7969732107153134878732) (lf 79790579942186610048679940)) (node (lf 1564843) (lf 126454307012636) (lf 1564843) (lf 1564843)) (node (lf 121510599237781) (lf 837769593363054646) (lf 121510599237781) (lf 121510599237781)) (node (lf 137455329968348) (lf 1130534357749841932) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 83417800140907063963435012) (lf 963864884028997656) (lf 81370840432660) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 12885426216) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 12483117114) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 134702523777060) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 1035945568885194776) (lf 8191327234213792120864) (lf 121506572230805)) (node (lf 15235375299) (lf 7084387488397454164012) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 131955086458956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 1130512370872401982) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 1116978477548339228) (lf 972874283515314224) (lf 94569074278532)) (node (lf 44535388921869) (lf 102261695397940) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 9150666047623862812768) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 131948911722503) (lf 6051252706886319079432) (lf 131948911722503) (lf 131948911722503)))) (node (node (node (lf 95118293049477) (lf 15033171979) (lf 6051207677487115059220) (lf 95118293049477)) (node (lf 11216124835161333661712) (lf 1080958476085461032) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311441748119) (lf 7896161326730020814902) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 134700107366420) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 126450682724376) (lf 7969732112650693017622) (lf 84023517546404981246148614)) (node (lf 483373) (lf 14227767336) (lf 483373) (lf 483373)) (node (lf 1835231) (lf 8486466149786613104704) (lf 1835231) (lf 1835231)) (node (lf 3522871) (lf 138001058676774) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 126450951569432) (lf 882806693040783396) (lf 6375596059)) (node (lf 14295867589) (lf 8412580083304722071596) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 9150593983432754987092) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 1130525565549002822) (lf 3424613) (lf 3424613))) (node (node (lf 126456052375714) (lf 8264979100320919928860) (lf 122058139566174) (lf 126456052375714)) (node (lf 1062970472097464460) (lf 1008918473160097844) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056437) (lf 16643981418) (lf 2056437) (lf 2056437)) (node (lf 131948911853575) (lf 747672310303211528) (lf 131948911853575) (lf 131948911853575)))))) (node (node (node (node (node (lf 286725) (lf 918828887084204043) (lf 828755799051681800) (lf 286725)) (node (lf 57727649128487) (lf 9150422815860589019164) (lf 118754235842640) (lf 57727649128487)) (node (lf 6376005711) (lf 963886874261880884) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1130485978969063432) (lf 2023635) (lf 2023635))) (node (node (lf 112161729912964) (lf 126450951569415) (lf 675621314945531924) (lf 112161729912964)) (node (lf 132504104607917) (lf 105557411659816) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 117659958689846) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 1130493676490096662) (lf 3195149) (lf 3195149))) (node (node (lf 14362534034) (lf 864791188308672536) (lf 7969741119849947774998) (lf 14362534034)) (node (lf 434221) (lf 1117010363385823272) (lf 434221) (lf 434221)) (node (lf 53332690018337) (lf 1026926274868363328) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 137999850012710) (lf 3277119) (lf 3277119))) (node (node (lf 53328528793625) (lf 868376) (lf 882795692287361060) (lf 53328528793625)) (node (lf 15369543813) (lf 9150503889449974857772) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720617126) (lf 125358553464916) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408231) (lf 1130522267282505802) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106663500726404) (lf 837769590141796359) (lf 5534689831825006821388) (lf 106663500726404)) (node (lf 1417261) (lf 954848888949997596) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 126450683035700) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986798679) (lf 1130507969201946632) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 954848888546885656) (lf 7969732111551181389844) (lf 5436088337)) (node (lf 3557072917) (lf 100061598367784) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 8412580091001303466042) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 1130496975293464602) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 1026926274868150296) (lf 82470352060438) (lf 10330573015638421438472)) (node (lf 105565935583414) (lf 126450951569448) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181475939) (lf 1035933474525855808) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 134701583761450) (lf 3342663) (lf 3342663))) (node (node (lf 123158188531868) (lf 1116978477548240924) (lf 855785095410728998) (lf 123158188531868)) (node (lf 126458200121538) (lf 9150611975841031946284) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076604459) (lf 123159664394326) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 5460866824533992112136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 1008911876090232843) (lf 8781316788803793485836) (lf 11074117765)) (node (lf 130303739076749) (lf 1008892085552283676) (lf 130303739076749) (lf 130303739076749)) (node (lf 963886882651390098) (lf 15435874356) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136905708437720) (lf 1130493675819008012) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 123151745089560) (lf 792714905257377812) (lf 1220629)) (node (lf 100617327796375) (lf 1116994970222805032) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 117660227125306) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 1130507970812559392) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 116554273030168) (lf 738678306798600224) (lf 18143888236557)) (node (lf 4765294659) (lf 1026915279751774252) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1035940071327088716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 138001461477438) (lf 3424597) (lf 3424597))) (node (node (lf 29139809902627) (lf 837755296490618908) (lf 101166479114282) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 1026920777309929524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666995278) (lf 131948912394330) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3383707) (lf 8191020976244990836744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122436) (lf 14227767307) (lf 792710505600253964) (lf 1122436)) (node (lf 1071961176731369638) (lf 136349911810076) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9002984002601856041108) (lf 8412580088802280210486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 1130493676355878932) (lf 3227907) (lf 3227907))) (node (node (lf 954848892909928580) (lf 1116987273641295896) (lf 1071938082557460500) (lf 954848892909928580)) (node (lf 4228341803) (lf 112157300195368) (lf 4228341803) (lf 4228341803)) (node (lf 1826911) (lf 112163071557696) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1130512369127571492) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 737304) (lf 747687703466000420) (lf 720662262378037388)) (node (lf 55531042021443) (lf 8264979109117012951084) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 8486466160781729382484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 138001460822078) (lf 3277151) (lf 3277151))) (node (node (lf 125355869642884) (lf 7896026204447548293148) (lf 108864000032838) (lf 125355869642884)) (node (lf 1495237412451287052) (lf 954868679756480564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990128) (lf 126459138850916) (lf 132507124990128) (lf 132507124990128)) (node (lf 85769020735495) (lf 720650714149552136) (lf 85769020735495) (lf 85769020735495))))) (node (node (node (node (lf 286731) (lf 11543085063) (lf 7969786148149640167432) (lf 286731)) (node (lf 57727112224777) (lf 864776896402423836) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 1035944469373550644) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1130491476527284232) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 868359) (lf 6051252713483388846100) (lf 647185)) (node (lf 3959857203) (lf 6040223784) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 8855446061760190873654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 134702523662358) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 1008906378532012056) (lf 828759098526138390) (lf 18143619768341)) (node (lf 1564735) (lf 131948912263208) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 12885639232) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 137999850209318) (lf 3547567) (lf 3547567))) (node (node (lf 35736342700049) (lf 774704900767809564) (lf 7969903257133114802212) (lf 35736342700049)) (node (lf 125908377182341) (lf 8412670155297269645356) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498665) (lf 126458065109076) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359083) (lf 1130534361910591562) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 12214255623) (lf 6124985642184786214924) (lf 2483101701)) (node (lf 3020251173) (lf 8855392004271011168284) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 1026943867054456884) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 137997836746760) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1026906483658555416) (lf 828753600833699860) (lf 1812111379)) (node (lf 34638307581975) (lf 100062672109608) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 9150449853951027707962) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 1130512368456482842) (lf 3408153) (lf 3408153))) (node (node (lf 85231410240267290920763402) (lf 1116998268757737496) (lf 6051252716781923729434) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 136347495776296) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913024067) (lf 12885770304) (lf 6913024067) (lf 6913024067)) (node (lf 3375437) (lf 1130507971886301232) (lf 3375437) (lf 3375437))) (node (node (lf 6644080675) (lf 6862963500321660567580) (lf 101166210482214) (lf 6644080675)) (node (lf 14564237449) (lf 1080958476085968940) (lf 14564237449) (lf 14564237449)) (node (lf 1630361895557480490) (lf 9150621006130030886998) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506547) (lf 6272523563778688778248) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221798021) (lf 954875276826345479) (lf 7969669056758351577100) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1026906484061798428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 1117024657037197364) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905573990584) (lf 1130507969470382092) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 46732801122323) (lf 131948911853592) (lf 999900282278887444) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 963875879145439272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 12482986042) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 1130525562998865952) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 116555346771992) (lf 792721500716531744) (lf 18143888187405)) (node (lf 13624713411) (lf 1116987273641361452) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 123158993305676) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359063) (lf 134704671424600) (lf 3359063) (lf 3359063))) (node (node (lf 55528894308389) (lf 963856087936040988) (lf 972878686393663536) (lf 55528894308389)) (node (lf 13691871426) (lf 864793387331960884) (lf 13691871426) (lf 13691871426)) (node (lf 16175194343) (lf 8855464099248444571744) (lf 16175194343) (lf 16175194343)) (node (lf 100059182202891) (lf 6124994647185017716744) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 614411) (lf 125351037190155) (lf 972878683977744396) (lf 614411)) (node (lf 62125695672361) (lf 864785690750451752) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 7822338321638029361206) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 1130500273425743892) (lf 3326211) (lf 3326211))) (node (node (lf 116558702747780) (lf 105557411659800) (lf 720658409120333846) (lf 116558702747780)) (node (lf 1126004372998078634) (lf 116554273030184) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690001951) (lf 8486457142587358347328) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 1103500666968145956) (lf 3375413) (lf 3375413))) (node (node (lf 990879889489035404) (lf 1080987063388209176) (lf 7453250307880231714852) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 8855274919476792344620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798886) (lf 117661971955796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 1130514570298343492) (lf 3375457) (lf 3375457))) (node (node (lf 10847144904496058220550) (lf 8486322014807327686684) (lf 1071967774337515594) (lf 10847144904496058220550)) (node (lf 121509793849485) (lf 1026926274868150324) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 136354743648356) (lf 974931) (lf 974931)) (node (lf 94560953106443) (lf 828752500516749320) (lf 94560953106443) (lf 94560953106443))))) (node (node (node (node (lf 548899) (lf 117653515960331) (lf 972878683709308936) (lf 548899)) (node (lf 10994520700901422022666) (lf 864776897476165660) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750412365) (lf 14227767348) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056518695862450) (lf 1130494775062216712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 16643981323) (lf 7969714097152671875092) (lf 1140957193)) (node (lf 3691405331) (lf 7113965608) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 1035927976967716918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260687) (lf 1130514567211335702) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233367) (lf 954865381221548056) (lf 101165136740374) (lf 48930482233367)) (node (lf 1432179870104240182) (lf 123152416636968) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123709890961569) (lf 8855446067257749012544) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260741) (lf 138001058709546) (lf 3260741) (lf 3260741))) (node (node (lf 87046200935750735069642768) (lf 864776894657396764) (lf 8191327236412815376420) (lf 87046200935750735069642768)) (node (lf 56630687948871) (lf 8265105209906579554348) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 131955623329876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506539) (lf 134706147213392) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 1026922976333217803) (lf 7010429357724455305228) (lf 4630618117)) (node (lf 97318390292621) (lf 8412679153700431380508) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 15033172020) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 137997836943368) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1116978477548142616) (lf 747678908983590932) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 918836583665713192) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 8486421110491804434490) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 1130525562596212762) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 1008918473160097816) (lf 792718202181648410) (lf 102814874558611)) (node (lf 106115691323553) (lf 16643981352) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 8265096220299510841420) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 134701986218032) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 8264916049926136627228) (lf 1071957877524906022) (lf 12013838499)) (node (lf 118760544960648) (lf 131952938975276) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676941) (lf 131955757547606) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 5682263782215928414216) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581639) (lf 112157300195335) (lf 6125039685380314759180) (lf 581639)) (node (lf 1564849) (lf 1035913683316555804) (lf 1564849) (lf 1564849)) (node (lf 119311307530437) (lf 837769592289312822) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 134699570298892) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 837764092583575576) (lf 909808493958610964) (lf 46732801155093)) (node (lf 136902151184567) (lf 105560230330408) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 8855473085556978401338) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 1130494776941264932) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 117653784674328) (lf 101165808025632) (lf 88521223397517)) (node (lf 14161600707) (lf 7822239236948668891180) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 126457528238156) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178841) (lf 16845832296) (lf 3178841) (lf 3178841))) (node (node (lf 88255274378863047984037892) (lf 1035913683047710748) (lf 972874282441506864) (lf 88255274378863047984037892)) (node (lf 1663170) (lf 1008908577555300404) (lf 1663170) (lf 1663170)) (node (lf 62129856913457) (lf 126458870415456) (lf 62129856913457) (lf 62129856913457)) (node (lf 117653515730955) (lf 7969669054559328321544) (lf 117653515730955) (lf 117653515730955)))) (node (node (node (lf 80999653353768227677749252) (lf 1026943867054456843) (lf 972854492306014220) (lf 80999653353768227677749252)) (node (lf 62125695639569) (lf 1008900880973791272) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151174) (lf 8855355989767643299894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 1130514567077117972) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 6040223768) (lf 6493992586751244533782) (lf 47832447000599)) (node (lf 9224227823600260169882) (lf 116555346772008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913148743045081579550) (lf 116561118134336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 1103478676869480486) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1080989262411497496) (lf 7969786163542802956324) (lf 6375612447)) (node (lf 117111747289283) (lf 7896071249239915102252) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 8486511196778003169364) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 1130514570432561222) (lf 3514795) (lf 3514795))) (node (node (lf 12282290339) (lf 7084387479601361141788) (lf 130854232637520) (lf 12282290339)) (node (lf 1062970472097464516) (lf 1116998268757737524) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 679987) (lf 131956831289446) (lf 679987) (lf 679987)) (node (lf 112155286634507) (lf 8781388844198808289288) (lf 112155286634507) (lf 112155286634507))))) (node (node (node (node (lf 1597573) (lf 131948911951879) (lf 8191327221019652587528) (lf 1597573)) (node (lf 12550774955) (lf 7822338307344378200092) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192721) (lf 1035945568885194804) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 1130500272620437512) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 819740897712504856) (lf 6493992585651732906004) (lf 2214731785)) (node (lf 12550824099) (lf 837769590141796392) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 131953610063926) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 1130534358420930582) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 12482723864) (lf 7969849206241004863510) (lf 48929945329673)) (node (lf 106115691405495) (lf 1035953265466703912) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958062240) (lf 1026926275271098432) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211591) (lf 1130514568553513002) (lf 3211591) (lf 3211591))) (node (node (lf 12886220956) (lf 1026906483658653724) (lf 828759099599880230) (lf 12886220956)) (node (lf 98531217821735768159698950) (lf 8412724198492798189612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 8412724221582542372950) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342703) (lf 138003608305758) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 1080966172666970119) (lf 666609716033650700) (lf 10000343173)) (node (lf 130303739125901) (lf 85769021243420) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 15301640244) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161192) (lf 1130485979237498892) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161207443) (lf 105557411561496) (lf 7969759133148945661972) (lf 14161207443)) (node (lf 105015777091735) (lf 1008908577555300392) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 954865382698156090) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 1130494776672829472) (lf 3326235) (lf 3326235))) (node (node (lf 102265051635858) (lf 1080976068271767576) (lf 6125057710773940551712) (lf 102265051635858)) (node (lf 106115624272032) (lf 918828887084269612) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 116561923440716) (lf 15504007331) (lf 15504007331)) (node (lf 3293521) (lf 134701986414640) (lf 3293521) (lf 3293521))) (node (node (lf 12013887651) (lf 8855211860285916020764) (lf 8191327237512327004198) (lf 12013887651)) (node (lf 58829979623499) (lf 918834384642424884) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 15033172058) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 6493920521460625080328) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9739988966106397196292) (lf 116554273030155) (lf 828753600296828940) (lf 9739988966106397196292)) (node (lf 1958059) (lf 1080949679992946716) (lf 1958059) (lf 1958059)) (node (lf 119311307415701) (lf 102266795671606) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 1130485979774369812) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 1008900880973791256) (lf 1071938082557263892) (lf 83418980732527781374738436)) (node (lf 16644513974) (lf 954875276826345512) (lf 16644513974) (lf 16644513974)) (node (lf 14832804045) (lf 9150666026733141884986) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 138001058660388) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 117654858416152) (lf 972865487422292000) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 7527109346167288709164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820014244) (lf 136353133035596) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 1130514569895690302) (lf 3391835) (lf 3391835))) (node (node (lf 125355869642914) (lf 10469408796) (lf 1071953475720249392) (lf 125355869642914)) (node (lf 42336231399437) (lf 1080966172666970164) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138928) (lf 131956428636256) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 131948911722507) (lf 6125039683181291503624) (lf 131948911722507) (lf 131948911722507)))) (node (node (node (lf 112711552835717) (lf 125351439925259) (lf 6124994653782087483412) (lf 112711552835717)) (node (lf 11216124835161333628944) (lf 1116987273641295912) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 122610110881991) (lf 954863183674900534) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 137998642249748) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 7113965592) (lf 8191093041535610290198) (lf 84023517546408279848181766)) (node (lf 483357) (lf 117653784674344) (lf 483357) (lf 483357)) (node (lf 15034212566) (lf 963875880487796800) (lf 15034212566) (lf 15034212566)) (node (lf 3309885) (lf 1130507971215212582) (lf 3309885) (lf 3309885))) (node (node (lf 4228112407) (lf 1080990361923141656) (lf 972878685588357156) (lf 4228112407)) (node (lf 15369609413) (lf 8855301941074556616748) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846534) (lf 123159530176596) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457381) (lf 134703462809670) (lf 3457381) (lf 3457381))) (node (node (lf 26940786663461) (lf 8412553052910864777244) (lf 130854232637544) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 1035940071326974004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 136355548954736) (lf 2007267) (lf 2007267)) (node (lf 131948911853579) (lf 7969741112153366380552) (lf 131948911853579) (lf 131948911853579)))))))
set_option maxRecDepth 524288 in
private def p37423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1729a2cf030ad63dda9a1c7c30d0d4d06951827aa67f3a94758856b249a3aba99ec4830a314cee0548f06a6733dec9878f929ca339449878e5aa66f152c95ac5f9256a1de299ac04701054cce036805503624c5c10c86d126631f0c36e52f5a5ea1b4a997c19d06854cb602a9316a48f3c0c71593170142491a995c6910f821a12994c03d01054c9e3288cd8a64b195401e803f02d94c8e20784131eed19c639380950ce21a6a977c6cf0dae198433686790e4a4bba990c669263f1a5404a531d812a1a4434a86610cd219e439092efa5de018298dc7b10e414c6602a80571e013d4e76792ad1ea54c5e0d881eea62b3ccc2b5834b073d4c4e2b5839a9e5b19441558f2d064d4c469638ec2a61f12342804f2d866a3cb2986c40f08264c2e79a924d1e654c269268f7ca60f02ac05892931d4d4c16757924d1d614c0e02e800501f109f6054840904f94bce9799301881238ba97fc07704f21a1c97ec7c30dd14bee01f8066a5f31ec435352f78d4e4bd63d88694a5e74ba4717827d812a176434c827d0ddb19b437652f182f205f474e52ef80120e6a976c5a71d2d4bae035806d1d4d4ba605480a11c5d4b9e75481791d194b9675381791d154b8e0af929ca5bf1f0435152c5812a4a8695086788d771e6c35d52c38ca208545644d9f839e367a948c65106660af419347a58f4a095c7a247a5a5221e9432992b784d2097412552ab80aa194404a92a50d2a0ca433483270da60aac0f6529184c24adc0a18f5925223b4c94fc335033d4a4696f87a504823d149718e3904763ca47888055258601b4113865125564a441938329253d4aee95d86cea5874b7c3d282411e8a011c1308f11040a4b1295cc26105a14ade95b82ab25be1e941208f4525c638e4050805125863b4c11d8f292572067c130815f1e223a0410292a9005a1b3c330867900ba3d6408882bf1d3d4ae696192b8a58f055c96552b7a5863b4c32892b7064d4b0e96192e31c714b0e96f87a504c23c441208f450ca24a441938329258d4a4696f87a504823d14102823b1e5206c415592c325214b8e96f804700cd4b863e086cea5bf1e9412b92daa5bb1f0c35b52db8ca6097412652d98f821c7296bc40500ae05f404a86910d2a198433487390e4210842748398a5ab0254969c6b725a31f0c34947a58f4a3d62967c6c1032d4b360528195012a4a8436052cb8ca204f295fc6610cf201723d2c7a504ba3ca4328826104ae3c447a28229045a3bcc72e80470106050c95f832706520cd476992c5258f4b1c08d81151d023a7c964c0b302094b1e10280a5255601540ca86c50cd219f403252bf84ba3ca43d282571e8a08a4779822d1cba011c04182611e2206c415582bf257e3a7a961c05503da1b3c330867901424aac9618115000a017295fc04703ba00849498ebb02f202c495f815f1da64b0c962c0671c714b0e02a8115040a03e40f692c18d521e6c36a52bf9d7602c40bc80551d02019c71c8111005a081405092bd81f2017435192bb8f8219e234ec7c30d391e9654087a504c2095c7888f4503fe077c77952b99da64ade19a8f58a56b1f1c3d452b38cda1b5a958c03d00cd1e463e28790a53f4a7c7cc52af857e0412953c6d7012a19b434c41e78ca24a9a0efc1df003a079a956c651057e0cd419352ab8ca205c40b98ebb254e3a7a954c1b103d94a469488e9ea54f02ec0a052a584f24a8e04a86e725431f04348529f815209e437386610d220254201840525314a760228082a537104420692999f0249347c747a584c2095c7888f451502081471c929900cd19ce33987a4a533194c30585fd0082010c2ae5297803e00940ee52958caa18342fe838308c54a4e3288140a5230afc7ac46fd8c3a0df426f84628cef19dc37e528f837606f430b528d8c32131c323528b88a24a263a586410ceb19d43de52878f6a1bc63e286f0a50b18c430c82d70c954a0e91e80268ee7143c216877325031d1c22841e1836a011c0f046f98f8e1be293fc7450f8a1dc293ec301168d49ee2178450a4f303dc15a52778c5e18642608646a4eb0a340f582b28f5b1eb42fc47478f721d1a358c6750d6149ce3a1875d8f8e1d72938c6190c8d49be0ce8520a4db17e43b087b90f5949ae3a1874f8f8e1d3a934c61724cf00840118540a4cb18ac25280f708f1498e30585ff244949861b680190e221f0432f525f8c7a4976286925b8f6e1ee43b952598c36155c32d8462a4af10b42275255836e06d417a525385e2097417a5251816e03921e7c355079d493e23f84f8a49b0d541eb524b81660392924c0e50042078a923c27b248b1b3c3e086e685eb194417a5243891a13e2380c7c10e010006004800500021014239839901f64906391923f8f361aa291ec1b70372185a2f1c5e304b217aa91dc0b9088d1936316864c884b100c21252398166039a91bc4db0801193e264864ea46b16ec32e52338c32193a918c65119b948be210871d092f1f0439c4491892e181c248522d8caa1482915ce2b099a38ca914c1a10a261972913c625095e1902912c4e30cb916b61df85aca44718fc2a592218f6a1dee3e2877aa43f136c32e521d877e135a90dc623094e190290cc0c30275485e131857ea42b48546bd849f1b45485625184a91ad5484e182830b16fd484650c8303137d483e21f8441004d4836274843509a1) (ReplayFast.packedGroup 6 0x3cbc1578e8ca5a3006404a92d10cc54f5e34c82170dc71dac37153d3a7a63aea9ddc1b527754f562408106a7a70bb479453cf82f601ac9e747158f621c52393c70b0e4d4f460af924aa79f0c5409787090ed61af2995d32b01294f36023823b279706d40ee53c98f864f1e3498094a78b0bb4969c09525a604ba9dfc095277e10829e1c33905c54f0604a8427277f125c34853bd9e2a0bb479753bb8ca208d41124e438096390a9dbc051012e4eda9dcc63b05c54ede03b805f276b19f434453b385da085a9d8c43509d2134a9d7c4e91ba14eb612a82d4a75710bc2274cdb80da085a624cc4905f6336a9d4d293016a05ba9d3c11f0232397a9d2c2fb19b94e8e17d8b6ca743194c9cfc25104a6093a9cec2fb060232aa731c651027a195494980b502de01c40f38e631cbe046c742539b8e420e6a9ccc7410e161a3a346c6e30ed61a329cbc2fb14054e561209334a727095c7545391a64a019a47fd38f11fe304406989d8a71f4e3c06880d714594e3e4a780d911654e3604a92a1a542017a09fc16f027d4e2e3cd8696a7131c849c3c34b07314a2e21784ad251519d633a874aa70b496c2875383a6fe48c29c0c65106660c9a336c66d1df11d7e3e2875ea6ff0bec626537da5f21b7a3dbc7b90f6d4dee34c8094a6f33aac0f38e928e8b1f143a24a9795860bec54b537586524dd491853778bb2336a9bacc9d062234ba9b9c19d06814dc67af840f1ed54dbe328822526db0084949536b806201829b4c58d24454d6e328935aa6bf1944015802d1c9e39cc9adc0b502b604fa731c1150222398c9638e3ca6ab3a9c2d38eb0a45748ac7055349882210349ad4ea184163b5a730c0b52525390e0d981dc9c83390c7308e3d028a3902730c14f028e3982721ce631d420524721530785fe2dc2980cecb02e63a5a916cec102e205cc75381e71d1519861348660919b1f0436d47cb8ca22dcc332c2fb16a119863d2866d00aa199405287cb260e233403780950d221984342922d005200f4020804325b609749558a8103fe391c77283df00f54aae9af93491c9548b603387ca919b1f2c33287a50cda098495588cd249a06143058603075a16047c6922d1f0e081c2b2850b16294aae33682610f4a194c30586030b12179c95583d7255b007c03352ab9f0a4d142ec8b29040e3e32466d24d1f091f2e33287a50cda23343e593010f4a19b446686650f96029412e8e1b00da3b241038e368f97097410287cb255a10242078413269a4aac74b52c39e3e493478e47cb80da1f2c08a8e8aa55b08140528ec91d164aae08a88d29d9306c495592c31661199633687a504c2182c30192ad0cca383c10293551d9649342c48ec90ad62cb29aad35504ba3b02332d2ad066a067c3329307881219a62078413269a3e12332c651066a0c9c155825d00aa19941de924d07ae4ba4011929325d6025434a86690da64c1c1028e1b175e4d8e0d8856b03e94c1e02a92a903e615ac78e46658ca20cd419382ab04ba01543328e2b1e3e0284102806d012a4bd495452e58f621b4a332c1430ca20cd419382ab04ba233403792e5258e4ba49b182051c0e382c0588055012a4d8c9ab8693040a11b43328e0b0a021adc9158130a5cb01bc0a1805526ca025434986950cca19a436e86a70da64dac745930725ca05549b4536b80de01540d892a90b4e081410c822d1c054da67458e6b1c364d9e08880f8a6cb028404d8e02a6c74bac02a80950d2a19a436992a91d164c1c9728f1ea6c307fc1028e12a6bf08cc1168ed8a55b4ab419a819f26bb019c9a7d32500364a4a956c0670caa006c01e8041007e4a4c96d8e4302d63af47318ea1029208cc0ff898e919b194415f92ad064e0ca412e88cd014a026c9a592b11c8523360f392eb0caa23347538ec1020a006c05980671cd605a470d8145040a046c44c53478d8a19f63d8867c919b079c9a38ea103ce041400d80230166019c1eb8e611c163ac4102811b0b4e23329a3c1e70caa1944082810b0036008c059806707ae05a49a386610cf21b049b0934f1c0a4d7c73b534fa6ba4d3a9b0c6511c1e3b2c9afc2050b4e2b0c586812b13454d760a2811b023a38ac71885a7090248ac51f534f8fce383c0a28194a68f015434886cf012a103c2098baf040a4c5c2e28b30975f38ac9268e288fcf015410293468cdb1e94130865126764d3c33682bf255a0c9c194825d1dea04140f38ea51d7e05c49ac8655004602cc1eb8e6902d23c0c0a285a70fce28fc04a84cd0d223c2c33084fd0d82140c0cc466d84c24d3c99d87a50ca63a24336817302f23afc7529293258e097401192db1c92179c7838ef507ae08b42ec8f030b4e2eba9a7c06d26bd19b61308e89269e014c3d293590ca2025434886950d321984334866d0d821a9c3ce825d1dea4d7475f8335064e0aac9ab93531e02493478185a71e0e17642e4535da6ba4d3c029865101f203ec155846d064e0ca40cd850309f63c2c23a84e91e02372492685a71e054d7e12e8ef4a6bb04540878e1725f639a29adcf03249a3c029acc4091e0d4d5e029809525ee04029aac5a716614d3e05580b1269d4d4e23684750a023c2a9a8c0a901294d3e9498ea4a69b49347bd534b814a028470752e580de4b9475380950d261a5433286690d6e1a9c0988101099a11b42808f24a69308a47235347805a)) (q (ReplayFast.packedGroup 6 0x3c2a18cc2eb04ae3cf41028b3084373dcc1758fa1081e01ac028817b012a1a4c3e186b70dba0c6412d8f250b4e0bb410d821d002604ba18ccf7305d63e84207806b02f6014404a86930f861b7478583191e4a169c17681b104390c661758f0b1ee63e84207806b02f601441298f3d040a0c642eb8f9e8633025434887c10dce0cac13f42eb9ee60cb496b932106320bac05185c984c23d82175d2d71ee60cb499083191ed64a6c0be806b00a2025434886950d321f043d8876b0e721c843ce82eb04c23cbca178f610bb24a442e442eb9ee64a6c035817d25ae0cb499083191ed6014404a86950f621c8434887c10e720bac7a6924d0ca23374a2e929180a24a442e0936aa5230144a124f4d9ec24a447a6536b884e108c27483d907320d141ea431982fa01ac176825528c6095494d8051012a4ff434886950d2e1f043d8879b0e721c84383831928ce194c32885e726d63ce2a33c65119ba493494d80510ca6179c67085c10bb23ccca12d39b073a0d14274942507a94ff694d8051012a1a5c3cd87070ca619447a285e706324dae670827515914c8696b832d1ee64daca348f73065a4b5c9b58f6b07ae0d14926929b02fa01ac02880950d2a1ec439093fd04ae519c990856b0cd94ff67b98f6b00a250bc9898efea6d7180c926860b0b124a6c0be806b00a21944176936b012a028c9a68f9927fa33629b5c6030c1616240be86510d2e1e6c383936b063a336456481eb1e02158c787536b8d2e1e6c38386030c1616249b58f10a8d302840518f6104ae3ce2336c66d1df9519e7ae8f0128963ccaa2ec2571eb94dae3288cd9063a07ac56452d7a6d64b5c12d82611e314b5e7b9936b1ed64a6c0be806b25ae0974129942f1dfe3cbc2b580a1040a4c727b5c7a51ed54b5ea16832d07a60f5c1ec834525ad4dae19683d307ae0f641a2936b04b650b496bd2d71e414dae19683d7004a1944a2e8253044a4daca31c0a101463ce29b5cf730c060cb4926860b0b120f5c1a783d3253605f40358051012a1a443e086791eea195432986510802179c04094630256337466c85c119c13dd60288f111e8a3dd4102936aa8bb3dcca2e8f28a8cb00ac03d546394ca2984a30c5c114b9517e100931ca8bb3dcc301832d249a182c2c48651285a3bd42b582e919b1516e236810aa8a33e3c30586030ca2516a196cf73099a4a6c0be806b00a23e1405180950d2e1e6c38394511e3e0cb47af826104ae3c0c79a944b840a3b22196c4cd1f0a3e3c329865105da0cb412a944a865b13347c782ed0c16180c328832d28b716249a28cd8a8a33e147c786530ca209741298f5f0bce3cd42ec82e919c1512e2f38f350bb23382a0fcf850caa194428e941f1d950cb6176817d063a0aac18c8329099a1954781832d055e3b2ca1b810b267b4cf40d24f73a896514492683d71efa0d3c7b980311f2601ac02880a3080a096413182651e7a3c2c7b2820502f65002a28d44b1f1201ac0288f930146100c12c826304ca097c79e8f0b1eca3c9410281b102f65142115c5d10ba608ac9a05459840a09fc92292a8a8af100c028834b07354e6e028839aa643014420893212735514e05080971c994e6e028939a8db7018433c87c10db608ac10b5411814210442b39410a897098c12c84cd02fa01ac028944b28a649341e983d707b20d141a794570ac217442e994591e0e3ce47bd8f71040a02842088031280151660be806b00a2028c20380950d221f0439c8422a8af05f403594571e0e3ce47bd82050142104498e545782fa01ac02880a3080e4b5c7808f330362515610292a6a8a701447c28f351e06028c20381b1040a514604a92a70d2215843e085d10dce174c115827aa89f0e64a26c46d020d512e266825f28964b0a995d32b00ed512e266944707a60f5c1ec834525ae512612f8f20a5af01ac05192d6a88f097c78f54459f4211d474f544388124d32a20ce931d2e504c1e5543f80a2002402f543d8ca250ee1768ccea8731a6c04a421b85da169c185821aa86f3a742668e96a86b3e842669298a867100c7cc54318f62199aa17cf5d1eca49342668f5ea85b4b0c2668f24a857194466782ed1d163c9423a84f6a8530f641e954278222017aa12c3d90841508e08880faa843014408a80faa83f14246685355a7064d5475d43cb8b4e0f2aa0ec4cd1485506e20984051f3150662668ccea82f19f439e54158b4e087410d8013061604baa09c2ed002a005c09a83c304395046108931d80a24c72a07c2ed196150361148b72a6474c8c7c0840b1f1d502e1148f18a8131a4404a5407800e0182a02c6530bd5500e9758ea703624a9a982c40d08224c12984d3091f11500604a86910f8219e403053ff9e3e13346e253fd8ad63c1a196c2ed065a0c62953d2a703dd4fee74f860b0c06194410e8cd50dba16243e1924d0d263a5c2078094a7f300bc03053dda7ba025276fcf1727763b7a3d5c7c50f5617e29fbc65119120c4466753f580a201929f9c20527e308247a053ef80a20804017805ca7db0bb418a53eb8cfa1baa9f4d2c500c94f9e028805ea7cb00ac0168e4926b639a29f1c0510062017a9f0c32f04fd4f7e2848426a57b0144981876b0dae07b4009800725794c0e02886810d564c0a94dc41525354bd697a81f2a7bb1a5c9edc79b0e0d3af676093bb1d793d9e1048f66a7b3) (q (ReplayFast.packedGroup 6 0x4649f443cd86560f342e483cd0656086c0358051084a3dac20992d70e421ec434a8095025a180c1c9860b0b123c1c2b59326884b0f3419582651ec10f36918821b09fa140c195806b00a210141e682631ed6098479785d9084e1d04385869b012a04b49b543cd880a48c410d84fd0a061404236832b00d60144a0d8f6b084a04b404a8f710799109630183930c161624212541b880a0144132825f1e323bfc79781b1040a4d341cc8345069650561eb8f5ea69b1c7439287c10ed61ce436b842703de174c2b085d0a4630954195923104ae3d8296bc41307261404236805125ae0d141a583d7268a0e7296bc41325ad48c619582591ed648c42b582571dfd48c6028821b0a0211b427e850306560e4c12c8f6b24620f3420986030c161624035934d264d4ff61298ef4879b104c1c986910d2a1f043d887390e4210841cc839d07b20d141e69344a4630cac12c8f6b0826086c27e85030a0211b4035805106960e6438e87210f821ec439c869508420efc918934d825a0252978c20516593dc634a87b10e421a443e0873900a20d2ca2b83990ad611b477c84fb0bb23dd2212d3270ad64dac77c432b84360cac05080a31e723d34176842504aa4d3418784e70c1e180c3288f852672510c78382d5055e096462e85a71f31109610d832b013e025c0518e5901423ce47a682ed00b20e4c27e8255084a0f4c76683ed0a2a0eca212c2591f0a3e642d384249e9b094c790491d8b4e337236dc6b70dba5052212c3930c16180c3288f4d1e0d0cae19582ed084a0ef448e8f710db64d347b6c40904c64a6236dc3d7069e49347b6806b1e024bc412c8f33040a06c401880510db54bc61de93fc9ee32474212832b082610147cc82631ea70f5c1a783450046096403580511e0e3ce47b881b1040a00c403086790f82197c3678019255202c415581051d312476212821b07ae13f41e983d9068a1404236806b02f6014404a86910f821ce434a87b10e424bc428184212699109619582ed043610947a9891d1eee4c3ca0d82631f1e10247c2541b9d2e0c3c30786030ca23c0c16a8f91855e317a48ec21b065610947a982ed08060f0428084e70ca23dec23f891d288604647c84f87865e32aa212c32b02f6086c0358051012a1a4c34a87c30f621adc36e86a728361094a0a8f77261e3a5c28080b108da11fc07d81191f0d1096a0d806b02f6014404a86950f621a9c10d850108da3e7413193f9084a0bac7bb930f1d2d3e76280846d00a23e04a12847f016203ec08c8f9c884b086c27e85030a0211b4195806b02f6014404a86950f621a9c34987c30dba1a443e0873905da139c9fc81b1043a0efc175942504b24fcc2e885d3084a510e99c8e98a7e701442b093f3254d50967c0930f1d3d0bae0bd806b05d5506e195806b02f6014404a86950f621c8434987c305da086c280846d07321b7435b806b002a005c097830b042d5056176817b00d650527bac503084d0cae0bd821b00d60cac1de8f75270e097ca0d93fda8864a629c3c3bd25864a462028f209eeb140423683d7069e0d1492680512522096c12f8253012a1a4434a87c10f6219e43908f7525e24ff478052f180a20e62948c4fd0a060f5c1a283d307b20ef496192d70e3a1f0439c84211e410cae9c3832b0812103c7c2432b82f6086c0358051012a1a543d887210d4e0cac12d8f1f25e23c749878e8b0a0202c4236847f01f60464791432ba70e086c99082532522086c0bd806b00a2025434a87b10d4e0cac9fcc0511e024c3c7448501016211b423f80fb02323c22195c051012a1a543d886a70d221f04373830f0ca2140423693fd261e11fc79d820527f20894113832b04f14fe634a87b10da61a443e0867900a206a40da81ed055e4fe47434f3b80a24f6479d8e8d023203fa9fec6950f621b4c34887c10dce01443288f33040a4ff41138225004206a40f682ab055e041474a53fd84f617647bd529180d605ec02880950d2a1ec4369872107264a4478193451e6a08140f781f3002e0aac157839f28b63a5a948c06b00a2025434a87b10e420d2c948532180d605ec02880950d2a1ec43908f1f1dea4ff478e930f26423a2a9fec56b28ae3c829c3c21b065a3e3ca198f2904b63c440bd806b00a2025434a87b10e424bc47c0930f1d3e4c8628080b1055e11b49ab52f186964b5e028929187323df62368500865b098c280817b04b20cb47be930f08fe097c77a8f231e2a3a2c08c82051f3f0abc95e4f7d9ea63ddc2018f7a9ea7102c2028f84865b05ec0358051012a1a543d88721065a3d4c7b9c50108da05ec035930f04be3bd41758e8a9ea7097c78e432d8a0211b40289387288d0bae05882af26ad086e7b982eb043649347be92d71f3e4c847b2832d25e205c47a9432d9f420cb4209806b00a206c412b856b25224a9a990cf9f00d605ec1768fa126423cf47c9936b8ca619442ec85e719c14c869268fa11efa104c02880950d2a1ec439086d304aa3e847be841300a23c2c0d8856b03ea0e7415582af08da042c74e52d79ee60bac7d0821b249a3df4209806b1e4a096c785856b264209747b2817b25ad4c861758f250142094c79e52d784b63c2c9268f7d04a64c74948c2051e79086e175821b1f3f028c7c94f4d8b120c662b58cd484373dcc1758fa11f12086c7b2825d1e4a169c18c832d84c2) (ReplayFast.packedGroup 6 0x1a4c3e186dd0d6e1a443e08679025233321e4c42500be194c09985e700ca086c34c872b02f605e41e48f9c8e5704cc212805f0ca6179c10d93c10266109402f86530bce086c9cd813300d6014404a86910f8219e4032842525323c44102806100d6014404a86930f861cac35b821b00520024002800700560f140988f3b1cba0f640a182270115371e7b58f5d1e3217649268dc6999b3ca49e98ccc9e7701ac02880950d2a1ec4369821b040a4a940f682ab27ed1a669cd8f80884b017c32981330bce019410d806b00a23cbc7998f4527d205ec926825b1e6a025477c86950f621a9c34c8f3d0796109234cc501091a11b423f8f3a884b05ec0358051012a1a643b5879d0d2e1e6c3b386930f861cac099821b09ee11b427a85cb083610941e243cb9b9217046e5413384ca098c032813302f605e47ce8f5d07934c3c749413380ca0f2c02f821b00d601449fc8f5d1dfe493412f82051ebe3c6404a81b10d264fcc3e185d10d6e1cac2e99341044e08b41148e4f1dc2011c043808307b2050c1e4821502654fe602f86530bd64fe29fec7ab0f0d4fe603580510796025434987c30dba1adc34887c10cf2504c9fc43cb80be01ac3298f2f02f6097c1318f151df206c49f9832b8bd61742032c05f0436182c3018653072601942f383cb04c21e942c4939b06563be21e5c05f0ca601942f3821b27fa096c9f483cb02f64f069cd8f6a879701949fe825b0436017c9f4806b00a2025434886930f821f0c39c872b27823dac78c85d90796108ca148f5ea78301949fe825b00d6014404a86930f861b7435b86910f8219e410d805f0ca6179c9f493c128270bb466653fd80be194c03285e7043601ac02893fd012a05ec7b5939b1e5d4ff632985e70d221a543e087b10cf21c84369839508da14049fe939b08da01447889445040a018400381ed0556042a9fec3930c06182c2c48ef906563d12032c26500be098c032817b1f3a140427e846d0a06506a032c06b00a24fe404a86910d261a543e087c30f6219e435b86dd0e421b4c9fe941305da3bfc10292a900c201941558009073211b407b810b1d25504e02f86530bd633329fec06b00a2017c04a86950f621c8434987c30d6e084c10d93bd026a02ac00a80b10732513474653f9a7f2097c0358051012a1a543d886d30d261f0c35b86910f821b9c33c821b1dea3c64102936b00c2158400280070ba204d40f685d3062209fa9fcc05f04be3c526e3cf5f0b4e371a666c21b00d601443288135199a0014009806104de085a9f4c651277a333a9e0cf29273717646e553219e7a11d474652f785da2af202fc25500bd4bd628084fd25af12f424a43cb86960f2a7cec17b02fa3d927b8c21b2879017e12b805e9ec74bd404a405f80be3d8c7b043cd9ed60f3477f4f67855e32227b1c05f04361944a1d8f4c9dbf051ca0e44258c16180c1a28581074d017e76f84251dfe017c10d806b00a2140412c846d1ed63d8c1e6c60b0c060e4c1e64ee78f861caa212c4251dbf1014204840304b24a62212c17b00be086c03580510a0211b412c80950d261a543e187b10d6e1b7439587210d4e0e542128f9d27f2493498782eb2882094c99044258a0211b412c806b02f6014404a86950f621c841ca86930f861cac36e86b70d221f0439c867909fa140c7808f8108420f6421283d31eed109610d806b1dce0f2c9cd439580a2109202fc21b00d601441ca8ebd00be3d9477f8f5d02fa49347af82591ed6025434886930f821f0c33c872b1ece4bda75ec40708064c2202fc395043619449e0805f199e0bb49fe405f80d605ec02880950436194402f943b0d2e1e6c3b386930f861cac0bd821b00d64b5c27a850504a64b0c79183c507520f6c78d405f8d261f0c35b86910f8219e40bd821b00d60144004801500be018409a813104020bb40a18edf1ee23af29e0c651199e0bb49cdc2531e394dae02880950d221f0433c8061000e4a9a97bc3cb25cf094c78c4f6780a200247b38060a5af094c7924f718672067a75ec6550a3a3af40c58dbe9dcf05ec03580510012504c0308f1d04024eec77343958436182c301839304b216241ca8eff06563daa1cac259080a086c035805102f6025434a86970f621e6c3908767084a11b41ca83d70046094c083942a872b1a543d887210d261f0c39586030726182c2c48405043601ac1ca939b1ee24d142b583cb27f93dc634a87b10e42101410d86030726182c2c4839527363c44764c5671f490e561ca8dc4884b0e4c1cc839d068a0d2c1eb93451f1d0f362c4832b8ad6371210dc32b28d2086c1308f70843710941e6821b09ce4b5c7b892e700d63c1c79c8f7b2886081492681791f0a103c764825d1e414b9e12b8f70a5af0cac7b582651ee30cac2128f609e5b11fc2904425865610941318f6b081209847b84425879a086c27e85030a0211b419586550ca619442128f6b08123dc412b85e724624c3c23f85211e5a176496b8179025a3a241028ac4a5af1764204806b00a24f02796c06b02524b9c74680b11e5a4d5a918c6530bce3c0479982050bb22cd27b8c3cd04361404236832b00d601447b1cf5d261e11fc7498f63016205e408c85c9812a4bdc07d4425865609641e682651eba109492684031ebd10961e6821b0a020cac03580511dfe3d747978205261e11fc7498f6302f2)))) (q (q (ReplayFast.packedGroup 6 0xabc0804e9d80be100c7c64e7b80be4f647468e6f1e82044410492bc8267017c75c822b03ce4b5c3288141016a097c02881331df23bd49f28e891cd23c2c036811126920254787869104224afa099c05f1d7208ac0f392d70ca2050405a825f0156008c0998205260a3a7473d8e9725da39da74ed4050ba139d674a92ed1ce939ee0d8806d00a215849f99317081a1b5c74e8e7b0ed60abc08893028267017c79a8f3327b23a34099806f26ae3ad423683a6a60b39ac9768e8a9d6b3c5409981b127e508ae02d8ea91d623abc75280a1040a08ac280848d08fe3a0c75a817f055e046495e422b80b6097c75381b100de3aa410280a100a20f2475b930527e608aa75cc26307263ae40f392e700be4b5c3288141016a097c9488f3525ef3c0c74b8e77040a4bb6157811125794b9e02d86030c1a05fc0ba83c91d0a140427e851509294b5e04f80a12622514a948c34b081601bc3288141016a02ac0f38051012a1a4434986950f821f0c3d886790cc61a9c3698f7125224a667448e6926a6508a948c651028202d405581e700a206c400c802d1cde397c10282af25513dc63288141016a079c78a8e6b1d163dc477a4eb980b63ac4131834b0816017c02d8ea901423a94102825f1d4e06c475c84fd0a061404236805b00a20e649a68eb29d73016c752806f07923adca088eb89f4b00b4a134f8d8d323c1c74c8e791e723dc608887e6855b0ca40d2405f80b64e0c328825900be3aac7b5814100460ab42d39414855b4b9c02fc25500b6194402f82ad249a371e1eb8eaf00460502156c05f04b24e0c028860f0c06194415681e702820b5405580b504a6371c280846d1ea63dc42d38f031d2e39dc0d882af022203f4354879b0daa07d42b28f8c9ee3079c78f8e8b02fe0e527a9c0511d3e3ca4788817f055e3d34354879b0daa4aa41048fa49b8f094c3288141016a02ac0f3805b270601441e482b1072a4b0c7818e971cee06c4157811118be03e410a86a916b61e6c14186d5193e17040fa43958ca2050405a80ab03ce4e0c028806f081e169c77a8e6b1d16044415780f90d521e6c34b8095013e025c76092c71c950ac602d83c90ca2050405a80ab03ce01447948fa11e9a01b494d86a90f361a5c1ca8094855b094c918405f84b2016c028805f0a0211b46e383bd07a60f5c1ec8023068a0d3c9498ead1d763a9499f803108260e7c38e871f0e4a1f043e1876b0e22198c36b836f06da094c02d93830a4e01449758ea703624c5c9b180190412080415882ad08664cda6e3c05f0a0211b427e839304b2180c3068dc703ce4b5a6e3c3932646016c0288ebb1d4a3ac4918856b06964eec1cf8ea30e4a06ac100876b0dae07ba02fc60304b2182c1c9858900b601441e4805f077a0f5c011834525263aec99f84130736222c39087b10d2a1a6404a405f8c06096430583930b124e0c307860d2646017c7b881e705aa12641298ccd00da2c3c2d393451f123d4c74b4b0f8ca2050405581e700b60f2474f94451e220abc9ab8395813e025c6e3405f84b20e4c991805b07924e0c028860f0c061944051805f03ce050416a80ab016a094c6668b0f00da025434a87b10e421a9c1ca8f4d08ea4bb202fc0a307264c8c02d8ebb1d4a3ac42b5805ea463016c9aa4f7b80da4d5a7b8c05b1d653d4e23a8db0999b180c30583930b12370c6664f4d80a23a7c7408ebd1e213cee74b8e7700da00b4088938c9da705fc74f8e971d9b169c7454ebd855e4d9a6e3ced3258e3972587c3930c06182c2c48fa11e163a742b58b0e9b873ca42b58ef4999b3bd47458b0f855e326a586c4752845246e2b38eb88d33016c04f809701463b3472c92c71d6519c61cc866da5b219e21e4c17f03063a740f38eb680bf0144037867128ad016e02f80a101463ce412b805a84373bfc7b5860b0c0616247ae856b1b85016e02f80a30142086c3288f391ec23d341768abd00be086c328805b1235017e02f83c88cd30144a2c41339e6a103479e405f84ca017c1e44065845a2d9202fc13300be019410d860f0c0619447b0826305da3c1c3348f7b249a3e14206944326720abc16a8c568cd3017c131806508163d4c7c24425a7ee343a099c13307910f2e1978d0e8793017c03286691f310cb69868f448267017c12f8f1925224b0c1de840d065a3c9202fc05f043619b409983c904c2109458843c984ca04ce0328f611ee204cc12d80651e4104ce03281331ee23d82099c0651ec204cc02f821b0ca60f2c1e48f108797019434c806b00a204cc336805f043608143298f210bce3e641e580950d221f0437386511ec64a9c15581a927ee089411382788e57089411393408d3305ec7b041338d3219b4032821b0ca23c1c0998f608d330194a24466d80ca017c79c43c98bca372430586031b9617042c08dc480cb017c10d860f0c06194403284050812100c75e92991eda0994985866d249a4c3c7af8f0307920cb2336c409080a100c94c821b0ca23c047ae8f77040a097c97b938687930b5474b82ed055e315a099c20525ed019602f821b0ca604cc2f383c904c21e9403285d9161e1096102866c80cb019402f8133079209843d292311df2109412e8f14884b493479a821b0b4e4fc458643c980be194c09985e7043610949cd81330792096c03580510436019402f86530bce10946e3817b012a) (ReplayFast.packedGroup 6 0x1944a0c405fa5d6016c70d8f1f1dea015412c8f29081e017c78f8f29081e3bd402a86950d2e1ec43cd87210ece04cc0488f248267016c70d8f1f1e52103c75384cd026613d427b8967094a0eb4791405f812a017c79041338c16180c78e85891b864ffa048d30f0a023c74236834b1b860e7a02fc09d2562392a02dc05f04c2194415886cf00be016c048825d1d4d0246048805b1d523a9410282b1249a3abc1de81330126023402f8051092e1e9499f92ef262d0ac602f825d0ca20ac40a0801b0042079c048805f2706125c3d2822b07924b1c96d87cb03ba4aaa338c79b0d410f260999383245a169c980413380be1a6413083c90ca21b3c1e48091249a017c02d80511d4a3abc754820502661e94209856b04ba500a1e4c05f04c2017c1e4867104ae4b5a338c0a100be016c9c943c980be09741e4809100be4e0c02880590ca2125c3d2822b0826103c9ac85c50b864b0c1028ac9042a491a24bc26500bd0f2602f825d079201b40378f1e87934e0c048805f05620974132822b0f4a014404a86910f8219e47b885a728963c0a158c05f04ba0994918409184ae017e02d865101223aac0a08023282a02449c1805f1dfe096c78c85a704c63daa02fc06f00b602449bc8eab0ca2050405a8e7302224b2c0a1805f25ae4d7c79787e70cf61f0c34382b102e63b1c7b092c71c9e0f7403c42b180be0244797805b26f23aac3288141016a39cc08892d70fce19e43e086a30d2201bc0558051012a03ec206846d0a023d92048c05f00b60144048924d0562096c1318671011a024c1e4850107ae0f4c973846d068a0f640f38ea91d5e3aec1cc8eb30e3a125c48d4671a49a016c3288dc70ca219c4367872a92371764211472b80b601447548e8325d63aec0508413012a1a543d8872107ae0d141cc846d08ea140475b467180b601440f38ea925d63aec0508413012a1a543d8872107ae008c1a2944e85630244926805f00b60144158808d01260f2428083d725ce11b41a2834f03ce3ab47548eaf1d4a00c4102867100c10ac602f8091249a0ef402d865105624c2c7578f010142079c0a08205016a39d2158c05f0122194415886cf82820e5601183d6856304cc1de805b00a23aec7548ea5267e104c050820526d64bbc00781ee8267493402d805104be0f5c011834f25263ab47548eaf1d4a3a9c01880a1040a018433c87c10d9e246c98b4091a7060244158825b2462079c76980910562096c9188651028202d402f92d703ce04cc02883951d2e39dc78f802d022201b439580951eda3e12395c05125410e5604882b104b648c43288141016a017c96b81e700a201bc1ca8b0d01290e569c1825b0656014434887c10cf20e542d38fa51cd50e5634887c10cf201447d28e80856304cc048805f00b6195432986510562079c0a080b5072a05fc0ba83c91d1a3a7c74a8e971d0a1404963847f0bce3a641fe8e3f1d3617641ee93a7127d0e5602f809102660ac43288141016a4b5c0f3839525ee4c2a1cac09100be04cc15881e70c1e180c16a83950e562c3620794328e574dbc113806f0ca2050405a80ab2596050c96b81e700a2025434886950f821ec434286790d4e3d343958b0d27ca3a2473480770222392402e823b1d412c360378051012a1a543d886d30d221f043738685044e4e0c102827b254a17049fb92a703e60efc00381ab055e01ec743823b1c7d1cae0288e8d1cde3af477c43958ca2050405a80ab03ce0e547a942b180b63aec9188ea91d623abc752806f081e0ac40bf83c9261e3a0a158c2050142016c9c180510ca2025434886950f821ec433c86e70da60ac474182af1ec607b42e081a90e550ac610280a100b619441588021044a089c13d85d91d650ac602881050556501c0f641338122017c9c1813304b648c40f392d71da648c43288141016a079c1c9932300a20ac45868f3b1e3d2c3632881410156079c1c9938300a2180c306806f0656025434a87b10d4e140427e846d092a145473180fa90d70cbc0ca42b1a46219440a080b50156079c1c9932327060144158806f012a1a543d886a7065621ac2d3944528463a02435c0511cd62c34792432b9d9a3a7a158c0511e3e3a5c73b8f8900da044423a85c884573cd478a85a71e8904ce1c9809100be04cc0f392e700be0244099860303ce0e4c30692f50122017c09981e725ae19440a080ab016a0e4c991805110d6025434a87b10d4e4a64048805f0266079c4358651028202ac307860305aa4b5c1c9932304560ac49b78227065521ae306860307261264305858900de3e3c74b8f89268a11d4435432b840a0e4c301860b0b12014458792a50ad64c9c1888f6285633cd49ec8e8d264201bc9ab422b8266079c96b8393264601449488ccd05623cd403681b1268a5152099c3930c06182c2c4805b1d763a942b5805b25e23aa2048c2631d72017c02d86510456079c9658141028602d412f8133012205fc0ba83c925ce3a3472f8e8b1d0a140423f802d258e3a6c71f93a7045a4eda099c05f1d7208ac0f392d70ca2050405a825f01560144099850108da0cac77a8e891cd23c0c036811101f61a8c35487c10f3619e434b8e9d01290cae02f8653065604cc280846d00be3ae411581e725ae19440a080b504be02ac02885611cf60814982931700da06c436b93f30ed61a043558e9d1d2e)) (q (ReplayFast.packedGroup 6 0x3c7c12582ed28190c6e02f83290436016c03286990d9e385c78584cd10e64ac418d46cf8d320c64194805506364ac402d922b16224f349b0431b881e0c640bd806b0ca6194418d83cd00e709440398224878708cc04d92a48637016c9158e3326ca025434b879b0e0e1d9c18d84f7055611b408583c28d330c64194817b00d6016c71c8fa1079a4a6c1e592b11cb90f2e779809b0466066218cc05b0ca2387c1e68319065b007401e93a104490c6602d80671c3d0196307860300ca0c6416a92b107850c6610d805f06321b3c34c431980b60c62032c05f05d6016c03283198d9e386a175c05b0d9e387a0cccf111de601540ff92a4831f017c1a0821b0caa063c7818f351d96015419780a503321a947c441999d9605ec0358651253602546878cb10d2204ac3e086c1033214247c2418f80be086c175818f0caa1a920c7c05f0682086c0c792b100b6383c91583ca831f0d0432a816b06320cbc425818e863319540b583191d9e507497d8e40831f1944197832d081e063c72d814705d227da196cfa11cba13340a38a0e8633016c70783191c650bae1a08ef91d860cb47a28055031e3cf43d2805502f601ac7268099012a1a543d887210a0211b41758e8d261e4c520c7c17b00d6133468789670326063c27a809527161d9a3e5c2ed00d61b7436d8217045a3972354c05b0ca238e470d8e0f0b4e0bb47c3422b8ca208ac9de8cdc8437097c02f817b00d6016c10d8e2b1e063c7c02a81b105da4ac478f8f3500b638ac32a86530ca2093472a822d0136085c36e87c30d2602547c283fd080a2d7c7bb83e107563dba032c2ed00be05ec03586530ca2093403286a9045a026c5b2880516da13341e08f0b012a06c49eb406580b6194491580651c051e9602d92b11c3d1c7634b80948437017c10d871d1dea0bb49588ef91dea3c1c32a86530ca209341fe8e4907ba08b45af471d80be086c36792b10e391cae20193508e3b140423684fd0a06139c02a86550ca6194412683fd0e3a0bb43958f391cb208b45b68b65077e2d7a395c05502f601ac201872b1c9a02a404a82eb0d2a38fc3d893891ca11cae201805502f601ac04e83dd277d1c76280846d02f601ac78a8e4b1e42026c20180951ee61a5478e87b127111b3e95886ce8dc302bc09746cf8caa194c328824d07fa1b3c17686a90dc23ce47c9822d099a2d92354c653049a19447268e5b099a1aa45b246e18ca20f745af8cb5045a133479e46cf8ca6093478a8e4b1e4a3c8426683dd170a1aa61e692aa8d4b13f428086a1897a148210dc17b00d6016c70b8e2f1c36387c02a80a908060bb40d880950d261a5c3e1879b0d6e1b743838217044e08b41148e031c26011c10d92e31c0a020c0578143025d086e176817b00b61954707821b065e13f428093ed0a420abc2408e06892f3d847af86550ca6393c1fe816b07ba051c51043cd8082019a1e1c05b1c2e381c9158f668657094c70d43199dbe380a10dc6550a3a016c328922b1c6638bc70785091991017e129805e81230064a18868880e70074033405f8c16180c328805f04b24d540bd81791f3a3d7c77f8f191ed63a4c98785a70b123d7410d856b025a335202fd2eb00b6195402f825926aa024418c80731c4e3d7c7b585a71e8e0cac1e184fd1e5a14021e1c393285e1c72195c3390d4501ce307860305aa194417680731e063e4474b407385da183c30182d50ca201cc1e18ccb0656169c1578f1087870bb40398651078613f4280846d08fe0f347888e891e12169c36d805301624dd43e18efd19561a9419c80fb022e3afa1e6c2ed0caa1944157832b1d224dd465583390a410f0e2669437055e3c2a039c2ed0ca2209c62b8c5d0782133419585a7078602c47888fa10362140423682eb02021aa4353879b0f6219ac37086b90032085c097802900e6089c0a180831cb90c66048825926aa180c02d860b0ca2162418c83cd1c4d0c6630182590c16162404893550c1e017c16a865105da0c647818e971f1e4d141578c5a8633024412c93550c1e180c02f82d525d60bb435084970c06182c2c4865106323c442d393751dfa0ce465543198ca20abc74a8e9f06560c62350c2ed26464c6424b86cf1e223c1c3508ebe8d9f4c640d882af1d2a3a1474c8e9f065615ac05393fa892f180c30585890ca2317462d85a71e223b247c0409184b24d54307860300be0b5478c8f1f1dea3a2c79482af081e02441c984970a0211b4175805b1c3619543298f21013a392c36783ab07ed1b3e01e93910109125ea168c888123182c30186511e3a16246e182e918b5017e32a805f04b24d5434c8091261e1b3c158849726791b3e02f825926aa024498783930d9e3d7ca178f6b0b4e1c767b28ec70caa14747b085091b791b3e987839326aa4bac17686cf0e3a507c984471d85da4c3c1c980f10ca2103c2d3883b1996133436d8ecf0f861a4c04a80a728851b3e9878393286a50f2048c6990122125c351d391033d125e3078603092d0246301860b0b121a643288091079b3d7c77f8f5d1ed60f342b585a719aa04ac9c88a5681230bb4a288655012213f428084810a4102461768651123a02447d046a1814e4f2436d469980b6182c30186511c2e389c7158e3905da169c665922b261e162418c8e28892f0ce416683c982660412158c1070267006c033409185da) (q (ReplayFast.packedGroup 6 0x118a234c61d08d1192630c86488c97186432542f78ca20bda179c65105e50bbe32882ee8d33016c5d746978c5a49c234ac05b1c651a4e02d8e308d23016c717468780b6387a323c05b1c2d17f602d8e1289eb016c70744f380b6381a278c05b1c09125e02d8e0a884b016c71b43fd8242065a1e5c06b015e051409743c38b76092a196d2fd0db90cae11392e2863716ec1fb431986320404355813f06390c6627893dd063908ae02280e4843714540d0419988ba03ba09fc76b0e1102560bd82ed25520c7436987b10e0901ce3e086b480bf02547a4805f012a3d1a02fc0952706017c12d82630455017e02f860f0c06079c04a82cf270601cc19e813f258e1954329819907fa086a09fc05f012a04fc175427d80d2026c119803500ed0256039805f00b6194404a81410036019c7158e2700de4b2c0aa8143258e079c02d8e1f1c0e4d947018e0500a605fc019827d00ee1a1c3e186930e5638ba13ec05b044e08b49b78e1a812b017c02d827d00be016c18d80730632096c1a0805f027e079c02d8e1f2696381c707817f065e0cac70280ad021e016c0f38e0700a601bc9658143032a1b1436387b10f361a9c34b80fb012a11b420685011c650cae02d8e1b1c3e194c328935b1c06093411682e716b90c6e09f8e2a8633017c0f3860f0c060b54039834105b10ba6011839080e70954328805f00e6050400d81e70c1e180c16a805b05d2019c71342e98ca2050400d92c72706079c174806705d5086e10d84248333066474842eb80b6388a174c33900ce109402d86550ca6385c7158e07055e0efc1fe8c7a84fb04fc713422b9e2e169c7ac407380e6017a10dc3bf18f506661578efc80e704fc039418f839e488a09fc6550ca2019c958801b007e04fa039d38300b638ac12c8e390b4e0caa02fc07300be096c131935480e701cc02f82551e5e016c713825b1e323d7c32a8653079a019c770824b007e00f49928043045239cc727821b1eb501ce0c7827d0d4609f411582ed00be096c039817b0ca61944194833d079a019c125801d007e00f4992819905d20aac9f687030f860bac79a8e771caa4aac0a489ae85d71b6c7a28ef3035a1f2a174c5fd0c16180c16f81fd0c8e0eb42bf427d80e6017c12d826300b6387c71586531c72179c175422b80be096c039805b1c363c7c78a86550ca60f34033824b007e00f499280431cd6392c9558f1b04370ffc0a483df1365063e0c78f5f00be096c78c82631ed6169c763805b1c4e4ac424b418f80e60d0402f825b0ca2063c79a8ecb1e3e0cbca0742178366078a0c7c05f00e60d040c7825b0332086c176821700cd086e32985e70ca23c547948ec11e420cbc2ec82e91959085e32a86530ca200fc01e9325008639041ff89fb14060efc4fc419984c6017a0c7c25b00b6387c13186a8825b0e8c24a407384aa017a032d2b1049d017e032805f1d4a3aa402d8e0b0ca60f341968ea31d4e092c0ff82291501019602f865300d601947af8eff1e5e063c7b5937100e63d842f380a90bb206647b58eff0c16180c0bc8e93261e16247ae939b0ad604b4993419980b6389c1e68ee103fe01549a08229065a3c620c7ceff1e5e016c71380731ec2063c1e68ee0831f140423684fd0a0602a4201805500d606ac0ff818f02f23a4c9878f5d06964d341cc418f83fe06ac054840300aa1cac95386910ac21f042e886e70ba6097ca05827a80e73bfc7b284cd1e5e016c71383cd1dc207fc1968f2f1dc2194c78c824b045229d2032c06b00be05ec10d818f00ca3c0c79a8f8f1f0a015420480a90bb2025434887c10dce1ce40398f75034901ce79a805b1c560ca413f83cd03fe3ba2032c05f0436063c03280730332085c18c840f0ca6179c0bd806b04564cec78385d9034a140c21387410e161a6c449872a845701ac0bd805f0436063c03286530bce01cc0cc821706321a8c02a840f00b6183c30192e91c5e02542ec86950f621c8411582d51c0e0abc64f422b80b60154207930f1c520d2c989421780be086c0c7806500e608ac32985e703321a8c175419982f601ac7a28f111f32015420180a9012a1a4c3e186b70dba066402d832d1c71066602d8e3902f601ac79493d30362085c113822d1cba4ca497181430dc23a02039c17b00d60ca40cc840f04fa0c6418d92b1079a194c32880728637016c3288e1725d238bc02a80950bb24bcc34882270f82089437381b526c209fa13ec06b02f6066432985e70ca208ac17583cd049609f477a8ed71e0e0bb411485d916dd09f617583cd081e0ca40bd806b25620154955827d1cb23bb40ff83c285d7016c3288e1b1c5e0bb42d3937683330ca402d8e391e8a3e641e6840301520f2c0cc8e5d044e4ca40ce84fc80cb017c02d80651c560cb402d8e2b079a1a62032c31b031e086c02f805b09e60bac03284f51c660cb632883cd065a019a27ac40f02f61334351806b00b61b3c0cf81a50286057c2818e0509ea02bc3b681310e161afa367c87326ca02540d286970a061e6c3b384f485d70c6417544f382f601ac02d860f0c0638e47a28f111f42015494d84cd084a0f3415582d51de6067c0d581ff034a050c0f685030dae1dac35e8769026213cc055944c8637086c02f817b00d6016c194831b1c563c0c79a8f89079a015494d8ee903fe0f0c9588e548d333ba479a86530ca2) (ReplayFast.packedGroup 6 0x130c2314f938cb60932096c63302593e4626c84b71d593e3e2e58f8d8dae4dea7c4d08f028e40b27c3c5270a953e162ce863e9f030efc2d44f778b32152a7bac3bf09a13dce255927a9ee318ac93c4f6f885a12842284f6d8c5603dc25080d308f249ac2284f6b877e16ba7b3c6f70e993d9632d816a9cb3139c26947bf8816396233bc625056a190433b87be9ec700ac9f393b50ee93d8633a84509ebf18bc32541c18092021a0dfc1bf0382185a7aec4e90ebe1dc42874f5b80da4dea7acc51509fd3d4e05885c89e9b08448da4f49846e021a7a3d071006643427a2c52724453d0621784d29e7b488431f4f3b8a4e1532796cf2d05c13ce674285aa9e6b177c799c6730f753cb63178f2c9c9339241cc4f2fa08204648134f2d834a12fc794c2d90c95393e2028e4f07393c9619a87c09e4700ac1ee80789e3b08b478e4f21809603aa78ec0770d1a336a78dc179016204ba78cc0a308061722449c0391125172602985c89e2f013c0134f158a7a3c4631a8616865b09e41968cda9e1f06b411482189e17104c2b1839a9e13176413f4f0781760432781c245010d3c0618f829905dd3bfe271808102dd3be677c8eff1536166461e4eff8b3a165c5494ef9989e2a642cd8c3a9deb2f8c1838b729d030c3c7404773893a1dca779c5250a953bb6216849d08a13b8629293369dbf13642314ed78c621922074c0ef003603a2769c37d08d53b3e30c92710c061972766c6110aad3b2e2a48ec98eb61e4a763c5b10bd53b0e93886050ab13b063a2877b0a9217cc2274ebf8c36197275ec08108013ae631b82ce9d6f0e0c75ac43d08cd3ace1c1846a9d5b10f42324eab87121572754c19d067d3a863b8850c9d3f0e0c92c4e9d80d601bc73a842f25021d8274cc36f0d921cea74bc7b50c813a560c985109d2714ec29c80269d1b130c28c4e8b850e0d022f3c2870bcd3a2603780691d053a1e037806d1ced3a163db87929d07106c1f24e81830a0cfa73dc7b70c8139de29385ae9ceb10bc26b4e7380aa1c9498d92b3263e003c0f74e6f80de103c3aa4e6b80360772734d3fd0add1b0e0ca86c300ed398e02480849cbf012c0f14e5da6861c7a72dc0a3012e02848334e59869639461cd8e4f8cda0182726c031014208440304315865e4dec09f83149c9713740b74e498cda4f9a71fc4db0276006c0424e39807a02121ffc5bb07fd38de05a8155027138ce04e803707c201ea718c337034938be28b865c9c5700bc0304e29804602dc05c83a70ae315c42bb86169c4f150430b4e23a5c6057c0228245010a03bc70fc4df1c37187432e4e1789c21972709c3a70769383e15d82c31c170d641ab86169c0f01b49e243f789b60fda702d2bb03dd380e15780ad0d524b0407c47658eca1d842684dc7a6fa08726e1c07705fa04ba66ac1ab27de4aec0f64ccd880e1d52665c02b07c24f9c664d3b500f132d634186dd084d32ae025924a98bb090c32e4c578b6619725d7c4b9087a1bf25c2c50b08412c3e1a38398961b02cc08646c3a6861b0a53ac0170735283e2b285d70b8d280e1f0807893f7142c0cb49f781f648fc33549af8c32197248ec4750201246e3aa92ce9127113406f48738ce219aa41dc34d074d209e0af819e900b11b43f3c561074d1f2e123865c8f8f137c32e47c5a5761aa23e1c67d00c11f0615582d88f73159c3d8c34707351ebe29292228f5b0dfc2db92630aad1cde39b85f886a7058c32e435186a60d4430b47a9808e091c1fa80868f4f07fc3d2c09b006a08cc3cd479f85a6041a3cec2270ed50b4e31b82cc85970b2c30482d28633060c18c479b80d24bfa3ccc055254d1e5602a8f628f1f02a448d478d80ae4bba04ac05501291e2e03693b28f13028c2104785880e4f7a3bfc04b24911df632892528eef05cca10477580d251923b6c05b24551dae02581dc8c9f1864327406180a2018202ec05100b9018e0288062825f01ac09741ed80aa07b203dc06900f508660368218826301ac098413580d604d21cdc057073501de0348076878f01bc1e3439980ae0e621cfc057073d0e7602b839c83e301540f841f580aa07d20f7c05503dd07ce02a81f28203014c08040fb80a603ea07ec05301f903fe02980fe81f3014c07c43c580de0f1203cc06900f11da620d83e2843b01b410e4767a42648423b2c7b90f591d4e3dc87528eb71ee43be47318f8a1cc2333c7b10ccd1d663d887588d971ec4365469f8f621a7a3aac7c12811197e3e0865e8e531f043cc470f8f821ca237bc70f0ded1ace38786b28e971ddc3ba47418eee1d9239bc7770ea91cd63bb874a8e571ddc39b47218f4e1e5238dc7a70f111c4e3d387348e171e9c3bf466f8f8e19ba384c7c70f1d1c1e3e387848e071c2c3cf46ff8e161e32370c70b0eb51b7638587408db71c2c38d430d8ed60c3236bc76b0f391b4e3b5878a8d9b1dac36646cf8f361d9a363c79b0d8d198e3e186628d931f0c38946b78f861b222fcc7af0bf119be3d485f8861b1bfc18640198cde0062335c66b0031199e33380188cc7198c00c465f8cbe006235ac2ed02f60c52354c05525510f2e0b883ca8d4f18b494646a38a2a493a326c6190c991a6e02592508ab3186c2ac42f18ca20bc2232c61d08c9155e30d85568abf186c2af455b8c36156a2aec61b0ab911ae30e846a88cf187423344638c3a))))) (q (q (q (ReplayFast.packedGroup 6 0xc2450b516f8c4a2f3283ac1a10681416e5ec82ff13a9271e18282f9138d3d3e17c8a8485b70b6c7a74bdd97ba0bfc4ec4e0782f6381a3cdc09b0f353e6605193769edb16349634f0981464bf275ec0a91e110ff604f83fc9c9f028c7274e0382fe380a3c7c4090f1d19a605086689d77184c1784eb18c464e2203dc03500f53abe0be92ee9d4f187495e4a03813a280a752c42d1ed938fe26e8e3e999716cc2f54895813a332a3c2c0a70f0921de05293e0909313647cc41bb83764e4a1e2c4030789211e2718ebc901302ec97a48078b163bca3f7c0bb02091dd604b87748b1301ac0378eb1249a3abc0368ea704b63a9412f8ebb0c16180c2c447e587e208fc40447978fca2094423884910ee1fbc406806900da01bc83188070b7208f4440905b1d0e1e5c39583e70a8e41d23f7c84910ee01a403785b50b6220943f781df20b51fbe2d885b50fdd21de4129429100d21b62b5878c909320943f28849108e21b4183881090db201c32d86570ca601bc034806d0b7216d43e5823f110245bc74387970e560f9c2a391ca909320943f2880707b221b4404c849010d1fbe3f781cf03962022436c5b51129211e18388469093007c1ea47fb8cb63a323f7c7fb03a21fba2c4c56b0b12222a423c88d0b6a202a422c41b0a19210e037886d241a21c23f2c8250fca22423f4c3090fd11fe69df867524351fb640585b910fd1f96403806f00d20c1c1848301102216e442487970e563a241f387f90fca0da43f6865b108e3a3442147f9860e0c0440885b910921e5c3a0806b00de139c3fc84d51089212674388848ff3201c1838309102216e403780690f261e5c3ad872b1d121fe41f347ed8fda21f23fcc7ed10ee149c7bb87f88fdb196c9e287ed06d2067443384c30a411f963f2884910ee4f260ce851ca78b20442dc8884900f4f142dc85b7100d4f169e288550b760c1c40453c5a78a4f249e985b3101b0c1c40653d3a792201e1838806a79316d42dd885aa78b0c1c9e285bb10b23a1c29387930eb63ddc3fb53c590163a1c29387930eb63ddc3f753c185320b329dfc0d71edd3dde0e78f76a77b12e423153bb88c64ede3039270a76717b42d753a7899214829cdc0210036078a9c9c2b903f94e460d981fc9e673a143204f2d8bc23ccc3214e51866a3cb23c6ce510f194e360d881f4a71747b48ff85a7238d3cee1b48f3aa713127c216847aa70f0c241858b4ea7071364232537d8c4e188c6fc53798c6a14dc2bf53778a16109a9bac03f24714dc630b835126df14fc01343c586920f6c1e249b9a6de4dc44d581cf13714dc60e581cd13a94dbe4c7899f03a22642808c4dd202135f625084a5094e35f2963c6210a4a4b1c31f5001a00218fa9b3c56b03dd4d96271816ea6c71a2436581d6a6bf137c234535b82ae0212361c14f01321b0a9acc4470c2d1c363a5870ca6ab060423a80faa6a70c0c13d4c5789b6315a9a8c61108d14d3626f843d08d101ee119807aa6971eec3214fab87e63eaa9a4c1ab03d94d1630a860909314d063118640a67f06c43cc4cd584023352374c6b70dd140462da865ca00319bc3d94fdb8a6e15627dbc6110c0a12522c3d0112001160e2c386050b053eae1fa865c9d7b16ec75e4f5382f23d4a7d4cfa91f723e9c0a38fb69f533ea47d581491fb53ea60a781451f51394600b80071ca14cf62d88556a67700c49f3933986de1b2433d53378a4a1522999c28706854c9e07b8fd281e703d407992d09cbb397403c53258c620b5c324532381ae115298bc28d262d403e0ff8201201d4c8687e8ff3022a451298cc205023e427a7e8cfd102263efa8a5d107022a452a98bc5251de618a495a53158d920db2989c10f1fa54c46988811502364202988d093022243b2987c1f5258204027eacfd5021e3f0a808c1ff20214c369809264a617045408d9082a18f431c7df820921594c26102820122e54c162dc855ea60714dc2c253018e9e1dba3e3c5b30f8d49ae21692ff24d6499297fc0d71dd94bf633f8723287e0e623c6c78d03dd4bde308861503854bd62418106a5e706ac0f752f189c2118a3e1c7c30e791cb638a872c9e3b0d3c1e8468b85da08b4345812f000a004c78e468b8d7a1aec371868b0f16001c03b52ef899a04d2976c18306394bae0bc80b102013e361ae86168dcb0074072427382fe0402136c06f0b4e06c4136879903de4ccc36c82730e06171a136c26d04321b949988703278e09dc2e3426d84de09b47c685c6a5cf0c045ef52d786ba0f42514c7210ec5252e96b894b115e035c514494b81a203644a552d791f627540698c0ca59f428c853847320f94b1e3da877b0a914b0e328865ca57f188431e52bd887a18dc30b52ab8bea0aa2954c5270a91147626e851ca50f165c954870b0a9617b42fa863f250e0aa2954c6f30f760aa42f8863ea54f073c15486f30dea1c2c39a854b0be61142950c65b02d605a40228086a53714dc2ab52998c6e123a765c5271d9616a2948c5c10a5a16a2940c5bb0102093293cc375070e009a174c01b05d14966024808aa4a709a42ef4e698b8214b47345251a33a46b42d391b68f471d6c3d1524f818e0aa2702ce0500c149268e39071045a4742923c0d31edd48c60e6854ea45b031c228522b89823d7a909c62d0c91484625f8f5e9f4b17e47d0c735089d3e761df920c9f33) (ReplayFast.packedGroup 6 0x4eaa92ed25d0c8154fe73a8c05077e3132a9ec08702d954ee217921caa730564a64c25306813c4630d85371e213ce679c863ea93b532ca645207a93a481aa9bcd7f095e2552a9ac29f05dd482e3108c46a40f2d041818be6a2bf481c8af8509241554cea8f82eeaa6318943108c9aaa5f041c16553bb87064eeaa87c30316714fbe29685c10b551dbe286876f09a94eee9f784e12775512e61684e918494fbe27095172a1e512ca828c532a4e31449f7952d8b3a2a72a95ca87060629a2a93d52711f2129c60d53ef98a630dc9f787b50ebe31346168c051f3b3e746125529969a0c0c5fa5527895e128c47a55258b3a16546215523aa3e0bc2a90c1370ef9547e14f82a1004d3c660378f18aa3b14ec0e1551b834a05a2a8cc3bf1d410d7e1af8026a77b10f427093bca777131c9dd550fa99e0e0ca8c951d299a1384a87849b08c610f41838b99094a23a2a87c4e12a360c1c5d98bb9176e2e24a87841b077e3a845cc551b89c219442d8951aaa3b546427086510b6e546e18389af177154661c194dd09c25464a259505060e2edc5ce8b8908360efc750951717313a862748ea124195466270849b094612bc231843d12c9545e21e93bc88af181c22b9270aa2b04a490e5513a966155aa88c5230b51543e21e84bb08c5512e27085b1289550de2db9436aa1b48f40ee550b860e0c045bd55098252135aa83c18502d1541630d86512a0716dc91254ad9e020c7ca5647538ec21d4c93255018ea61d82a7fc129293527663128c9c937b26f44ec4b4b8b6626ba4eccb4b13b153c632894f094ef07440e78a76a99353245fb54fd8c6a14fc30b54fb83a2073c53f54f996a253de18589dea9eb096c17754f38b6a4b0aa3dc5b328f553c614c8ea6a70f4e1c4ee54a186125282a77c1cd153953b6910863ca9d72d6c312818f150153a62d8929aa9cf18cc30b54e583962c4a192c299064a0bbaa4cc3071729179e2da85e69e7b3cf49544fa19f421e024d8c9b12931529e0e881cf14dd5266a4c94a693630c0418489b0a9c70da4a07547da8fa18f24dec307061226f2a70c0d708a1537e62694dd860e2ecaa2cd4591899536e3289224a9970c04a6554d984260bd2a6bc30119cd3a5e14687ab1d2d53561b48ec0a9a7073491154d1860e2ee2a67c307174553361838b9ca9970c1c5c054c986062d3aa63d4c517070c041838b82a98b2d441818bf8a9872d6c5cc80f711d153060698904939b2d0418589cca97f1b4c3925495a92a1e02a5ec2991e020c7c31882d704b60b32a5dc1cf150126ce18489b2a9730c2c4e247078e0e1eca9b4c5250c424da2a5bc28d0c5219baa5ac1cd151552ce309877ca963148c0e28558a95f18bc9384b7d860e2df2a56c25b278152ae0748e64a95303dc3a686b3024526c618389b0a94f26ac18189c8a94b132493854898c425222a51d49f1399528618389c09f1b0d6c7c65499860a5262a4fc30713695276180830716e9526e14c831f05e12d2e1858b4aa9330c2c59e549784d2092aa4ac73508a9524e3118d04a7af4f5c6085491981e0c24515548f861e1be4159435d86ba0f42a46d2790aad3bce0e78ef2a91716fc2f254898b1a18faa43c1cf132d52161b49256a9070ec402183b8a90310bc800481d8fd22072a3fc3ef0cb951f63da875f241951ee26f94798c3a4b0aa17d20f08c611941a780e1004d5076a17941ca8ef24149138bcca4b7143c92d863ca8eb02d40724cad85f632b2750c75f1d41329617d8ca4995f0bec6574cb185f632c2a39c2fb199d51c6790946f828205b2a36c30119e551ae18089308f271e4c3db8f84a8d30c046925467860234caa32c3011a45518e06b8988a8bb0a34154545b86fe211aa2cc3011a5d515606b928aa8a70c0467b54518602343aa27c2e31db95136011801f01d5512e3288ebea88f511ca24c2fb06122822a23c9df288b0bfc5f1544389b61462800c52d0c424002a20c7350f0150fe51484d686bb0d741a785569e6718847999290a87b508c62852bf8b224afaa1dc6330afd50de1bf929aa86b02ec09d543386c24a6aa18c5f708a13bb690692731dd950be1848301143550764ee830517ed4fa6a0e93e8a85b0c24517542b8f6e190aa14c7b50c852fce29b8bf2a84f0c2452e54258612290aa11c30914c950861848a54a83f149c7bb53fd89d249aa9f2d3fd27c92fce316857e942f285c5f9541d86120c0450c541b86122982a0cc3091465505606c80d71171504e01382a12823111430b540f885e39d4939844ea81b3b043da540b81b2035c4515409809e078a509c3091425501e1eb834f003e4934a02c0670769278618489e0a807149c0c7c59b031d1dbe3ae876ea7ff007c0f153fd86120c0450e53fb850e17aa9fcd28908a94fde0e79286a7e70be45f153f18b82363a9f7c63d0c4630925eed21b17b94fb62648518a7d3276c1828bf4a7cb277c1828bf8871b0e349f0c1db0ab94f7e1438ccaa7bb4f74184830114214f764e9830517d94f6606b80d911594f5e1848a2ca7a71ed431e53c597de0c144ea5397a72e0c241808a0aa72f27341828be697e727641828bf2a727064c44e538984be179297ecbdf05fe276a977c0b501d92516251894491430bec45049fda5de0c2417d89fca5df2f5c17f89d2a58f1c8494852bda12e436428490e0a4370c249cb4a178602)) (q (ReplayFast.packedGroup 6 0x13746cd84d10c3a194426e865d0a021fea6cdced31f21312e3118db69763189464f4b9b8b1a165c6214b8789ba0df437e846b087e1374290815f07ae0fe22dec6a10986134214fc21329bd0796350861d09a213746cd85bd2af6527430a8609053e0a6423280e31e52079416e917f170e50bc8f58b9b176207446254b9b877e2e6a769ced30ef95276a4e84d11b361a8426e94eb2706115c23554ebab2e134426e85208b7b52746cd85bd0c120a647944e59a5f60eca2dec4d10d42137432889af1b3616f43be8e590a41537e1de85aea1ff0b8c1684ed382aa148272cc1551da52e1ea758b869b37134435084c529391a8635094de8a3b10bc22880c7033a13740b481291cb21472514c42f085a366a350d4c70a4e43fcad28a292b26569451484d12ac61a84916c30717991a86183819d09ba1a849e48905184a139c9164a298a4e562c51455a589a20674780831f2991568e07b9118ab430e8c25e83b6ab3f12f4ac45529aa525552acec6350b0130466088cf0ab370b6432453a7833a13749d355958602305aa90c5bd0cb953ae0e68ae8a1ff43fca75949d09a254060ce84dd0d4153ae26884bf8c5e12fc93854dd860e3012a5ad4b5168149ce31894a4a1ff43fca4e84d1033a13746dc8d991b9a10b49e484e7131a48b4650949b18a604a493993bea45b10b431580f72a0211e4094875102d21d149164c1186023042a67cee70e754dc631694a4a4e749cc26950ff89a2137428093ec900f4ad440348e389c21192268c8e309a25592471c8e329ba3134471c8e3053243fc9b883070a4e53aa9b8d0ff11c60a649b88b50a79f02bc9e75371979a1894a698a9c9453564c5ca44d58b5228a426a536f8c66185c29ec53d26dd238e9b888e3299d52ee2538972a6e330dc471d0ff297612a4257849b2b2a0c1cacd95210ca2236c30e84e1087a3ab423180e306c23db4471863326e1566e25784a311b952eea5d94dd2b295666180830714dd52eeaca90ff060e52eaacad0ff2b2a12bc4825595989a56545a8559782aa1df2acac52721fe2a740e6859b269556060e69580a9a7149ca69534ba696152aac1c4a309522e2a5cdd5831735563e25c8eaca977563ca5d9220ab272e742178b511d2e2d6aac8ca9d060e2a02a69c59b29a5563e2cd8a80ab1b09941308582ab170c1c60b50ffa1fe2ee487f830718a556261d183b0ab0f4e642105585877e1da2ac1c30718554d2e385934aa443488432155818b3655fa74bc6251d2d55fe31e9221a4423e1aabec4ad093e2562abdc5b329b555e63a787b2aa0318ac07b9500aaef18ac14685f8aaeb510479d5501aa02134aab9c201024955c614c94f5278143fe87f8ba32adf0c1c61b550baa162fb23dbc7b71bbd55b60e894baaad74bfc4b35569825205a2953c599254d43fe93b84d121fe55965d48307187d52f6150877ca1ff559427d94c709a255a4a5e956b0216077c87f94efa9760c1ca7754bba9762d42ab5d4c3060e30945e680f7120955a6274944b060e2e62ab3c49d29092d2e2718b4aaacb2e74ab1c307185954a61809528aaab55545fa55619b964ec46db555f9a4a55761808c3eaab7149c2d555598b82311aaabc1cd117955561838b7eaaa714b431485c10adf07ac2b75501aa0211e21f1c3bf07c549f693e8b7d96fa2fba93ec30324f948ae16c922a8ea710d42748753276155461e683b49c17382c1d3554d86d24eaca20854eaa8f13f4249553f808a03aaa89c3bf1dd90f9628483e48f2718843c99290aa0b167413a8f2ca98b02fc084530da61a14329ddd50124192e0e274896089a313445c18c4c89a313445c18c2c89a313445c18c3689a3541426894c517064eeca5e92772896305c2178c05184a2f3448283bf2a2553165c194c4aa73110c30b53fd883616741378f2c97070c1c9dd84d11706533c93b93fd1729544e3a9920ca7fb4c945ce8b9916b64ff447455078b82355a932c43509d24992a59c361275552669d88d452a7635baa47c25b057a0bbaa3bc3bf252149b61c3855a9e6707141b0855e8f6f17046eb44d189a21edc6164ea18f761c6c2b747b789a21edc62948738a6e55323dbd50509a230dca9c8c4d2a8e12a44398c05077e314420d8ea1184a3ccc62383a30c6649b429b85850ec2096c3db8f0128ed49b62548f33188e18cc1d1953f025252cca4d8bcd0c4a16140f4825b28ee0bd417987b30516523a913c1292a0d21ce254842f0286186c2d892c3293230141df8823104a2f34a898625025254fca07876106c20dac1b187b70e8e49b49138451052e0a5443980dcaa8f4eec60b553989a253127b9c0d71ee5544e2d8877d2a260a7c1509278a9a318ccaa3526daa26155c094852324da4872a4cd49b063e54e478044d189a25342a1dc26328754ece25588e69cf70e8c1dc44d189a2533236fc1ad0cce1b7c66d44d1aa0a050ca4c84d1299d203e32f871106dd134618384a9085e0b945c193b32a8653741df880f16b60a343128e7b0c821ed43a287ab089e1144299853510221d841b580cf0cd6554426886bb09d604baaa8c307085e48745d953b3860e12a4217949b1e0204a41098bb317120efc90e87610ec639ec39093b2aa9f14dc2ad554d874650eaaa5c5b11fb555262d8855eaa8f0e8c2c25499a7765262aa2c7130e9155063129540aa870c1c5c45541a512) (q (ReplayFast.packedGroup 6 0x59960268462acc710d47ba56618c4a3e12ad5c5b70abd54362708468a0a7053c0a290529b5f36bc4c084a11b194ce630395aa90db104c436517380620d241ef93392123025c030508b82ea029ca1c4cc3842604a417682f3198537d66fa918123a207fc8da4df59bea0834101919e9beb45cc10391649bcb137c2354b2ba05e422c0a39090963f2c7c6f28b231666162c5954b2996462a6c0e88a7e9643072c0e68c3c963f37d45948b210b222c7a5acd50d178e072c5ac550d839e073459c4b298b1a165c5944df58b2a166c2ce8de29bd70104a864de59bea37ac2c98de49beb163c2cc8df4acbf00d4119936300f5597610893f4acb700bc9f3560facb60484b07565b9fe6045c7e6565980420392b2bc02b00ed595605880faaca7166c4d25651a9be0392b27d23d1cbd386e26c8e1a826302c4098564d82e604540ca53eba7d609e2b25c2090ace1e32b24c34b08160e6ab23c02b27cd591617d8b6ea5474a8c75e432d835a08a419654c3a98601d463d894301ee3512b21c06d04524a92347c6db0d1d590602081e303ba58fe2dc855693f7029c4fd4a4593d626740f58a44ac7b02ec083563b807e03aab1cc355074d58de2b292f30db21bfc2d040118022005c3cc5635841e3ef250ed6351a3624c40c58a1cac6b58d4526818912e558d60c9818d117158ce20a84090a19173620a85ccac63014c02a82b6ac5f16d4125562d8e8a4efa3d7c6210f5d58ae274850e8ceb495c33a9340ac53100c21153b38c5e12ec9384e8d89b23a3246fd62911be12a446d4ba197264ecc5d05629895e12b45c647a38bba1e8c2a4562787b61772b12d20f08c5588e2228494ac4302a420392a4abff149c38587212bfe152aaa2c04f2ba91da624e87692a8a495ab0fc56b0aca479ab0ec77b0e8a153cb0dc2a708a558660ad813aa8030144a0055ed826257b49f35617880a11cc587561588160d2c1cc56138a0e05dc1fe491d83022472b08c44d06d9583e08a90fcac1b0284030560b870616e494d56098cfe4f9ab03c71506dd0ace14982b2ac0b035c8424195813e06549a393e6ac070e0c99e56018222043c7f34f619ec218f2affd55b038a084c12553518b724d442ae55fd8b6257ee1c1929aa7db136c9f64f09880a3c22724c10f1c910ffe04083fe871b16ec1c64eab8b6e3aaa4e3c301138d01ee04d807a904f0cd441355e58b72579298cc0b3020d03ce02980f28633014c18c431582ea0c521fdc20126310fe61fd865b07f139260b995ce80bb017400381ee8eef0454784923f0eee00540028e489ea701ac7a955f9abba134288cc77b0a9d146e261851aa19b4c6c1cd5017a19a405c0889118abef0a0412855f59e020c7c11a8340abe7040c1685593890a564aaf8c5cf0bd10dee29c837b0aad1a2e04d868aabdf184c30282ceabdb4b7433d45798af2185aaf5c19d1c9557a631a8584abcf0bec54f55e58a7607642ac55e382de05ac05a8f20abc30a740a055c5ab8a34d2aefc53b20d154e601381372a4550be31b9538a6fb4df4a174d37895e34da161c2c30c2d4c4e17c8b3aa62346048388231238d3f869888fe126263f02aeec6511a05576e1c48400a8230bec65d51c58c665042834c5b10ab1419683291c520d208c48bb5065abb608a41199064abb741741169170aa1f0c04a8755d9809e155a501c037140551c61ca94709cd7008473555d7863e0b7a9d4d3a902d557561a78026aba70f5429c834f0ab92d9e1838b668ccb0bf43325097ab96425c7e281152109574607d800d0ea9573e05680faab9b0a1c12855cb9fca3f5c08d90f09fcb043c0888fe48433169c10c55c987ae017aae3c10705a132c6658830127e5535ea6b8c04a79f0bb49e755c599c60c44650479f8f3e0b2aae1c635090a185a984c02d27cd2b1e17e8ac699eb33d47f7930922c957065f382fb194556fe16895bd817e185aac9c6372821121614d95bc88fb121423e861696cf0bec5b34b9997462e742748b9899eb33d4ac955bd853a009aaddc301184956e62f7844e994b32945f655b79a9e0efc6df4cf5841607fc7fd4921924233d2adad01923a208148da55b38c6e111414e8616ab631384907802701c2119289dd13b05f20c0454255af85f62b2289dd13b150d56b61808c04aa43548466255ab8c2a0b32ad4c93101ae33daad3c9672b2f13a44b25593a33e4c248055563809a03aa657ccaf06020be45f04caf995e2fdaa90c2fb182d32c66588bf8a93b18c4a4e54eb89ba26baa6fc0b70172185aa4ec29d059941be837919f0412402a1ffc4e307fd51ae17182cca85f18846d8520ba41618fa937c2fb158d44ee17d8ab4a0df081c1088ffa9ac351ac4824d0389ba197267acd0319e92486490849f124212b449149579ac2127c25689569b37134426e81e5093649bca6346a18d42127c256895e99d3129c4a8492199d2129c4904d61928e129c6b04d039a0612844974b8b895a23a24a7c59b14f923764a7849f095a23724a7cb8b094e236a350cd69094e253a0f2c4d10d42079426186bf89a216f626e926e83cb1a840f28d9b09a2137430a85bd08c6119431d829905ba0df40a1865105ca0dcc1e891eb285e174c29091f102aa057c9648403227641bc88c8f1b013a0f7435f86dd084550be30e84dd2a4145fe08284949e530ee4769d48300cd366e2de86a109a2) (ReplayFast.packedGroup 6 0x40f2507ca0f2d17102481f56898aca081cb45806d2d115a2e3cc81b12d13097481854c18aca5304702c003001e3812950d0450af640bc103856104be40c403681b1265a1e6436c86dd074613fc281903f0bb6100c214903d1f3f0f641e74ebda04e3cbc7cf4e519ca240d2394d0450b97172c39492a11d795a1e98f806d04b640c2394c7292543084410692a11f4d1ca62e585d901524d4a2e5c5630bb2101437387290b953946b43902b020a02ec085902902f6394481b568782e21fbc8145685a08a080c950c3cd205943de2ea903ea0f716cc950504d96ba0bf41818bce89173254692831119a5121e243848b251d412667b8d1b095234d2771c119023e048483d4e459dd63b8c1f08e4497432e84118822920992e86824822d21ed237e46f8ba0936b3fb44aa49ab890a3ae246dc8db2d0a26d406b89aaad0b03440698b4091b7236c44d80d911a92d76180830705f62d7286bd68521ae0f7c81f568587c20f6c81e47c381461f0cb14472d87b61cb210bc61b042d4dde202937683ab336c17d81d4ad07057cb3f5681854e39c27b1c0971ec559fe02280eca7c7012430d861d27c559f61ed96290b4e1cec77383c6a7c70d3c9f1544f8c32513ab14c3db2c5156d654a82fb15815306104936a85b7186416d54158c320b8c73853998146109ca0b93e6a27f4e64211512f85c63ae27f7cfef230246d410090189fdf44bc10482031fdd44be8b2820f1ff5431e4588a2b01ae275a7fcd06f2b693fb6a0a94c113bd3fa610182091fed226646388989fbf3f7c89f82091fb93f7e10782031fbd231e46381930316265a463cad10312267244cc8c7117e063444c4e038222380a7d8d0c71f623f2410290b69f6344bc1038fbc8b0f161c7fc8fb11fd2161c7fc8fb11fd959ee54394a715a53fe62c3820d041e080c7fc4fe9840e3fa2b3cc04d2b5302cc07554e7887a539aa76c41b0a215396216849f08a13b361c18ecd109152d61c195169d6713642618eb2a2c7130c9c1512f841208448565057846208b484f46ff8b7648922bfc6090c2615fa2d1c02b0b46424437f86828f3700ac3cd4f899f12422282ad055225e05248474fb18412084410791629f5f052482b4fad9f5e52d47d682291f6152d611682311fd94016816854720713fae0a381969f5f3ebc7f582332009518e2db8556a7c3272450c8f77132d3b16a7692a89d7f0df42004e258b723afa710c5b9071e4f8270cc085049d383630d8e098b724b0a380c61b0e0130e61b492a8921723ac48580d9113d2e6e5cd8c390b2230ea700c0a301423cda6cfc2550b0107c60d5820103e130d661a8c0c9b0b0c245124d7594aa073c4d44cc3860a273a5cfca91185e07345a24a3194ee53945cf49799b3e2c02380c24103bd0c5e4bc95a9023a3b44ad48979062e12b4257811f023a031c30d861d0cae1c0495883cd2cf628c4b3c894b033e57dc30d861d13720344a5a4c35839a2d02518c61b0c3a35d457881cf18151c06ad4811f12f238d218bc11f023a031c30c861d1462518c61a8c1501aa3b1418b86591c1a05ba18bc3290c3a186460a861b1b0a2bec0e7967b1c42384416f833506720aac712831702ae4f347048cc31c310c5e70e861b0c3a186460a8d8515f6073c70881df044e050c700809b00ee0bec3428701062d59ee1e68ef09d8b186417181a51d89518e06396789463518c51856798c3259e41718f54acf30674af58e0da5623832ad4d679120a18744aa84a912e6036445c849b0c3a59ec0ce83012b5159ee32c8520acf318644c647af854e1eba95ad2b50a91518e30c84ad01ae034c4ee4711a5b21c42917c405245e58529f1c3ed0721397604e961507ba39726c6c17f2b9d360e05193e2986b186425580d7186935de6bb84af129928c630c861d182a254c0688a309b0312a4256896a9acb28c406b89dc984712a4256896e94b7296c2c58a629303195c2f1497992f2359461189809acb186430e8d651ad9308e30d86191b02308c06b89629b03166c256895a9303186430e88c315da12b458349798c3636044bc8981095a23242cb858d119e360c465498192f2360430c8a9b01ae23424bccd810c3618644bc858f0b3616644c08d8328c63be26c1c5fb0bfe59f24c0c6191302035c62249799b02186c30c8d83187a035c4bc4d839b06360425685950c360e8c4ba4d8389363ca26c0c61b0bfe17ec30c861d2cfe36346c285950b3a3604b3c967b1b0536362ff85fb0c3218742c7859b0b323634b3e8d94acff186c2ff85fb0c3218745798afb0b2e163457c8af52cfb0e8cb3dc5cf0afd59e630d861d074636026b2c61b0c3a35942cd8aecab4f569c4b952a381524a8aa1fc63505a9135626a83bf0b5a17cca1f44d5877e13522b7c6290add59de8da911b055e478279cc52d0b82164479c56278b82589c948567584d257fa70bc61d1c2d0d6e1ad83d69d833b049e9567384420bd2b38c1592be9564e2dc8558a34b137c1c48462a2f3564c01342b383d60aca7fac61b06a60fd42dc81c08b0f45e42c38ff4a2f34694102820122f146968b5820b234931065a48bdb042a3102374c0a1035a00bc114820b04f21ba40ea566f814208442ed827eacdb06cc72f525f8c4613a492f562589c25892396c349078e1cb41b7566b807a021ab34d5c9069e017aaa0c4a92a81599e7c884d9096e)))) (q (q (ReplayFast.packedGroup 6 0x40fc81c90410a16435c5c29033027e0964b4b4007ad62001c0304101840a585c003c00703d903f610e9027004638f471d8273206e04040c0817302f2410c81590290b3e03040618fa701fa0e9c2b885a7941e411a07ec21d204e02ac236847f1e5e03f2080c273206e087481380ab0046040407c846d081e0e9c7d385611e5e0ea481a9039207e411412b80312d5a5a7481985a70bb6084481794010af60af42f4882c84e7087481380ab004605fc13980f908da0e9c2b0840f1f4e3cbc1d49039207e4114b4e80312d5a04fc2d39033205e176c108857b280217a43ff45a7841238143ca440f8b3e0eb4b59902a827f087481380530156008c12a825704a640bc81b903102fe01b409f857d263d0f06960938c85ef48fc0019608826b04d481982f70633095481742f7843a409c157817f0156008c09f8705063904d610e902702fe01b402980ab0046493481e8135205e0abc09f931f080640fa09ace3b1c7a04d481480c1018615d4926903d00da1b4c207826d84c6411a09fd2f925ca0404402938c826b5a34055821d204e05fc09f813500da0bdc81782af0632410c0d88053004609b41d3846d26ae4bac1e08dc684db158413692a1208d0bde036821d204e05fc02982f71eb61b5c13190470da615849269045207a175c2d385c68da70874813817f0156008c01083a708da1ad69ab82ab03f90bde1319047081e5a3209fc21d204e05fc03680530d761c7409f902f04c60bda2b9ce4d20890bdeb459046827f1af409f86e30d724b940d882af0f1607b413586b4843b02ac01180bb205201ac436821d208e0964132825f04c640cc81b9031205e5abc176805505ee15cc81d8e5120860f5c81e8eaf081a4b522b9c21d208e098c817857304be40c40d8801b04b240cc369969b03dd1b4e10286d28ae708748238263205e015405d902904b240ccb57886d00d6008c97296b9263d0bde10e904704c640bc12f903104b240ccb578265206e02ec81480bf017a38f471d85610ae240ec82282072d7508762b9903304a60954818902f043a1b4417b8561265a5a14b588fa685ef15cc8198255205e02ec8148257206e094c81882ed017a0bdc822856519b1087605d90290ae640cc12b903704a640c41768255205e06c40119331043a169c98e4573817e02f401180211c7a38ec7c7902f0ae640ec2ba83a7020607f22b9cf8f205e5abc0998fa726d640d405d9029017a02fc01082c10ae607f29b5c21120893e3eb4796af10da02ec814806b26d6410c20a94c11f4e15e42cf902b00aa5abc9bd86ed267e40c412e8f8f206d5af6394903ea98321b4a609044a6d75a2c02a96af10da02ec814806b26f61bb4b5e903726d63e9c2cf902b1f1f3e3c43b536b90da015405d902900d64c7c011936b26ce40ea9b5c48d074e15849b556bdad5e5a24822486d817640a4046817102f640ac81b82650b3e095c13090471f4e40cc8178205141e21b481d4a0f941e4112b5dc17b00464cfcb5cc40b263b0f5c81e4e51891a0e9a2bed6ad207d15e62b290448aeb15d42be86168ae738ec71e8573208e104c2b0806b1ca24c722b9c5730af15ade204931eac2f0814b0650cda07643342b19044a19b40ec1a3840507364c6c39e87850baa41122d0d03920760d1c20280572d5a096482385a1205609541298257205e40c481b856b02ea4334b4f45a18b3e0ecc28a85a103492e1639390392d5a38f471d842920761014b0b8b0f170a409c23683d925ae041c085903505870a7405f82c28853142cb5690450bb610a286bd6ad207a435c2018420ad6b027c09093e69f3f10240b980532d5a142c2ea95d1084d10a67cf8428ad67045c82056ad8146029cb5656b1841241123dcc3af208a1ee481c54c184125302b57c0a501425ab6815859f1f4d5a46203903eac6f028c802c4072801283e12e826104ae40c48178a0f20651b4e0338fa68b3f167c82286d3079a40b41068ed384aa40ca369d0450b3e098c82382552066175c12d9031079a40b412482290bd229f22cfd02f208a167c82383cd00ce40b40218203200a43dcb1b459fa05e411412c9033040e167c81d825f20620f341d5902d200a092481f82290da6176c2af85b114f9167e82282070b3e3b4c820459fa08a0f3481f83ad205a40ec2cf8ed32d215aae2b0930f801e40fa7c7c5d72089003e12d903100da09548198263208e014c05484090bb23e3a006c17f00a60abc006931f26ae4b9400981f4801b0034007930e84db103c13656a98bb640faadec0bd2b794aee95d8060ad4f041481356a5891a410aae8c73d0e724be4ae856a39c9650d2b50c1750ea95a7e036931ead3b023c04984050806101c204903b207a410c823963904b24a848194f1786a23c5ab4dc56720895a660178724ad2f102482346d3a06240b481982490452083453c45a1867240d22cfc347080a167c36985472066176c2d0856704c640ba392c0a300c116862d0839a8da709642cfced320820ebc81c8347208e172c2b18f0b0baa40cc39283cd0da640142cf863b278640d2769c39309363b4ab4ac04300cd5a4e05485db084d5a4682083af207152fe11481ff04f51686a5f85a0a67f01b499f568f840e41129b3c56b08264c6c972839b002e4d9a36cc25d20624cb436c87032d1e171a507c565040e4cb436c8703141e5a3e2d3968da49a) (q (ReplayFast.packedGroup 6 0x3e9c0038229205a06cc13687292076024c82180ff0ac20e8c0fd810d204e05fc007409380223e9c0288007030640143aa80290e72024a136c0111f4e4dac07e422980da0144017820b045206b403086790d0223343768f0f19b60bdc13c83130b861d5207ed03301fa41120fac505196a1c920f8c201035600bc39281d70d9a1a0207ec31901fa15940fa41b183e200bc95d40fd83620c6412c904700223e9c12990310afa095c99690370daa4b849ed867901fa40ec209878c81fb00447d393f500c200c407e903907523cba0d8c0111f4e082418c401184da0044823835504fe40bc8228207036240ec2b38011208e167c815825f04ca40c481b932d248a21da1aad04506aa5aa48194355802207d2136c01104d90c76b5290268127009c1a68355012640e20d8c011208e096481990450b3e40ac131825f04ca40bc8189037040e06c418e856103de4b9437596a910ed0c762cf902b0022411c132903702ea097c818806d04b240cc8228263205e081c02a96af207e176c43b86eb0dce4b943aa86a90806101c157903d2086409c1aa8e508023411400380110aca158c817903b04b640c481f96ad0812175418e902d008206cc0138345069a0d5481c967d20790c7682280110ac640ec81f85d508125ab42b2902f04b640c42cf902b075a410428584270e7e1bb412a9033041a0bde114827a802340fc17b9041002240ec82285cb2066167c81583af207243342d0904285ef0c744458011207641142ea96ad0826015c2cf902b26ee1cf436e931b073a11b4239902705ee50e218ec011207641142e590330b7e025612a8582812758a481e4011a08a001c00880932066081c106902f205a01040d98027069a0d64b20409380220954b42902e802300448178ed3002240bc2cf902b04c240dc0ba832f207e102482285d704d216fc81f85e90ffe1ff49514011a08a167c8158011012605d481b90f70db10046822859f2056004481996af0bae025443b90372d165a2204ac055000e1bac37392e51cde07bc979903d035240b41aa8041004d0046129903104ae4cb481b86d527b6004415780fd204d004699686d527b6001c04a801106390e7e003810685ef40ac0bb8171208640a4b5184f884e710143d840ff84aa09cc71e8e3b20660bdc1d3846d091a121c8138f2f027e19e496f81fd0556098407f817f206d0bdeb568345069a0d5481c903d0806096c1319031208e1764b3e4273875211fc81c9639006240f48228255206608442ed87c2843b0814b5780070cfa4b949fa81011e5e0aac0824135a04e05fc75e40fd800e041c082848d0556410c976809500230b940a09028801b1b1433e96b4800f008c003903b2d72004417b902f000e40ec10e90270afa03f4823856b001a40dc12b813481fb004417b902f043a409c055826504be40dc818817f055e3dea008c57d000e40ec10e902708e641042368011208603f40b98f59205503f617b902f000e40ec07e903704ae097413290332062411c03681b10ad65a3c3cc40fd800e40ec10e902705ee40bc15782732d3608748138053263e4b9498d82f7205e001c07e903a85ef0bdc10e902704c240dc0bf96aa85ef0044821825b206201b412a90332d5e08748138261206e05fc05580211efa1ad2008c007207602ac10e902705ee247497c8011205e0604029857d2d0d0bde008902f05560874813818100425aac0fe4011802240cc003903b05ee411c2b580072076087481380ab04a6095c8189037055e0f0448e42f7802209fe12c903284e7008c037931c802308748138181000e40ec23a805301565abc1398fa70b3e40ac008904704fe1724a1c81170e4e1ee4820427f80da097c8184011ad5e08748138181000e40ec23a856b2d1e0042139d6af043a409c0c08007207611d4102969b002339cc008839e83eb09648234135ad7a40ca07eca7503e9030606080c30ae9001e17b8fa701fa1584003821d204e04d481782af206e09cc04680f504ba095c8189033036208140f792e10cf24fd2139c21d204e001c09a902f055e40dc17b8fa704e603f42b0825704ba40cc81896af040a4cfa09ac2f71f4e09cc07e8007043a409c029857b04aa096c8239045206640c413085d72d5e084481b817f026a3d6c18886ed04fd0bde07e8561000e0874813859f205605cc17b9037055e4c3c81742f7843a409c2cf902b02e609cc81f90452d5a099412b8261208e40ccb44902e84e740fc201968c81fb40fc01183a7043a409c07e904308fe09cc7d38f2f05ee05fc81b825720663e9cb5690452cba176c10886810dda4d4cb3742f780460e9c07e904308fe08741398fa71e5e11b481380ab1e325a32139c023074e03f4821847f208211b410e90270156167c1d5840f2056411481c81730a163e7c07d90470d5a096436e90330852435a07ed6ad00460e9c222846d043a409c02980ab09ce060420380fd1f4e167c1d6840f2056411482084930a3e1724ae887850a0e18bc445859110f503f601183a708da087481380ab01fa03ec17b85c881fb001c155821d204e045481a902b01fa40bc1578f25206d03f601081fc800f087407e923f0cfe09cc7d38007205e0954819813f1e5e0ea42b99038827f5abcb2e9044800f09cc7d380fd247e19fc35592b30202001c819808f027d09ce07e86ad0dba167c1d583ad2056) (ReplayFast.packedGroup 6 0x78a848c2ff05f627726ecc7b71bb133a624f8ce8a0f711c475e45a987b616a2742d2bf1d0a4fba283c50722b614148af45078a0e457a82bc1cd039e2d42826d1ff2c3e46d2825cc25093e305a45ac573116a03644805047a0ae001a822cd99095637827f6c5b91fda579493c504386d252543344395872a4a4a820c44101c940fe8d286111d5540a61a69028a07b106c2f0503b895249ea81cc4b901d140ce296856e9f6b045c7da4feda066155a4dacfed136a28cc0688c16a06f184c308903582060312819ce9303b6157a818d5e5291935964cb859d143126ae24289aa85db028417649ab8c6e4ae44d5494782f605e488f456b8ad6251c06c88f6982b10f476f495392a6359406980d11829254e4a988b701b2240a817d0992c0243ca816c613128940ae309829d291934de2568d36a0530aec24a50279a420c0461d4a05a5fa0bec1848a04a047097c2c044778c4610d4274863d2af211da643c625190d1f1e30e87c6a02f18ac650500586023132801c6231b3902660b880988d6b0a7435a4feb814e4dda7f4c61d29cd3f96050965c9b37150c6cd41e58a8607925c3c4c3170d1a2e0bd868a9e9b08147a64fa7880a2c3a0f0c23b03c13e7e113904c87ef16cc1fb4f93812e591a7c7c2872c5d3df601590909d6f12e475b4f7b8c764df27b0c5b52b993d6e0af86e29e6b05543734f2f887a599a792c6030c1617442c2924d04ca017a78cc29d2b7d0c5605283149e2f044c7f24f0f853653f21abc34d06ae11a2769c1df03c606d47c94ec180964a0a04cc0991fd53af60bc9654826b090409a4eaf89b61482739c22d2cad3946017820f0e4938f607180e10a7938ee1b484a91d813816a068642999b16d470b4311862233326e3c4d11b4b16eca6d480f8a4a14c440742b38c520aca6c0d38526812fce3168bf304c64c0a6bec3bb1aef20ec1dc4d6d88da13ea6b1c537242e4c0a66dc1930956143a667c1f9038533361498f70996b50d41784c099e6a18fa5ebc0c72ad12e8629b8eaa891f0e8c319843d091d2e3e2dd92c2970b129cad14b7b9bf237fc2e08dfc96e3456488e811520352c4631984948f3f1e7c0824ac786fe4cf253acd6f095a2592507c4df08c51e363c68ba12095282e24a80b322fd274607b82b692c7098417749498b26554a4a2d2b9059d24ce8a49103022a3fea48ec27523a121ee18088d490ef0bec5b8468f806e0db4347807890db035c5c7482d894655fa402c13f0b011ffe25193408ffb1204b1e47c385f62b123dccac714fd0d7e071845f06bd1ec621686231ec11dde20287768d4b1a9426e84fc8f47184c14e829b24f24cf2372c0d101ae282a2bac5750a82499c372479986fe56aa3cac30b060a2dea3c6c071174243d4119910a8e7f431c39f80d301b223f239fc94d01a2303a394c3d707f10ece1e783b285db0bb4196400d801a584a382c04b008e05b2373c0b502751b8e02280848db316d483d46d79d26156a36ac41b0bb91b4e3bd86f12556152a366c6cd2382466c10090248d9b3fa4801820f22d91ad6a4d8f01063e02ec12d82d48d5716d49fd466986d215221c5c38b26bd172e29b926c8b8f073c58845a19b7e171c2d045c9a3c2471c176913c8b8f30b43128c89060e2e74180830905f6343c5218ccf063e067474545a1985a18846e286251912188c6ce8dcb1622171c2e48d731f22031c2d093f71b81168629b85a08b9312b44b345c7962216743108dc50c4a32243118d9d0bda190c3da877b0e8a3ddc6e085370b4235cc2d380d712cd169e2f784508b4353c4a39459f87464c0a2bec5bb04a115e612d943e8aeb008c00f80e48ae715cc06980d713b515ce51780d1182515ae2b58a2701a230222b5c0d301ae2742243cd7d090e12b42578d628a3f36046bb44879afa36946be84ab1ad910a62748db6873f0e7c4b88953093a258a207c2992bc10f0680b83c12102047c7e943c18232044c7e0439f873e55f44a4439f895225121acc933126e12a44a04355a25a408c08890e4863b162c29287a286330df46f243138b72157217bc6050c0e3a7a156c13705ea08ec0b3427f86062e5a136c49f290908a617e8bd6843b194470b413f8c2618141664135808e021c912939481ff02d4b0c40fd814a4c7a049c0a71999004623a90da801f06cc78b4007800e40fc007902f01fa00447d3821d204e05fc0c08173206e410c815825d04ca40c482385d9012603fc79786690a2a0ab2049c093207600447d380fd001e40bc1028007043a409c0bf903704ca411c81f85d904ba40c409a96af027e19e434092e10dda4cb413d94bf0ac2089c8169297074d087609a839e827f00447d3813f01f904d609a9037012640ec13285a6826b001c049903b02fe060c18e4007843a40c400380fd001e40bc0088fa7040a5abc0288135263e097c82382290ac23812114c00f205e15e4445421d800e03f40088fa72d5e0144036931f026b00447d380fd001e40bc102903f0cfa04d481c809320760ea410e413580621c92003d03f01fa003c81796af00223e9c1028007045204d481b840904ca411a114c229012640ec23f969d207d001e049903b000e041c2468229ad22410a07fc2ab000e03d4b534093a07e03f4007902f00223e9c10296af080a5a6c3c6400f84c6411c07e903f0bb2102412d903100da098481b96af0022))) (q (ReplayFast.packedGroup 6 0x5aac93c80c30efa5862b5ccfdb0cb6553cb518520ad5718d40fc91472c8f09941664a95952a164454c4bab8b2a2eaa9fbc0252d5543962ad855f0c224fda58cd6b916321644b238b149633439458c56b98b3a16546ea84a91b155a9eb538ad8ad6716e481856b19196164446756a78b222b52a5fd4bf2d125a9cb4494bf2d495abe27292c2ad5b02cc16a4c4394b20c2462147c38f862a62b55c023003e4a5c2dc9696ad4f16742ca8df6ad4b2cb42c88b34ab8f2a64adec309134952fe2e785372d4a0e0c2ad83cd0b9e5a94afd86530a6e0e0c2ad8d630c6a186c1da83a12b7a1604abe8615053a52faadec5cf2d4a0e0c1da83a10a6e156cafd85b90cb6194cb44863503f256f400d8047009652fcae3946f2d4d571e30a95c6918725842ce88c2ad4b173cb52838700ce173c30d96890a6e358cb52838706ea121490a863b09961a4c0fd86352d531604abec63504ca42b4a1f5215a42a167456dcadb2af95a9eb0c859d14095a962e78d630a6e18ec2ad84cb079a0eea6b1c6350746358aaa8d5510ab55a8e1d48d62a97f186c2ab86530cb652fa9a0c2992c3129ce55c82fd14e50e3e00d838f26820dec30d85570c22182c30294bead3b0384a86569bac723ca2b4bd2791d26155ab48c3a71e515a3e568830115215a365d68307188d5a2e08182d4ad13178c2e7568797d20be45ea568584aa092ab3ac1fb0b01178e2d885e2acdf0c244d056678c6e10f4adf53418abe15646b3c38f1d2525763289340929b25746b384a712992576256849f12b9599617c830117b10ede1e683b6a4cf499cad9565d89724552b2bc3732b6159562da82830bd5591e2548af48b9f173caf85641975a0bf466c55f1abe22c942ca8de6abe316342cd8b2cabc35784b0c42e985d2019c1dd45cf987657c42e75619ac320bec1838a6cac332a1417e8a68abe30a14af84ac99592584e17d8a9cac1f0bec61f457985320c7c2688578ac130a6418f8579a9363c04a1a8578abc3166cab255d18c6a07ec16655cd86122a72ae3c77d09a24862adfc61d0c2e1954232559d870a56741dd55bd8c3a483cae155a3870a0eec01f846aab3b00fc233558386c2495aabecaed09462bc2a8dc6570bd5173e61d85cf2a3555e61808a8caad32a74aa9c30115b9546e0fd8c3b0c760b8c40285e8aa130e8c25e8f289c7b13843088e3d08c953f688b811520290b3e14c82cea18f092c863824ca9d70c0454e54e782060392a6dd66508c953062d985e2a97f3b042344a7594ea127c25389549d1b140474654bba976369c2578964a977128ca5d549586e6009a61dcc3b0b2e166c59a548d934a0bfc5625439a872368c253896ea87312bc25189609f6f040c7db542b987e50a617d8cd2996b32d416a48058c6a095c12c8804859f0b3c178540d85320bc4b1e82d4a81307e4af44c3b987637b287bc0e121ed30ee2ce8b2494a329441848c3a9e333c64ae353fb94a216744cf53f78cb6118a221c44326dd43ce87991f0a7b70c2462653d3818e54329c6c3212a654e161b08c15896e30529bed32f04ae3aa29bdc08109c605aa0b6c4e302d94dde21a8764a6d750d416a52ed886a4bb29afcccd09a136062518d80a1d710f49b74fddac1e3f748a2811921d53f76b078fdca6af48f4a0453538fde546a3c3c7910f0d4d0680881e4859f58f41674d8189d2360299fc19329d94c765c78d9a900f14943138806a62f0afc085530f8be619a27d0c5bb135d15261b48e3b0bda17bc7d08548a5fb53549e9478b895a1e2a976c1cf0b1e4c5a0b6c08107fe05b41de9508a4bf007c1eb51bf8b760204127514d8ce659d42ef4ecba8561d82507c3bf1d951e2ea6a94288d1b05540cf4377acfe009c9078377141d08c67ad815f01ca03a405c86fc806b00d411881ad00ee1a343c5514783f25672856d5bd020d3d9e7b3945ca13f0d1c1b650658946497a784d197203e08048df467783fe38520c1d23f1e1103d607a81830ced410e25680d320853efe8568fbf0402427a7f3c0f722353f3625092569f5b3f3c0ff8fcc8f1b3eb483281190f193f7e7ef91471fce08048a652eba5c219e4b0b52d5880a0e62951c59125454b062dc8e16a57703dc87852a38c424a8a955c5c118994a8e2e08c08a54313a4422457d810215f2386c5b929d50cc63868330a52702349f34675893e19d2941c4cb22a949b622f95629d43149475052458b821772407c52f101d489624f9256937f082c7ff4585937e0c245a6457f8c2618242c282630afd485e1bf9462a413030ca9e51a589c211aa2d4c5c10b52177274fc6050c0e131c74f517f81a65392828c61d29be116c7604b978a7606cc2ac4b8dab062e5c24f8b8c973f12a45a04a3194622e7a7c4d0511f11415671c932909b60c6a828d055029e05148285179a89630da8b6c4d9088d458617d8b60a2b7458428592088e230f8401b834704e61c441b75159881e0bbc0a0491d8b3a2472209c41307393ede31b84951f6e183430a8486a25b0efca714d5195d2356c2cc8d5084d709ac13a8bb4990f188c643510b8986136423550f7a41e11a2243d42f22f10e7e243839ea1eb1704598482d8c4620b2879d1fb0bb2473a872c4a915f103061d080c1004d435e1c181e2a19b33cc1808c1295b7127c2548b0084e32ccc53f827115b5169e3a285a69e73188479c50c7808e) (q (ReplayFast.packedGroup 6 0x29f2247c109161a11049c142f78972123a0a6c499134a2a544d28c4d145e126431d8ef9286e14dc7e682f7061654b42ce8a8b151229a49af85b9151a4a6c24f8361244a2a3c3a483bf0e26503c0a683e685ef186c26184d91d664a5417b95a32ca1269624c8309188626942c8859d1341310e1848a2f0932571c26184d92b4633a462193faab8f0c2424c8ce927f654b42ce94f4aa5b12646b1935f0b725a22674c5972ca5310e261861d1d6614dc94a82f72ca129466db84351b95233e11081c28b2b25fc2ca88ce949333a46b584ad12c128be24c8a2f0b3a29445248c43152a582caf04c43ab8e2926517859d0b2259bc5288a492c165772528ca512a5a28ba528c49918860c24517859709322944b52935f24295a9624c93fa94a31254517859d06120c1c4c986250c821ed43a28a49138616e494d899926be0d8492b899a949328bc2cb9420945f12645288a2f1492358cb058a949493294451784991ac60c24b0589a4945f12645178c1314a2358c62185b925364d7c1b096a4945f294424c84951ac60c245178a4913e612a431286410f6a1d1462185b925364d7c1b0925714755a9633a8c20ad470c244cc549f8612527ab4ed663185957761848307138526b618495dd135953d618489a8934b26942ca8a5895631254a7a8ab0ad131264b448c2118262a54a198674ad131264a1155bd861227ca621ca95188616442ce966e9887126454a8c430b2a56f2ae3c4990c763be2528c49914a2166cae34a299452113a898d1311a015a1618289ecab1b188c3128c84a9eb165464c4bd989b22f62a1dc5832b1a53d29afc3a30a6e50ec2cf513186023082829c65126bd3ebe25c8eb499530e0caa4446b870a012c2354c9385f60c0465448dd8c4a18846494499acaa2372249c49307521262595cb2b20a63ebc89855f18b621384b018383071e1844b4e8e9291bb178c46e95f09eeb10bc7ba524da49a0ed2afecd87095a25ea6c7cd8f095a260a494ccef095a24a2465c4ad119553a6a74898f060e2642a74c30929d157864c894e9861629a25cbc30b16e5237624a94f711ba4c4c7468b96a62713845ec4ef589a22d72332c6651de92d4e5a982fd05f62ce25a9cb53060e2eea5ecc633074612e421e8a0b2b1d2e5ea7b84d111ba57f4af04b698ff2301246ec5e329ee2da45cb849b0b7a126c31d8f29074623741818920972f53dc5b484950c760b7c9be968903ca49f25c6cc910952320a5b4d4f709a212545b485b129d2552c1b0838703ba2e5c2cf8bd9171a3e7e17e830717c52f6664386410f6a1d14a9093ab24ae36725b4d68529ed2d1e5b48bd905fa2d1a5aecb5d1f3e4c4c59e568996ba3e7cb0c859b168d5a1626895e0a9ef53dcb22cb510612270aa7bc30729ed167e319859eabbb0c1ca5c55a193762e42a92c2df1d512f7e5a683072c892d365a682fd17bd43ae30e90eaa97f37042748daaa0c70efc10a807520c5358e2c28d630616276a4cbca870612265a537c30b060a29ba5b4c2fb060e2da2a36c19d09a1518e53c83071525267e5498309133d3d9605a8f6486f30de4a31543f84b65a12694cd29152950c657c85951b152dbe2688b5d1f3e2dbc59e542f808e012c0b7516d804e3a4ca174b6f86060be4536859d16dd2a56a928a949f9b26442ce89da9a530c04b53859d0b2a34a26bdc30914b1358e18385849897035c2569340984716e4aee4b9196920bf41858bdb09a2275a4ddc30705f60c245b584d113752bfe6118d7b095e2542462c30705f616142688b6e8b9f154c1dd44958b9e52fc24a8eb30706130c461d2fb07751a4e9d588c51f9a2bfa24ad689092a16742ca8df7092a1674b4485cf22da194c2dc8c510b3a5a24349830717211a4e2e796891ac61a4c0e288c318964d0406b830711c91a4eb4485cf1ac614dc30d954f0b960dd424295c30d2607e493c80c30efa0bec670516dad1212542ce8c510b9e3f6c29b8557009e5a2424a859d297e186c1ba8d6326060bec66086512b8651b4961949b018645b2981cc4b1186262c06b9302a68319043da87450de250c415453038c821ed43a2855706c2115224ad689092a5a9257ccaf50b222be2792c48503ba07e4349c5370c6a186cb544495a97e173ca1f84950aaa0f34ad085b91cd64a5c3298693088e3c42349c5cf092a16e49a04495a87e173c29b86352d124a6c0278375090a3c94818869309362b241d1844502061252564c8c315da129c46048c3893e12b446146938c6a50fc2e7929b009e186c1ba84850a6e5a2431d96a305c63c9481883cd286e2b2434983d50752017c15e93029593570c061949b159155f654582fb15713c9694d804f0a6e18d430d81dd172e451c9818f25074655f2b51c5cf25360dd4a1f804f090a18d41e685372d12186cb5592792d46126c17595c32d7e537c05f83c11182127c46156a3a87e173c94d804f2d5649e41e682eb0b9e4a6cb5183750a6e18d4a5f861b2b86537c05f8e2f0782234ab51c5cf06ea18d4b5d96a30d255aee2e785370c6a186cae194df017e3f8446956aba5360dd402784850a6e5aaaa1fc5cf0a6e18d4a5f861b0c763f6caa795930ca65aec17185cb06ea1214b5f96b9066a42b4a1f825b1e025862b5fc5370c6a186c1d1848703f24c0ab5ec0b92ac55aee2e7954f1fb6194c29b95930c36172c1ba95c3090a) (ReplayFast.packedGroup 6 0x3dc08590ec830f03d40a686250c7a1ecc37c87b5030e0c0448b8beb03ca1fc25f5c63d0f7616d41418b7da91657fa59dc10b1d1d2846312814d0c7a1ed448b87910c76132c21b88f325fa0ffc73988f0922f359460344378c760b846604187829a189431e87b50ef64aa41b08437030e0ffa3f8ca1106222cecac08a84830f16d40c3443781ea0c04270863b05c20ffc5348c25120a03dc7488ccc81eb0534312863d0f6a1dec31d82e101ea284c7c38437122e03a43f889c911de2f9c56ac0d321a1245e0a686250c7a1ed43bd826d14263e1c2da8fcd034e1fc44e488ef17da062cb2e4437829a189431e87b501ea17143a2877b1f0e245c21b8925939223bc8bf8be6922f0534312863d0f6a1dec954836104da16d40c3862501ea17140a6863d0f6a1dec7c387f1122e2fb46c08bea8fe30c24a4340f5829a189431e87b50ef609b407a863b05c23494312863d0f6a1dec13687910a4e3e1c95481c506c20a7c24587af897a0b6c7a8901089174aa41b085270c4a4ef421c818f17da2f9471d8be688732b3497e8aca84db2df47c394a72cf6073459e40f58b6a0534312863d0f661be407a826d19f62fbc493839701ee0a3410e848b056909b62da814d0c7a1ed43c887450ef63e1c9548e7306c2061c21b8be917ca09b45f34437839e0a9c56694e5159d061e70d860d109103d60a680f5124623bc4938925030e22fa07ac14d0c760b8407a837a872f34a467d40f58c760b840a684e114d203d42b08fe719f6189431e87b30f6a1e443bd8e871f0e4aa401d8bf9071f149c37c8625051a3a5c0c79631071e2b3a07ac14d01ea2b5467e8d1d17e2344c0c3c1cf105903d60a686250c7a1ef43a5852d17f20a3421b818724b6144407a8d250c4a18f43de86b1072e1ebc0518126886f2b440c78d10830f18940a68191030e34941cbc7b50ef63e1c954803b0f223a1c3dd871b0a5a1ecc0e794b703921fc45678439086e0e5c9684c6998d231ac95f85c11d0a1eec109867324a6092a80bc305060227127e6ce1b096e3d4252bc30514ad22d606393f88ae722d42b98950943328641848bf49e8b17448fd4d0b925a51546854bcf85262f3a683c14d0c4a18f43da8745124e2fbc06b927b1a0d3cce2e086d49deb189431e87b50ef61384a8b8ec586c20c049548c3e9427284c5f74ebf83224a92739d57f0a4e3b146d7c1c506c20a7a6b2c791029a55fc2938ec529aa07141b08bfb053e0794b434d2999da1fe45f74bab975633ca660c10b170928565f88309142923f618088fd186249946134cbd8a5a52da47bc4c3109210fc1ea830123d623c41df88f6941b130c424843f07aa0c048f58bfb077e30622e2cbe9061228321cbc52d0b8a0e5c2b64c3ba41e088497b4c1b89c238325efcef51361201612a88048a9312a42a44b6f89c64c725aac623202d11de251847695eb025c7394777813e1dda22dc45b2d792af629f914688bb19549d443798a720de20b0c16108ba03a255dc01b25961954328803d007e51ba1afc45906bd2ac6201967c952b1944a0941f5814607d2156c4df1d7d0a8615082ac951f0294b50409382ee024a0d8c201036125364a68dae94df03dc5148c2094d32c349a94a2997f64cfc60d4a1185f223b24d2c3ff24f924661838b5487ff07945ae429fa37e0a7c1ff491791962724477818b17d9232e182939313a51e567a28c4c8ecf1e5450846938b6e15622cac595093e12b448c4595922e129c65e45918b6a386a299c04d07211266088912a871f10e4299437b899647e20a6c49918761d9caf285b90d26053454a837b0b222ac43129431071e16522c8ca95092a16442ce8aad0c4a2bd4b58838f81ae12b49a08f3311950dee1c184e106f60e3c87b8026919726945589431119616524d2c4950b22167455696b115ea232e31284ad27f11a4e61d87670b7214dc818814d0d2604dca5e4693893212543b38c3b26be582c31d86930b720534465921525360d844d2958d1452304c17d8cc0934b18ec24a8c3b0d261d9c9af85b9029a232ca1b929b06c2582c2ce957d14d20bec5618abf156e2aec4d28abc94d32a346268a9115122a3c4d2c3bf0ed11d9e3498c3b0932125431d814d14d2269454a83070ecd29a6b0c859d17bd269626888cb9a020b7c5344767934a16442ce8a7a8d2730ec24c876714de16e46948ecd253614dc9af83610d2643349818c508d271254643859d119619043da87450d262bf2537c4992a5216744c7d5992a551d9e24a8c3b09321d9c2dc8d292c164d7c94d898f219a5634a1c836114534a24514498f9876125431d82e10ece1674b4794372c164d7c56d84cb131e106c8f8498f95120c04565476789322dbc3b3859d14de263c1818d6497a7196c329861729be48225a0ce4b16820bf45e94e4b860e458261dc4991875240649683011201340626185bc99d3130c2478b84918b1344462416d86c205b25a6d4d90b5d23164628b4c995b13445a34ca7994e32b45fa4ca785f24b9a57cc927060223ea564cd11060230ba368d665194e0bec5f745338df203dc15b81ab03de1b443318533086e19ba465c59d0b221264564950911962be2621c92d170a34025d5cbab17e922064468e8711012eae3fc8d0094d31374a1b819d265e29a47ed85cb1e06392c0b580b501d529a6af1942f145f090404349a59756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122e18089d68873032c4d880f5019609b40a686250c7a1eec38d84390c4a18f43dd871b0f6a1d144cb8949142a03a431d82e126be43442e286e5124910e64cb89492c16285221bc5371fd10c4626c84c3296a123c62140f581ea4fa4065c0cb07fe0c4220ec30310f50ffe1808904871f236418388ee862324c4065c0cb07fe0e3c136814d0c4a18f43dd86730e3653ac13a89490bbe16fc180814d0c4a18f43d9874f0df2311c9af8c17184a0c4407b8be31d620e4c2bf943a87ff122c065c38f01ea053431d82e101960a24aaa83ff083a2cf413791d0883b0e3c0658a8707ff18941838b7528aa2de2065cbf901ea09b4065838f029a189431e87bb0e360ffc56e8949083a4d7c695441d8c4a18f43dd871b129210dc2dc8fdb038a0bec625841d194510de67787f919f9107630d8c2281970e3c21c85a9029a03d41368bdf0196189431e87bd0e961eec339871b083a09d44a495050bbe16fc21b945b10e630c420d8bfe886f18ec2658437145250dc60f441d9522064ca76945b1511032e0a186250c7a1ef43a587b50ebe304c6198821103e064c66d82f90a22101c6149541251613ac1b080cb108e300420e92d32a7516a621c838f04da03d40a686250c7a1eec38d8bf5150e25242d4935f17e116a631d84cb086e2fa221cc30108720e3c136814d0c4a18f43dd871b0f6a1d1456e89490b524d7c6778d131ee634222d4c63b05c20dea21cc0f5071e0c041ffc6251a1633ca1c7c0f50c760b841c783ff087216a413a88990512130c8e74899829a189431e826d071e10e42d483010f761c6c4a487f3ac16311a2d4c38f091703d41808c50887353ac1c743ff871e09b40a686250c7a1ef43a587b30e9e1eec38d83ff17be10e44a485a906021384a5a960b11fa28a221ccbdf0602306c7a743ff84da03d41ff8bde871f2fe413684e10c760b841c78307087252d46748b76887303d41368439029a189431e87bb0e362b744a4848b2c16324a2d4c389108d122e60d826c88732fd41838b7f07ff16e410e8ca6871f0e3c136814d0c4a18f43dd871b07fe25245ef85b9087257ec5f8443997be16e40a686250c7a1eec38d83ff1292306cafd8c9287ff2a1c5ef82fb18362ad21c7c0f517ea329c13680f5060e306c5bf426da7ca09b4aae814d0c4a18f43da826d0f220c041c783ff1ce605343128c1725fa30121c7c26d029a189431e87b50ef64aa41b0838f0c760b84245843911ed122e0a686250c7a1ed43c88e7307fd10e60a686250c7a18ec170838f04da1ed43bd92a906c230546748a0c84db0e3c07a814d0c4a18f43dd871b04da348456989491a3a2844493863b05c22f646748cfa84db03d40a686250c7a1ed43bd826d091622fa136c14d071e189431e87b50ef64aa41b08f87038a149c26e87910c760b84136829f0872073c5f294d517ce545c6748be88873189431e87b50ef64aa41b08527150e10e474b8397885621221c7c63b029a0b8407a838f0b52189431e87b50ef60e5c24587f186022faa1cbc63b029a0b8407a838f0b52069c312863d0f6a1dec1cb87f1060226923f8c0e9034e286450987f30a4e4f84a0f818b17ce034c8494397829a03d41c783970c760b840d383011196597448b45a9834e22648ab4397834e18ec312863d0f6a1dec1708a13132e149c9f087f30316455425c87f10b890e3e07a838f072e0534312863d0f6a1e442d4814d06022f7c4808af911f239cca82841b11e116a618088bc872f0e5c1c7863b01ea053431282e106022f7c2d4892d2a0a30fc31e87b50f2239cc5fe8a6988363012496c14d0c4a18f43da8791219a409c97e8e73180116a618086250c7a1ef43a584e11dea29a45658a6f22350e5e1c780f5029a189431e87bd0e961ed43c8814d06022f7cb478a991526064c73994ed15110e3e07a814d0c4a18f43da877b071e0e5c245c927125a507c4774397829a03d42d4814d0c4a18f43da877b04da1e441cb8a111ce6122a508cd0719d90e5e0a680f5071e189431e87b50ef62eac1cb941f142116a6312863d0f6a1dec1c7863b05c216a2565c37d108d1fce68b8d11283e2fb22d4c4e123f212e4534911b01ee44c467d941f17d10e3e312863d0f6a1dec13687bb0ce61e443d988bf15b21fcc5698a870a4e3e1c9548e7303a6122c56585a9071d302ea05939696770c0418289909147228c18488ee81eb178c07a49c781c6038474948f389c232a47f683832bca076c87b41f1844e552caef81fd0a8647e4aa49181236a0ebc80c81f123e91ebe18093c485b70c244dc4187860e238207ac187187e0c0407a418781ea053431d82e1030e1ebc479863b0c4a0c0459d8305138e4e5c32892fd139612f416d8c5696770b840d389a59196455a479c14d0c4a18f43da877b25520d8460a8301034e232cb2e47af934a03d459d8301030e18ec17087af029a189431e87b50f2239cc4798c6b17f923ce47992fd11e12ff660592fd17f931ae0a686250c7a1ed43bd87911ce64aa43de874b03261444a038c0507b606948a84b3b830e0534312863d0f6a1dec95483612779061e07a818718d6189418083051676273c07b889c967718ec1708cc1029a0c144e393971676194497e8c57139533060d388cb250531ae30e8301122e13644e394f31361245e31d82e1034e245c5f5c3051139245e4658cc30fe3) (ReplayFast.packedGroup 6 0x5984383894894272b1455f8ac315823ccc55b4a11885e10b451a47378e6e4992506c25513d7098483a449d95b62c6c583849d15f5279e1378c0893c3471c868911b236a406470191e0894f3684253896c925f24bca3749bf8e920efc96349b1a6163f524d2d0472139265e1a8935891332264178492f8092249a496c62525f906260c4892d0326292a496c92f0312286a495c97b1b824a2c6c34929928625542a4897291d7190458c863e831b063445b48bd91d622f47e44927810e51ba492d5611bbd24866cb93f11b2524763db8dda8313062c0c48d189233162c4c4418d92e206344974917a75e3702479c8f30851241e2568972920317046f348fd879e0ec247cd045131923de80c9157022a446a479c8f311ee162ca5f48f79b8a13a46d848f39bae162c6e848f1976a0bf466f4767aa6218fa2bfc48905a1125e32a865300be59a43b343a5874a15fa0f3c17102e6125c0f384f28933438c24c90209147228c7d448efa64208048a548eba05e046c08a908691b307ac4584443a38a110c01348cb9f7607fc7de48bfa252044487048bdac023f62323d3610c8d228e7c4820116552266b1e82ca90f714dc78886530aad205e8d881192205205640a85650ace47a240ad1ab0ac646da3fcc25504c20d023f8c7f1201e3fcc10291768fe3468c4df91688f5f465c8ed820b203d1d9e20083d28dcf0954130833c80bb028413c86eb0cfa4b9402e44299bbe10a46e546e5a602499236fd1e9236e159c8ff45c596f63d1229ec34304ae0cfa247cf150a7a570a245c6210a3d10fe71e94f083eb101c0fa441f8be6114a20ec4a90a210e3e987961c8623106c36a94ed108a1784b198177259905b693d93ab018e05b2182c5271e7a36bc7c342dd9d0e1b7c73b427f81464f9a136c14b2a7503f633380fc81eb107c9e340cb8dce0bd204ac0f5019603d404a84ad05ba09b46788305145909b616e826d012a12bc07a827f062230541b084d917b252d452b8f6d060a293a188d3db148d09fe07a8d1517b2136460a8d27296a0d8413f42dd81ea02542568c1104da025425780f5189a0c0404a849b09c210f4231836101ea34545ec94b51a4e09fe7b68d1e84db025425380f5200a33fa07ac27f01ea09b213fc0f5012a12b413f82dd18c20c144f242dd84fe025425784a701ea0e3c20e82dd072e0c4220ecc6318ca0e5e26c94b4871f09fc04a84af01ea053463682dd062230541b08bd92a623cf4b424311860a27aa16ec4a7060a279a13fc095029a03d425384ad03e209fa149c361018e469213fcc6318c24c4c9de953106c20e0c79e8c6681eb0a4c04a84ad04fe03d4903427f84fe0a4e07a841d071d09fe07a8095094e12bc14982dd04fe1364a5a809501ea129c16e830106062d0a13fc27f07064ef41828303136d0b761498095095e129c07a82dd09b252d418842dd8ff213843b342938c4a05341cb863f0f6a1dec247843f012a126c24784a7072e122c0a1863b05ba2e1c149448f81ea2f7a1cbc095095e129c07a814d2a16189431f87b50ef60c4460a8361255249f2188cbe9060e2dda14bc8a7093e22a207ac311052e03d2188c297012a12b49cb8311012a129c14b8397091e16a62dc8ecc891f18940a6863f0f6a1dec2458c1506c24aa43d7448b8602330a1cbc311012a129c14b839709b252d42e24397862202542538297029a18942e285a914250c4604a84af27ba0a5e14b890506020c4214bc09506220a5c2569594852f0254188849b09c20a5c1cb83831d66212407186112c4a07641894397a96a122a14bc4e1012a129c312814d062218fc3da877b0c760b740a1849b0dca2e1c21f82938c4a05341808297183a0a4c1cb443f9d8a305214bc625029a18fc3da875f091e0c0460e8bfb102a205c29383971e7a488c2fb8297052a0d8401d83651092199c21f8c190d720f541df921d1e364452372c4af0c4a18fc3da877b0936122c21e846306c20c049548c2e89170c04a9343119262025425686e52b821b9404a84af094e18ec16e8625029a138424587f910f618fc3dd871b296a0c44567448b8dca2264312814d09161fc244cc28d179d21ee5c3861d20220c9c40fc3d300bd1fc63728095095e3292372c095095e12b4312814d0c7619443f886e517ce2484675863f0f761c6ca018ced0c364d7c8088929129233ca372c7f10ca2025425784a70c760b74312814d0c3a1384372863f0f761c6c3fc9011062352d4b058311129233f23fcd4b519f11b96312814d0dca18945f694031a211fc604a84ad159a025425784a70c4a05342708ad1150e2b3c14694b509151b96245828d17de2fa42d4d3851e79122e69283978c7e1ed42938f3d0f560d841cb40cba00a24aa04ac095189a0c040654439860e3132065cd2f012b0254065826d920e0c0447540cb81960254a8789191779032e13680cb012a405a136c0cb012a27845de40cb812a032c0f8c3011799032e04a8bbd029a07c40658c670b72190c3da826d18c2035c2d39341038a3f6c634426d977a0bec60d8c5483e3025431d82e1029a032c63388f3177a318432180d70f6a169c9a081c503e1032e5508bbd0a4e073c9a54095812a032c07ac7f11145025606589b1087203d4065826d029a16e4312863d0f7619cc38d863b05c22cec13a8949060a177c2df848b253647e448e83a90129)) (q (ReplayFast.packedGroup 6 0x22cc2c28095193e0ca40a1814d0c861ed43dd87bd0e8a19cc3a58c9119062f3463d8831105e32247b98310838f161430d84dd038e0dae038922d16b503f61c383752a7101c6038809506d6115407e85b90b5a0534312863f0f7619cc2e98fdb0add01c62c2836b0b72194470b87930b0a03f422a836b012a053431285b900e2553c3f982690496084c5988f3916591fce31f87bb0ce6178460483e90b822cb21f4cb1708362b9a038c14d0c7e1ed439883610fe601c41f48aeb08360f9c58b83bf16150fa61f48aea8fe70d842e9814d0b72093c128822104d2302493c838706ea3f6c09b95391242234c19b84ad116a059a3c9c0fd06d602542d6c6ab166915beb098a128a3b147417d830716ce26ec5b68f3316bd1476626822913b63ccc5c844558b0a186c26e81c706d703f4ac841c78b7227a432e40fd838e161407e87f306d610ce4f492c08863138418989c726a10dae18384d105f62dca0e3c585012a340407ec0fd0f26161428e85b90c36071c4f48d03029a3f6c3128f850f7619cc3da8791124230242ee8269144e092c38382131a7216b46b840fd8a3a16e47ed85850a3a16e430d89e91a0603f425484ad0f2628620e3c0fd0a3a16e42c287930c36071c189860b1a062bfa0e3c79301fa14742dc8585029a186c57f8d032d2a109207ec51d12920c4c29b852314360534312863d0f761c6c3da87910b721e4c07e856f1242084ca4b8c0881fb0534312863d0f6a1fcc146851d12920c4c29187ab0a6e186c2dc858513d2286c681842f147e03f46a487071a8d03f621984310c4a0a340a6863d0f661be4b1887bd0e961eec33987b50e8a1cc4378863b08aa0dac22582a9038e53b481e86d5108a3a240bb963301f928fe6de87071b75115622a82a705be45f24a4c3611436161404a851d0b72186c3f995d3029a18944f48d0306521e4c0a18fdb2bca17440fe8949124230248cd81ff23812526312863d0f761c6c3da8745264611549d58a3f1a8e25246a44a3f8c4a0a3431e87b30df258c43de874b0f7619cc153919122d601bc0f583111b75286e28e87f30f260534312863d0f6a0a3450d83610626148c3d58dcb085e365a50dc14d0c4a18f43da87451b964eac6cb49b38b723a4c03e95f68a3b19942c284d1012a275c2c284d10fe618940a6863d060e1ed43a2875f173a2e542c2851d01291e4e65487930d5602523c9c7930c3616142d895f92a961fcc0a689b3051a0c1c17d89bb16ca52045b049b38c3616142d895f90fe623b618393a28f271e4c2c247f3916623b44d98c4d18a21c1c3f949b391da161450d89b309c252d4a9349b3916623b462689b318021c1c5ff8a2d8706553a4d9c585116623b450d8c4d118a1c1c1c1954f13664ff45a44a1b8b0a340404a48ed916623b42dc8c4d1fb631443838c4693d3182cac948ed8b0a23b44f1c4d10cc923b62c2814d11d9276e59f82fd17a123b604a88ed13af126c2de48ed812a31343128c05033a305c31f87b50ebe1d1426e8c2d2a762f5c93d48b3812a1aac2c285b10c3657e433247938b62186c681860b20d108a61148b448ceb398caa445858bc619d456585850cea1e4ca168c128f2719d462886750612297c4ed828d029a358c2dc8a41085e40047ed8a588ceb19d4459830915062efc626830911da2f141df8ad10f262f22459c9f1138a278c4c989ad13d20efc568879313dd19d633a83090b0a22cc0a6862513ad22ce33a8309135219d43128309143628fca2a88b2943719d40a686250c7e0c243dd871b1292297433a8307061214dcac989c293af18fc3dd871b145a528c5688a1a8ceb2b3c62686250cea2a743838ad32a9e275a569cc4d029a18fc3da87910ebe0bfc185954f17fe2f6c5a483130a46184c613953b077e04a45a64ad18b723f6a33acacf189a2a7438389df06c219d41858c471fb616e49af8b42959f16146268a8b139a1c1c2dc8fdb181d2b2eade8bca936f0c244f248ed86162ce244ec8ed05fe22722c2c3830b0a126c872458587064c142c249b398661c1c6184585829a2b2c1c18ca9136653a4aa780950c76161416f8a0d1be926ce4d694b91671161613486250c7a1eec33989b7159e0c1c2c285e1083626ca567cc4d1ac61c1c5c84acd86122672565c38309864392562c5b90c364b0c7318335062638fc75d4ac1989a3ce439f8c0f24f6309a500c2fb0612486c79c8a0093a7226c25689cda93e273244dc9d306120c1c44d49d391aa0c2c44e49b7958226dc18389d295830c2c1848b44952b0c2c1848c4d2c4e2d22483c633152916ae25489068adf24842d58c7f1b1215bc57b4abf958212b455f4ac38c861ed43a2879108aa24842d58d929583363c4c38f3913152afe6c78d931e72365a111c22327192ad63838b5a954312b44c34a9984a60ccc1774a91a08612b42f692fc950f28cc25688b894132a1c5cb8a08950f0bf417f89c293c33fbc4f04271a8de011c493426b84d609c2537c3511469298e137917694af4bec1dc4a4f8b32298a525c23926e5291e4d38ae900ea29fa50cc96d12d625bc383890e84d709ac698826b143128d691e8e26945f1c14a9e4a2b84b6441a39bc62b0e6d28a60238a2e944f35e420d8d3a94372664515894913c91e1e1df8786943309bc5c04a159552106c5514a119422289421a8a268f0f4a443c389488e0f) (q (ReplayFast.packedGroup 6 0x22d4a2246478c8e1a1a45acc3f153a166c4ef89051522305c46784c31169233e4828a9d0b3618ec8b78bcd05be3cf41b08c15184a442c2618b0d1709129e25384a3095e257a459c25d2a491f0e16f83428dd331342da851f850e2df2245c19d1d1609942f340758dd201d41838665061213444e140758a3e01d42458d012bba1ba65a886e90cca0c2c26889de8dd301d428f848b1a0253e2245c48b2a86122cab68307092a2e541b4854f0f021cd45c585968ceb0c24511448b892a2a7460b8b51180a0da491887810e6a122c2cbc3692b724bf2245c4ad120901d60a6807486d70dac2cb894e86d729e42ce8ba480eb564403e80750916559482b8675060e45bc1b546a1a5862f8a33acba316b62e245a88625061218fc33289c30f6a1ef482986d322321d2c5db80c706c2469424d84b9173221122c2cafd163a1524575448b80ea01f4ab2848b2b1653742a4956e89172e8c5c48549172901d603a9590871f0da41c74075891618ec28f82df1a02415cb22808920b20c1c03a451f80fa5592245c51f00fa55942c285bd0916562c25e923106d235145b489428b0b23a45ad8b89172a12b4496451f80fa5594b22851f2b160da41858a228a3f01f4ab2964520ae153c245c70b0f7610ce31f830722dd10c61d184bd16210dee1b4854e86d7534c626407593be01d46024313946207340e78b9e83ef1344b0c40c585be0cf204dca55061230fa03ec07115a21a82038c5850d4210cc218807d00e2026c0a6863b0ba22bfc28f82e30ce901c606284310d4216e404d807d00e2053431d81f7062650fc309860505c60dac95b82cc83ef1a8403e863b0136053403883872b260dec74940c58d4216e42af809b0d42161431d843100e20a640a6836103ee008409b80fd05ea084cac986110a462b0c0639037018a132c15f91f888631a8404d807d00e218ec8348fed0c0a10c4245839e8863026c3508fed20d201f4038814d0c760dee302843105c6040c1bd46a1813601f45ef451d8206251204dc6a100fa18ec03895930b720b8ca1f851d013604fa350c6a10b0a137403e861b1c12531a0fbc299070e49e474981f7119d1a8603e8b5c8b5b34fc92b8d448b0b01f49f2448b820610c6171902c8137095c125407d80e2026c03e85372a9e172c7ed95930862134432d865306ea18d429b861b2b86121422d8bd3124d10c631a819d2d7101f604d807d070610c403e809b1a02278a22ac611138e54321b5c6430f7619cc2d6407d80e20c8c04d85850b720dac03e828704d20534245807d0b0a16e40a6809b08aa0dac14386430f7619cc13485ad8b5a1a8417d8cbb207a3342350cc4d2546311a2d6cce105f631421b5c61b06d6340a22ac5850b72026c0388f01044203f42af407d813616142dc824b04a201f42d6863b26e61aac12d8213256201c40a686a11ef6132c1cf863d0fe21152350c5b90ab218dc309968b136516b6110953901fa14e41894585813616144f185012791161604d950113c5122e245851f15fe161460444558f6a2a5c3c895b527de1f0a04dc09b064601c204dc09b070601c422a93050dd2282222ac09b07064c14350807114120a6454c41b19e02526c12d85ac8137026c31d81b1093611544dd839e8ceb47fc2c2c9210b822a8222ac1b108aa026c4e9858504d2276c4a44585891623ac3da87910b722bfc28f824b04264fbc4a64455836219d47b089d2836301c42c2845503621a8244cc637113106c6134814d0136190c3dd8673129a01c445985b90c365abc0d849db8b72186cb57494da8363132459c6430f6a1e445048f011ac626f410993ef2b411a8604d907488ab026c03886751ec228241428454836327f4502903d2a0e177a04dc071064606c4038809b0b0b14dcac98584813701c404d88b304d2178c350894997ba28149518d8e8d4318ec14c8f010426096c65a86370d42292479c894c9167026c2f188b30b72092c1098abe9167274c04dc09b03630e0c42486110626181c4a48070813706c42dc8fdb01360a1c1348071029a22cc18f89db0c422806a138c4693b718f43dd8bdd140a19cc2ef85c113b65182459c1b10b72026c7ed828704d222cc5ee8a05254627a652e89db85fe3362459c07103620a64780825b196a1814ac941b1813601c450482531e01026e038861b013606c42dc95d306460d0402f8e2e83633b1c04d84bd00e205342c28f7b1ac627344de8a091136190c78087b50f76084c79c87450f2219cc39f8f6f27f228e454a8d4081373b1c038814d013616e4459824b04a23f6c109825b1c721fc432187b50e8a52345008ac0813701c44ed8ec7029a03a404d954f24b247748cc90e320ee08cc46d409b80e20aac0a68a09067a0d0432182991e02523c0c280890f7a084c35880e91ac626f444d8f390e7e001c86290a72166049c04d81b093b70c7c50449bb9cf6172c0334949941223b6a4d86b5027522d626c949b24324e0ca6d9474916716e4128831f067a2b141a0482f89c2006c071946e8fe74e94626479391da3132374c65105320c7cab886e90c0a3a9a374c299063e3c0412d88988b5b50d41654585ac1228222b7c29b199d147612d959304ba04fa22ac31f20e90daeae9805e865b1eec33984d10a3a23120e3c6e905f60cb2038c58500e2071c1b58c1b179a0bec62f41c780e2071c5c68071038e) (ReplayFast.packedGroup 6 0x293c4d348479eba4ec20d8c31f036120b65c980d91381208e30a829b053a536c232835901c91fce0039047046642ea294c5291176073c46a4795853a57ca3c9cf8d07a91e0e25c83590e07038c1c2950c8e035274a9746e98c22185478c4663989e162c6224647a1222f841848a068be317c45a782fd17c117c618388768bdf34c41808c4e8b57357c1b48d988a934bdc231452b837e3862294c1d12aad147e14c848e8867111481a435b863e4f021acd6572c490c6637e90410631033600c8094819316aca9b4019829a0064064837d019a006442380cd1b361992189d2b124990326066801909c603242dd80810c760b7c200838100ce0bac7aa86fe85273bfc04084e302d602d42dd9563080105a62d992628193032406684d10f2618ec0b482930f6a10cc46f4293819a13442a1877b1f0e28c418984a914e505a629394ef26950326066863b05be4df200cc075038a033400c849b019205a42de83590bda18fc3da86d3052644621acd2230c4a1c046484169803205a41ac8075038a1ba4293854882d300644eb80cc8193191c03a40198a8601d40e2815102d2190c3da877b1f0e0d6c0648d59044e0064066441d804a4ffa064c075038a05a432187b506b61b4c3bd8f87083a4d2c2a785290a5624f401c80c901ae21444279260883b01d40e286430f6a1dec7c3854886b701d40e285f082d30d6c2a18075019a067426e942f03c607140a886430f6a1b4c06395eb02d2091c9b68e170c76033403a854302a2067426e82df2bc60904997435b80ea07148b7957f18990d6631d8d3706b10a563de874b0f7619cc3da87311d120c420a8c1df00e9052e2548c8c819b02540a680cc81eb136c1be84c31092442c290835b25c60fe2066c5ef019a137c30e94f7171e511a066c94d0f0617bc4a6870329ee16ec2938c37182e277c8b78bcd10462094911863f1e7a00ec3da87bb0f7a0d9c3a2875f0a3e1d2c628914d0b8630b4217903b0f56052c0668151052a3d04331841d09d603d23c1c30913ea149c31285431aea488a381c5ef288e136c328863b29ee16ec32e80e9136a1c0a3c0c30913e91cae26f85bb28f11c0e16f8e708a3f16ec28f4701a4464d2c31284af12291ba6911934b0c4a2e322f7c14d0bde0c242cd8647838a45bc3ca45f1a44231322f7c14d0b3607144fa86252446149c53045cd8dc64e7a2cdc07527c9114e1b484528b2f191c44e458591f60c24457456f8b36416a114cb67045115ae29f856e8a373a7c946421580ce4d3c9588041003a4e8401f86550c1a010c2348e6711b619441128ed91dca007c329840107aa3ba472383df15763a8c0a48a21042a27e2283c29d2ba10d7e070835e86ef01141bb44a786922ac2245c8c51ac508c60228230887f139c283428f828615aa13bc29b205504d63808134849f59dc5a9418f86120bec4ca40d5851a0a3c54f4075829a146c03a822700fa093c245858504ee00645758d4f1ab2073c293882d26d2063c9a580d51a8a355c312849b087e31ea00cc0192b5e03560e782fb0fe63344293934b095e247a00cc1430652414c00c880310022c745988b3501aa12bc46940d58836190c79687bb0f7a19cc3a583110daa2114a7685c302ee3afa00cd05309c2073c00c85271f0e4d2c91187810f06126c2f886230e561bdc15480c7234a3ab41b090031b6e56146d34019a0a6073c9b48ddb1bf6223c448841b250e129c4c386432696032406a87bb0bda14a4295867324ba006436a87030b9909de59294291aa637446f488851106050c11390531bda106c4bd84af0c863cb43da87bb0f7a09dc39886730e961b5442285c31b820efc1f18e8329da05dc01b932a8b0b093c28d8597119e16140e785ef1a9e34fc6ac84a9244117be0e785490a4e3e1c9a592230ef218943848b8d1e02084c2d78929095e56da2a4cddb0a92364a2cbc24f0a3601f46e88d870952190c3da874500fa25ec7b98dc08917093c28d94f500fa50840e78309149a2984293934b095e22e2127c6e91a021ba4127848b15d62bf45988c390f021cd44eb859689171ba4127851b00ea073c24585ef1aba34fc94380d7128517be0ce84dd1166364c6cb85271f0e4a1c9118779018e17bc3ae81692a2a35ca459c36913ae3812374c24f0a3601d4374944929ea136430e94f3039e0c245308a650a4e4a1c91180c70c463e4451e46e9849e146c33a830914661e2c45c424f8a3623a4680851b00fa50a403e80750a3623a46f486e911663c041278c95048a1894af580c7125522ce6a98d870c7622cca4d8dc1025257f4765953a8dd318ec37448e980fa5082467d41105f633442a48cc4894f126c25384af12fa10fc98948a185f62ada374d3732bae4cba127c4dd2586093c30082f505de056c19996811db90e3e3bd838e8c8f0c24450459b85f60c244ff451b80ea01f461f8a9d180a166c374851b186e152460b8905095e190c3da87bd0ef61d2c3238c51108a31349548361277a45e2323c2871f1e3d84666825b2562191a28dc6e900fa30fc54e859b180a01d426e819d189a24142458c510f16305c28d8623184a12dc2de451b8b363cf47c283610f6a30543af8c250a36139cb4e48b5843a0c7c5258f008dd301f461f8c05153a166c03a89df116a30dc48284af0316190c3dd87bd0e9653b43748c50916b30144ef807d189a)))) (q (q (ReplayFast.packedGroup 6 0x2054b5b931b082503be03d91a902f6010c881805320be02740a39149075e3fec08890af04ae469c077819f034a1a340a18515226a46cc058813881df01ec8d4817b0086440c1d78ffb022242bc12b845f009a09f475480ee84fb05ec0a391490086440c03d91a9075e3fec08890af04ae469c029905f0342050c0aa9135016209f209cc407027109f604e83a92356101409c410584ae0b2a021c105028e4524021817b021646d424a8259102a160c6fc864f1c621c02082c043263242bc03d91a9075209f2021c07b2352010c96490af020a120c13ed1b1023e2b3a082d05f008605ec3c2809d2356015c96490af0fde44d40a481050156095c8d381399c0e1c42021c17b04ae417c03d91a902f609f409c8143215e00cc3ca846d0f3e0a6c1ad834d16420b4c8d88043023e3fea1add1b5235639748d695d52a8a010c7f78ffb1266393a09cd0af0f2a0aac0a39149033e0ca419b835b234e04e489a8149279e1c46129919c84fb01ec8d4804d0f2a05ec13e802503ea492c1ac956284fb013412b82d282f705ec0a1905f00f646a4b4a8ffb0056467c388916519ea09f49da87248e2305ec0a1905f00f646a4b4a8ffb0056467c04e804f159619ec9a18af500ee467411393ca82f7467c56c817a83eb02cc936417ba36a01ec8d49695233e01ec8d4905f028e45247fd906f00561c940bd868304360ea436e88e916525a4a0bdcffb2362205c1dc811f03ea42bc8d98add263102ee04e913f00f101ee82f807b0e22095c8d387851ff6014404e80690eea050c501868504a61d540bf817b220644d405d91590fdd1dd60a3914904ae469c3c28ffb00a20f8404e80690eea1ce43aa817f02f6440c3c7d43522691dd659487888e2301ec7fd919f20be1c441f086890e7a1dd43c7822d156e46da388d19f15b63fea03dd05f07c200dc0338041007e459485791b50a8e1c448cf8df500f6597c34480172c0d1c461f080370f0a1c4459591ab0e2a0eb41b8844d23612cae1f0809d028e4524344873d140610840a18b298a060682388c3930e2224ce12c88148ffb041c881478588122c8a0a3c1471ff61e14881810f0ff91a3e1f0868e8f0b46d449981471ff62ca43c291ae9653051c7fd91b1023a1ff697d90ae8f0b58f42368809075e1ff48d591a9236623a47d3850926361cf4b498785233e1754591c259236d24ce0a38ffb126642bc08e91b1163304cc1d791a9226a42bc0a293d523660eb48d788e9014e142458c8b0fa562417a499c147030b4bec7fd4147830a016408d8121126642bc8d880b325ea051a558c3e1235d051e5918059030a04848d88ab1023642bc49980b3020e051c82f84b92a7d051e89a88e92356051c059810708da2c3a591c059030a04848d88ab111d2046c857893301fe417c591814328692c8e8d5963d08da02cc587d26d23522c3c38f9343140646ba590c0bd25e92c661f0958714052c461d691aa95bb11fc2468816954311fc56e91aa951f04840288175151e2a82580c40323592be677d8efd0cb92bde2368fa695e33c748d64add88da12043bb9102956345245588ffa948f10245234adb8cfa2b2a56cc5db23692b5e7fd8cf52d324592569c14722692b3e1d58ffa95973d347be400380a21cf439c867d0126000c9f34ac5875246c2561c11f215d2b061ec83dd157f0f3c8d64abb9ec608b455bc25f23392ac6499811b09024c648574aa18e721b04050850b033609d47cc4a999cfe39f432e4a978c36540a54ac5d123fd266608d8cd49183266454580d111812a468558fc9040242da539c57312a61cfc79c88fe85a712141694927924e297e30585b906fe155a0f3c1e709e9093610f824c883f153439a841e94b32c7c8ff4a5582b253ca423c4a5108d0d76a1b835c949f243c484841b1225292e25f84c91af9198e3318c3c934b188475094888fe71fcc4d24a49803a5962523c5d50845290636292f91ada3af251fd18323a608cc8394a3983be3bc4517ca2f16512266a1781dc86b70c7c14c889906b528be5178b2129f62d3a517cb2316422e9a221d4a1270d0e961d28442944f186c8b64a23a5360ea45f94a218532286ea47940c93cf16744f34a198bea3dda349c69300f9284e0ed81d9004d281e16c863105c523e606488f893ff49bc54d49fd879e0ed24f1c3db2c520d2474c49db80ae01bc205931e83ff07fc9a449d78406291a4e9c16f02d602d4b1d49c78982042a4e1c04f00924e7a497c4e111c64694220892e93770c040e78ad69367077c03a94c68a3f194428f4917922e36aa251c4a328f9249e30d89268c670e8c3198a0a93572654a6783c4934f0284b25499588060f6c3c449878f9628ba1fdc11f07f6046483f497da12e3b8c4be8f17023a3f2a4becee31f6a3ee24afc4a1094a2bc24a7c2430511252685f90090222443246cc8d9113d25160d2816e925b096c12a824892572aa407b8b0088cf4edc233492982761df2493c5b7243d23ae84a8fe3022243ba325c6310c950e2614e926880e301c41c495aa8dd3181c37448e9a35610448d948df963e109246ac6052059233e110856a91770e1c1ba88bb24f10cfe0d0833e918b14e428ec637090a147401348bb820626aa2aec5b90a7607642ae48b38c22388490747958c6e1e52219c29d0865227626894f690ef359c22a48518aae15640278486909f) (ReplayFast.packedGroup 6 0x10c0c280059f26025c6644003827207d48d4804d2b52440c0738a57235e07d48d4800501ce46c428591490012000c8d98d6d00190026021808f0812101420b84190f0a46dc8d5919f075646d47fc8ffb1fca1a043768abb04f60cac82f400583ea46a407391af027259e48818005080a46ac1d591b50f0a3fe4919814d1635001600191b31ada00140fa91a9009a04e400691ab001205e489a815525dd00360fa91a9009a46bc021834d07563fec0518f53226a02d40aa8e370346088c013400981ce46c48d780430002002433c92fb04fe3fea002d2fb0009002696c92df0732005407d4005a35e45240fa91a9009a039c8d88ffb000a0024049905e8013029c021929d0dc60f641f691ad00de100c210873d0e7619f477396b527ea596c0049165078e4e5411d9251233e099454791a6800b3fec8d79149000646cc0fa91a901ce46c40218143001a417c0ad913502e227ec0028a4122050036053804300f1001600191b301ce490c1dc40038272000c88180b303ea01ea001c003028646bc07391b10086060423883b11ff60b4c96f837101f64524002800c8763039c8d8847101e246bc28284e703ea46a402183b0800746bc07391b10a0a139c0fa91a9009a04e40218003229248e4881847106e20b4c7fd83b1875612444ac42d388e2010c16991b486e3010c96f907b1e6a44d2169c0a3080e141433c87390eae4fd4213859d0969024e09c804325de2b4c4564003a35e029c20380e7236214140fa91a900864bec7fd8051000610841ec8e6320be01a47c980930cf1000e0538043000507d60c280e706c201641dd41319ff6010c77e867d05a5039e8d780e7030a04c422c418387b20f84371905e8263010c0c191a91b061a0c36e867f0d8e19e403992df00b245240538139018e3bf40a1889520be056c0b2913500d605c40cb850923662a8498c84cb22060dc475e813107622544b148eec830745240c181f52205060e1d491ab075e060c7fd42d39f264fd482f8ff9026b3fbc3d4813483071ddc236847505a5039e8d781390086104c8d4804d075e0ea47fd91ab08be086c0739239236602ac881847503064d5222fd1af1ff6028c021814302be417c03cc02b1f2619ec9a180791e460f645784413830a04e407480430286057c2094459827203a2209c89520bd0ec605380431ff601446c186790cfe1b1c0cb84190ea90dc636c89ae85a713e48d9417b87f20c6c994413981de04e47af817b05a60e0c8da91b1235e010c1b883b91cf60d6c1e791ad07ba417c7ad91490a1625a44b5858d12e10dc609c817b2d2a0b4a1adc9391282163449d42d3a36246bc02191a907620f3c8d683db126e142c2829149236613e49de81a082f72ebc0774139a35e112422f8459235212e409c83d902f606120cac58d123105ee0218efb1dfa028c0188d830cf61a0c36486dd213e0db41b891ab068a0d248d691b52c72291c2a391b722ca38a42bb8ec0827304e422f91a9235e010c25c893512b20f8420d905f12c23d6c02280872666248c18088f48273117c8d491af0892010c0bd91ab068e065497d8ffb006204e46c1419588be46a41f0905f1eb6011437191490286056c89a81950597019c7fd419582e211b402180311b06065433c80732632440c17c8f1a82f7131c22f91a9236a05ec1ed8abe82f7010c0a68940828f360c1ed834902734c5433d40ef808613ecad391b2811b0bec78d407baac646a2021d1af008601ec044d2b11ff501ee03d80ef0086051c8a481a10a2e136c8d886e3158501ee077807b23561014021814722923bec77e81390a06067c0cc817b1ff6023404480ef028e45240cf817b011a0ca477e8efb00860664113865d0f9609148cf8cf527d62b5a13ec4c301d105ee09c850301de01ec8d584050086051c8a48efb1dfa06647fd80a302f602269718089010642bc1ec801b0092044421091a922061cf41a38107263611b41cc417b9dfa3bec02180ef03323fec051832900f646ac20280570f9619748b2823f048a05ea0ccce39246a4ca209cc14722920684077c07b2356101402b8043028e45240af815702c642bc89a80ef1ff6044408f9103236204e40d2827d03320ed213ec17d2366120427d419986523fec0518efb1dfa197402487a907ea45940e08f03047e05ee8cf8cf52c86467209cc043028e45240af90af01de3fec08f91b10146055c89a816300f646ac20280571df63bf428a91b30cba05f409c91a900921ea41fa8f03010e2b5c11f867d2d3e467209cc043028e45240ab913502be42bc0778ffb023e46c428a91b302fa140c016807b00d646ac09c817b235a13344d5417b9dfa051c8a4804302c63bec32e80ef1ff6028c0af90af02ae44d4057814300f646ac202805707e21f944c3919d19ea381c13e413981461014a0040efa562010a03dc0432562010c0a391491df63bf47fd807b01de42bc7ad92e30b7604e402293d08273205ca3f92e3008a057c7ad8199063503be7fd8111023e440c8d88483020e008c1d38ffb0222440c08f91b10906042c5908107236a125477d8efd0dd2141c2b88257236e17a47fc85d51dae2cca03dc043028e452477d8efd00f642bc08f8ac480f73eac7ad40438086440c0bd807b2352417c07791b1102e3fec8da83ab027209f612b91a6827346ac2398053013a01a40bf8259236e)) (q (ReplayFast.packedGroup 6 0x46b41a5840b00861c7c3918ee7247e0f1c6c691a704ca0974928400da20646ac04791ad000642bc0218ffb005a004c00696148027440c8d5846d08ea11cc8d991b100163d648a44001a20600048d7400d8e461c9c91f86832526573a000c3d9000642bc056808f235a46ac1a5805700164524037804307ba0f6c82f91a9009207049ad913502f2003405180a91ff6467c1d78237048246c48ce916508e600040d689f6801b05e48d5808f235a003497c89da801b05e400190af011e46b48d5840b00ae01bc02195cf08e646c41d78ffb005a4f9c03d86788017002c8d78509014e023c8d6840d000642bc021803d235600348d4803906920f6c00484211ff61cf41d687152c2246c2006c03d2356003482f800b235e14240bb8003215e0ea41d591b11ff6004c0738050807b003482f800b235e14240538177011e46b4021834b007a46a404991b108de4b54391931b0d8e1cf403c89fa807b023c8d6834b001646bc28480a7081a010c1ed800908423fec39e803d26364b52049c00d20be002c8d78509014e05dc02183af02621b1439e8079032d01460a18e62807b002c001846f012611d409a91b0802700b4b5a934707f9002e04791ad0016100c8d7400b8176469c0ba81392362023c8d6806f000642bc028803d002604e48d8808f235a000c85780530016015c88191ab235e0eac8d4844d07b60262009c013236e02ec8d38175027246c404791ad00de010c3aa86c104b2467c197819b0a1646ba009c013001a417a009c0bb234e05d409c91b1011e46b40378003215e004c028cffb00a200b404f92c52d69004e00991a90176469c09c91b1075646ac02b91af02ea023c8d6806f0086029c285908b12361b7403cc14300f2398a009c1392362023c8d68003215e113400980530016440c04c83db235d026604791ad0692000c857803900860db438b867101be050c0a2878e802704e48d880bb234e004c01ec0a7235d004e04791ad00de05d40a78ffb0692000c857844d0072010c98f93c71cde1a7c38a93310d820db41ec83df20be00f471c966b0286089c04c8893233e004c7a482192339053e028809f258a056a05dc1392362023c8d68003215e010c8d7800d014e142c82f8265236e02ec7fd802d00125ad49cc91a90cf21a0c2ec8049119a1b748cf8079010e3d245148227233a45940d68218817704e48d891af04ca46dc05380bb2356023c8d6834b236a1754785931b0e7a3faa05dc265236e023c8d6825d04ae46748cf85d9094e02ea09cd1b3029e46ac04791ad000642bc0a984f908da1204b0a81392205054e00190af02a646a401c808f235a053c8d5834b0816010c28184c9235e029c1ed84210e7a4c6c38a91b504e60dbc2b08543032a0fdc1ad4153811e46b40a791ab0696102c02b8003215e010c1d791af1ff646d4053802d27ce04c433c92d90736205413291a702ea5a7c55b414f811e46b402183a908fe46a48d783ad1ff6002428184f88273490472441359632440a06ec003215e02ac05687fc81770eac8d4403380662c3a047c3d30066417c1f883ef15f100ce00190af02a60012006c003215e053c002c005235e46d400680158baa176c047400da35e005400190af0756003200ad1af2352280c344869f2636010c44a8ffb000642bc01980bb23620054225813501ba2c4450186890e2a4c6c34283e100d2015c07d83471f4e09cc1b7865f0c4e07242c582911dc104d600190af015a02bc8819135101258f457b91aa802b280c344869f013a00cc347801501bd02ee50186890d3e02742268893002a1a3a006c0332356101400680ba81f710141f080ba800b46bc00190af0066010c7fd8895000a46a204cc0a510d5024e23684752c7a440a047cb23233d00266c194171329000e001800901f646a40479103016646bc0c1809326ea3fec09a81a28127305498c408fa35e4bec7fd8093016a44d409c91ab01f646a40218efb1dfa023c6c184090cf246dc96f8e2908da3af2049c00902e244d40c280931ff600fc0724093a29203ec8d480932362002400185030086056c33f86c7013208ac82f418581f646a4049800900063bec77e81852366144c8d7818325f63fec09a808f20be102494e86e3236e1f2c12f96830a920dda0c2c171226a024c8d880030a06010c238907b0d5a48fc370867f096611240c2800900863e4c0d1d67f20bd05c607d80930012000c90c8edf01d1056e01896b48273024c07d83931cb103ee07d809314ad03ee56791af01f6417c560813580863e4c34186dd012e000c2818421081246dc55d8785233d03ee0048043235e0eac7fd80a301f61cf433e965b27ea45949ca8ff881f700248d786e30006140c051807881cf010c77e83ab1ff646d405180790e7a19f49fa813520dd024e001800904f9023e00480030a06010c0c18d83282e1e22004c0030a06010c0a1800920be01140af815b229244d40b8808f235246bc05381970d8a19f46c182ca811f002482f815f2292056c89a817100d6050c0018503008646bc053808f2356015c202891a811f2b3c004905f02be45240ad913502e2000c2818043028646bc05381970d8a19f477d8efd2cb645943d48d0280f30f641f68b010841002697d80092352050c7fd8079235d01ee0bc875480f300ac0218005800a00361ec83dd15e100260a18ab1006e) (q (ReplayFast.packedGroup 6 0x9fe1df815284fb0efc3b2403d803600f213dd371149509ce1e68fda84c7188c251424da72224b209cd3f7083902f605e8138847714fca04422d80b223ba115c49f0f610176102805c81f70edcaa74037806e03ea09ac6510a6e186c2dc95e5026a0e9448341ff805e4bac0ff4223a73604ea10ccc3703eb0bec66841c18a5a3e020dbc111224d02263a2875f0111068e1ba929a833f10f43c1419b85060932082c1051659066687a8b34832f035c7b39322832b042c840418583d61b9c0004183aab2177a008d0d50022420a0bec2e3257105c660589c882db4aac627415b8dca58aa0a9d3bb24c9053e755807c828f0bfc45c413f920a0c1c09f88d6828b1afc497413f89a2226a09cc2bb021104d6aec85588263239c1838902820b205482640ef96b22a0c53581d11555039ea778b251752072c61f40178a52005a06fc2532711037627094b481a331ec20d8c9e8177034c0688bc0814f087c19082f2813b31340a68f3c813307ac0004093a4fe2112047d0a9216a08047e34089885e05b203dcb9b0cc501e664f8c9b0b823272031ca8d039a2d0a00bc8e111f6072c4644015909e294a004c0090b3e00cc00692770c360aac3ca82eb000201e400a849527ee37e42b38089011e2a6c03d90611f6641ac354801725c2009c33c80290096018c75b800701ae2bea047c0150012000493b859f092a37e42b2800d1ff2082412c901a811300243ca803327ee284c31b81b5044a09749e0407b80121e54019800d0b3e00549fb8a13092a49dc53f80011bf2159403d9007203608b412c900a80f70054004800124ee167c24a8df90aca0aac2a185a300a2174c2e891c8802f18dc0db857f2479005603c800900020aac0069019002a005c8388051238d01e600682eb001200cc3ca86370c36011c74996b3252e0774242923d00f60b4200bc015001a4064004803300020aac2a181b5279a22ec83891e500563df48b986790cf647b497086c903da005c1b783d913f9005603c8009001a3fe43ca80150f46095c3cf401580f2003417586370066186c00a81b9036e48f403dc47d09120ee200ac0090f2a00cc00a81db118a5aca00ac0090b3e22ec8f28079000200347fc803303ba0a24023804b04b23adc86891ff136a2484af5844d23f2120c00a95a080f3002400681051ff101463e28f7c80134d7c01981b3001a49dc12a825b04c24e44175800900a20b1c0818a27008e012c0ed8eb700f2125454d8a7f15f601ec468405180664e440d988bb04c2095446a8eb90aae0a642dc833d16b900260199391036622ec12d826104aa00242ab85b9067a0c945ae400980664e440d9826104b6095493b85512bde231408180470096076c75b805100f212546fc85930012313c4c48bb500f7035c00390bd045a430203cd07123c247448e390d12492236c0a1868b22b244f2028c2630bc900ce2f18013a4ee1e6403e8b3726be1e6403e927716f6003401985d1002500ce006825904aa1b32009c01300664094105919a806708441068ff68027477c809820f22f50036b4a800d24ee0b8c1e6855f0cb61e64982966b24ee01f42ad853b0c26003403392fb00660cd4028801b00260892019c16f0885004ea368928801b01e41e6879900fa49dc00996952a9e4c14131825504c20cf40064013a56201e41e6879900fa49dc2cf80331bf2019cb4a801f0ab6157c982865b296a00fc03d89d3002637d44688b2f16662bec53f8a9b0b82035c51f825f0fe5004e6fc8289066e57aca36825907a204fc009407b92a6001c85089d721a101e61e69549070e019a02bc43f22b6457a028c2ef0be1004e0218b7b13fe23c42c98012808718840a6863f065a282201ec0211f6d0056b0f86de802747049019079240a07ac1ef8c78801b2dec13591d2801336542c98afa800b272c17d89f8800709646cf40018016452400483d9000a46a400091af011e46b41ee905f1cc63bf41a68049008600cc7fd8003215e00b405193e70cf61a740a1935b226a02bc06f84491fea0e42004c04300663fec00190af005a46bc05193e70d061b7404791ad080646d400a8422800b00148d88003215e00cc7fd802d011e46b4021844d028e46ba002c003215e00cc7fd802d0002002c8a4808f235a01bc02183a9235e46d48d480a31b0600241ed8349267619e4341870f0dba0f14b1485990d4646cc2759636800300340a1800520be46bc00080a30111000604791ad000246acb0a87270d0600340a1800520be000c857804326120222006c00b229206848d780012356023c8d68efb1dfa140c006801320be02741ee922e802738e40cc83f320a900368d7808f235a46ac20580511ff500060059149001a0684009800d08da000477d8efd02161ba401e4051811e46b400190af008600b4051800927ce46a434186dd08420f641ee8e6320bd00f600193832362002c8a490af0086067c085963d29364a1489a8953052e255c095859480270034236800b2292000404791ad000642bc021963d0436068489a91b3099a22ac261828e801b11b400591490002023c8d68003215e010c0a1800d1ff600b400980dd2c7a44d40778515236646bc0be84cd014657b2009c3b9001b11b41588001a356002c8a49103001a000423a8473236646c410d81432562001482f40018002440c04791ad2356585400190af011e) (ReplayFast.packedGroup 6 0x8a425283ec82d7186437f80810afa0ce422e40a1828a03a427192fb0f5a18646e38025081a02847d080d481431864919816507e211b49428b0d21fa014c07484e3081a26bc7d081431fe60284ab183f507d6008405580b52326463c112913302d6028c2019171066a381c8c2416581d23c84735939b14be1bfa0a2d3b70df903560e78b468143462491983f108da4a1458690fd028600941948ff3006259348a283350672057c0aa91850fe245dc82e913304b61a2c8b8408781ee08b47eb4025953a53d446983f1010e00942de895e81274a141f8846d02160674af592b112f90096270802508ca115c8d24025a5f61a9c596923307e2038c4698087094a024c19a819d02aa30dc1ac80252a4607d2049c0a101264a141f8846d021613cc70b88d3010e1a9c0a2851b094a1fe406a8c3702ca10d45854165962614940638165296e2cd437785b5146251720b2c58b051a1494071817502ca4ad20bac28d0856201c0e28a7705f630ec668416586c24bc206ac4e10a4102861f888d3010e129494285bd1551024e1f888d3010e129423692850b7a24aa043c0870a362a7457e80a124664a141f880870d2e0514469842d01264efc06a828d0e8606ec556844d0e9e059423d91070ace44aa0b2c3f111a6028494280870d2e0514049828d01aa035c1e3865108da1c344958aa72a262aba0a2c6270c562ab2049c0d7277e1d3437b82a9038a0c1c39a82fb085a150c2fc8523035e41a459a814501ee024c54f8e0d14d5051618380d7277e1d3437b82a90d66048c092809f005e075c35b867b00c102862118aea810f108c91983f108da4a140b28a89010e4c5c78380bd05e22282043c0a108460594544828d15c60fc4315844b010e0ca48788145166a05d40ea8361035a162c938862d15c906b65738527256a10d45704175838e089c544828d0fea1fdc31588d315be10b406b962d0d5e1bec3a887a1024a3dc415b847908f6027c0ba8411254a4c7cb2593670bbd0516211844b02ca071c74d81ad028a33340e141c795c62a240ef8a7103a243f20e1ca8911a603acb028ade828b108c0b281ad08963a6c54488d3003e051456f80d7210a58ec29983ba82cb112c21183f108da4a140b2810b1d36070c0e38145999a038c0a241c7838606b4211844b010e234c94283f108da042c9388605038e012cb1d804507f9071e4be92b12d2a413c89083df11fa448a0e1c165035a4a141f8846d0216021c46981c70386558cb4a897c8387112c94283f108da042c74d80870ff233340ef92710c1218141ac843f0385071e0d6928507e211b40858087038e07569db92f0838f234c075806712f906b621180210036008cad882e882cb0fc423692850216112c043814324660ca487881ad0666444c05281d5048643f411c92b11fae059411f81c72219090e194923308960ccc889822702860f347eb8165048e0bb211cd04f222607143d38a2b0491075622581d5166906b659a844b035a07560ef90fd0b7a449420d8a30835b021c1a0844b21e23a6c0a188d3044e116412190fd03aa2a4c1d98fd702ca027c1228239209e443403b81ad26c50ece469969525f6469484280d715e50756050844b11a60fc40ea92b12d2a4bec82791a5224257ac1b483df15de054c6bf41d58896234c0438e9b0682090c87e8459044e43c40a18fd7013e05941228239209e443403b81ad0d121a1436588cd03a9059604388d312fa112c74d84231c2e26bca26853302ca448482783df0766448a121d39b079a090c4be8e171e41116601480671fae00bc01590fd0482413a049c4e109ba2a9c5528aa909d2024c7b9444d88da4c5c78380bd05e2579a225c3f111a603dc050d2851565021e919842307e24a1419483350672067404383f108da4a1491988d30652186419a83390216028407b8ab28143089c0a18e9b223e444c05090fd079a3f5c0ab82ed8f36413a0abc24706a5028674d814311a61e9482792b102be055c1a9823f1fae43a41768948810f11b4085814311a6077c22590fd222628c43d2904f2562055c0438fd721d200a4050806b128e500427684f92251112e07b83c71505108e30c87ad081a1bfc211443f84ba5322211d61916de518a210c0c72b964ac49b240ef81ee03ba1e1c6690be6114a1a6c30711b50a461489270863303a401f8318869725f419c834a849b0d3412d81fd049a0f0c00e80848377096c0dd89628177242c05d89e501ae271220fc97d0b2d105e1f6890488273ffc089810b1f9d10363019270880f073c1b482a90de61bd4385841e86970d2c3f843f1a95e0fc4938862d1b610ff6a2683bb0a66558c7b2855887f74ac41e6825087ef019c00f969087e315841f7cf2924ee0e9c00f80671af90fb617d891e87c34e6c79043dd8612266a1e3c30714d508d619e823505dd0f1606c80d711510ede30696691dbd0ec6a5d8e8d14e90e965cc830b0737293451e837789d2290a1b8c5171c490db63a98153099e1cda1add2b12d2a48da1a5c34d07f60d2c0898fac869b3efc465820b040a426a1a5c3fb1fa10cbe21e8a0a865b1294986432b989a05347c343258f6e374a190d46518790bce1bc841c85a7155c30d95b30c6e2144013861520510b2e24a863e858f0c2445342b19182034c06b8990852f1374712427b8f320f3413d42918c0a485a147c7352aed))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc024863721fe05149de843d0e060dcc09e80e1004e05ec043807f009218dc30e848d02ca06fc31b82e328d6095cb4a962f19ea04120b2d2fb02f9051609e84b9087a051423194db02c9051609e8baf035d04f625c8baf02ea012431b843d0c3a563c0a28faf2cce238c32d8655070a04f4875816e810f12e45d78175009218dc21e861d02f6063475380872b1e0514471865b02dd021e30e818d0c6e012421e817b02ea3a9c2ba819f037e3e3c0de82810646021a0c6c4b9175e10f432a84631e3a0c8c02f417b89722ebc0248637087a04b4081818d0c1656fc1e992fb02f5063625c843d025a040c5d780490c3a3c54787818d033e123ca6d81af8cb617320c6cfaf070a009a0c4c6370206097416a41058ba204120bec17b069e0f5a0bdc2eb255e017a0bac43d0c6e3adc1c184b910924ef40ba8cab2a8d05d61c193bd1d6e2ebc2dc85cc82cb0594072416f8a8228d400e852a80ff12ec31b9270809301fc024829d09723ebc9de817d01c901fe0248175053a01fc9a680e5081e4dea024c04905360a74a4a404982ea0a6403f804d009e01244e1817d0cb612ec0b7817a82eb05d403f84b902f901fe21e85bb00fe0e2c025939e82fb10f4a6d865b09c2270c75a869b0b9905d60ba84b709b2208a0bac29b02ea067c0d341758c1e05f414d829d004e196c0c480e502ea0d5c27e934483130a6c0cf417d9c2e06820bdc59b0c8d05d616282bb067d05161b98fae827b05ec25c81650c6e040c26084bd075205d409e82e3034e11b40a28495143a254c849417b827a006c01180210a3a05ec25f82e282f7040c22286372a8d05d61d583af2c4504f60b284330c6e1ad409e4165888a040c31b9039025a05940ba80e90c3a0e5c19183b7071105d60b284bf02d7040c14e863702fa44ba0b2c01b0042059486b80e882cb059431b903901d20df42cd817524e205aa0bac59b0c6e1ad4a57864682cb040c31b90392c460eac222812d01d218741c181750046499c175816509e905d630e81030c6e111409681a709ea0e220b5c189031905168fa90192236455c3bb91e681ab0bec1548b4101ae247a05ac38706ea1214b5f40a196aa36e2047c69707dd020e041858f0b2625da041c9750b3225fa012c08303aa0092041d6950105009601283cd0105021609d925481070eec1f8846d24e218b46bb4025804a230c23340258142020c9198145004a0fc423692852d2a035419c833304aa1a5c28d8385010a023c0b580e5016e02d417885971fba05d461b9179094a3c220bac1cf0add05aeb4a92852466020c06a8255067200941c2808507e2051434b851b0142023c1a58905061222bc45588b125da227a047c46d1e0e2c34451816b011e22e20b5c3771499023e2368f09011e129408f8a450825035606a80a113d50356b4a80d4802f28c400b818b137105161f8846d014213ea099d21929b651d423240a187e211b4050937107ed03562c3802481430fc423693711af9024e1019634810f17441334083804a0fc42369285014224140a2808709b6035408581330126020cb4a8de504f64dc49f684e702f658e40b589b916b23a9461a416b936a4b3a041c13324660284482928507e211b4043810b12fa0ce4012814501aa0d2c12d809326e207f45a8801d01061e32099c145010e04cc07a80e882674e9c043c3f108da13ec30c816b09c6371c04392b125f604cca374087828a0fc40508905186e12940b587ad03be4a14236810b004a05d47ee8b590ff2021a0bac3f12466241461b84a5004a11b419c91790f5d05ae1f880a1120a30dc0a2802508da4a140b58b0d01d229243b5903f063206842528fdd13722d640c592ba82d70fc40508905186e12942369285021606848bc90e12252043c8ae414581420fc42369285028a05ac27184df035e070c08580e907e2241461b84a508da4a148bc88bf02e9070e0d7923302d6138c26f80e907e202844828145186e12942dd92b1079a094419c89b5257906be0a28d6d07e105ae1f880a1120a051461b84a508da3e848bc84fb1f350286050814589b60fc423685010a31035613d81de814305ac050829103bd02860b580d5014205140e181af250a48cc12a833307e20b6c236810b038e429c8c2916921fa0abc05d41af82d60354050814519960fc40d781c7835a226a0e1c5b71d8506be01281af0396236c862820d21c506be853917711b609bc2b940bda98a02f430b417588da13ec80f8fc51fae569c07b80ba82d702840b58175079a03541f8846d24664a1493882f30c0a485c1dd939b07e60e0408480271da606d419c83332a66107a0bac3f102ea5a5423692710c5a5a6c95883f882eb16ec06a80a1028a0fc423684fb1d8600941f8928524e218b40d7894b02ea163c39f41af8c5a00941f8846d250a06bc12681cf04aa245c04741af87e211b485490a72b4e06b625084a51afd05d6236894b017623fc0e7862b051a149c7c383090ef22844337416b8b763b3a0b2c3352b91035605092330c32138c6e387ad01aa3bfc040833928de4e6c2be40d58c32371c1f69233004a05143d6928507e2028430c8dc708da042c06a816503be035c6bf84a5081a43f42108b4b01ee0ce45ab8a63190105960e581cf10da005a06ac1df08da0354853907d08e213ec85440a1828a48cc074861902ca05ac1f88dc70142) (ReplayFast.packedGroup 6 0x1824317810b2236260c08888f721a20cdcb3b8aad1fde094c11a8e370b92316a02ed01924264c9437380010c9218bc11383291ff247445568b0300ba03dc085911a810b04c420b861b0b72241432883091a0622da03fc58f1de501be6268c0313ba30ac5f09063169d01a6072806880d700f40a0406980fe01a4037882500fe189441882fb00fe18844458069092a190c04288410ca20a6403587e1110a12b421b8866810b0ec403f406f8c7e053403f406d8762190a035c8031122073c07f4069909a1ed43c88085014e22043da875f00fe01ac037808700da032c0348019020a21ba034c06f00d23c04a4d831f03c2094c0ef939b0682501c7298a55027501b63da875f0f2201fc03680df003101b6035806d10de04b443f947b10aa48742f98f6a81bf01fc04381c50f221dec743832b02660c1c328949b10164e6c666813a810f1e443af808702a604b2065c75f00d601bc06580df05f6051206fc75f10660bec065408780fe01ac0378651010e3a1c43880751cea1f1c43140878ca201fc035806f10de39d443087c7010e166a053c7b50f221cc405385b1280e037c03f814d00de01b48e540a7904220342dc806f00d201b418487eb28b6216c44683e70b5e0d8429680a6828b39d441a40cb80d601bc0a24085909a032c3da816d00fe006443f807f0032059411387b502da1fb4626861b010a05bc68187e882df1ed4398806f00d221e474187e928b621620b6c79100de01b42d785f30ebe01ac03784d710e905964088307104905164098e751031032e3da8791109a051474384390f6a1e4442681451d0e1d7c035806f1016032c0b288711cea218c45a8021108621e20b2c7b5028a1e440a9ce870265032e42687b5028a1e44743881c810b032c04241458f6a2214448875f00fe01ac037806d1e72222c41282fb060e2104408865105323c041108f111166219c73a887481ff3e1c7648e8680ff01fc07f413d81ae35fa099d37f107904b641b82fb1035041673a886081ff2134072c3011049032e03780690b12032c1ca8e5481970204065825d103d032e2c4806f00da0e5478f407f80fe225c062c4c9011d0216965858880ff21f444b807f0f2e021406280cb0faa0bec3e8821d06121f22065c085011e01bc26384c110ba4c940a98828818b023c2638812810b021441240a7a536222a042c06f00d639d43b187130ec21d1c047849b281e0d843a08e9d085e18640348f7301b20bec3e887c9264a371c3e787d329c63a0c3ed87df09824cf43eb85232aed01fe047807f098221a203fc81900fe20643ec808510be194418487e3010f1e5c70b4085811e126c30c806f00d2035c9df82fb0e921d3441a87130d664c94184882b0fc603dc9358dc702460f94429407f85f620d203dc2b111a5015e860910f0222402a012c9b111d50086024802105ee2f6427e40218042563c082838500ae039405b8049004a03fc03f801907060d8430e8647019653cc1098b7b010a00646fc8779266e01ec1848a5a810b1c24aad8dfc8043015c012804901fe01fc00c8105070a0dcc0438021004e021432340878cb6012401280ff00fe006402b810507062ebc0438e6304a1021e1438086804300840828383070a078a02bc057199a009402480ff00fe00640828383010f2dec2e882df14b101fe07f86ab020a0e0c012838506e612e45d7843d010e238c6f7859b0ade4e6c03f40878ba203fc01281050706015c5d780490c3a118404382df163e47fc5bd8c5d00e9021e0128105070637bc0998087020a0e0c053814d004a012446e863f0f6a1bc406385d101fe12e409e8231018a0cd412e8249025a071417d945d18b104f607f802500921f0a043c0e101fe0094082838506e6012404382df1e6a0d0a099c105004a0e0c5d781451bdd029e082838301fe12e426c813d0266029c2b7413d9a0203fe01281050706012409e805701fe1644012804905c2041425c8baf0892140c23680950b8a2dec2e88df909621d5c3ac92d90e7a3c748f7961523d20eac8ff91f72036162c0518403084d05163bf859a827b025419040ff820a04f42da8025070a0dcc25c843d028a059447180e1195e021c07f819a82cb0094a0e81458092025209ec025020a0e0c1b08baf009204f41808c37028a025461e414598a202546fc8c03083605b418e413d809204141c1802506c22ebc04a8d2d1bf217bc6728d231a1a17042c58a0e804b12e40248025245504b64828c3718a212bc87941059f5e12e44614087804e547cb39407f810a009a02bc4b9009219445d786552a2e3c7402f8327295e180c21e860f0c1656fc94a8633065e09941d585e711bd012621e8637009201fc0ba8057175e12e40438373020a182cadf83d500be18dc130812d09260b443bf84fd0b7a0b8a096c04f0206019c0be410580ae18740248175010e18dc21e9356810f545c7d793bd0caa012c7538575097210f4a73812c80cb015c0ba80490c6e10f430e8ea714de15d402b8175009218dc21e861d08d2195420e8a3480af05149de8373087a1c0c09e80e1010e01fc31b861d004e015c12d928f05c6194c03282ea80af10f40a28703277a0dcc09e80e1004e05ec04384b9175e05d403f80490c6e1874082849325320eac1e78165037e0b8ca358fef04ca095c124824b2c5e08c43fd8b1f00ae4e2c58b4105810e)) (q (ReplayFast.packedGroup 6 0x77c0738e6500d6422201fc495059618843218d8f00a20e8c24d86230c3e52b42de80f3150e04ac24d80e9136a00fc035908c81f3125432180f901e6087c78040f9892a190c24d85bd028e12b417f8a32807b00f4355806d007a041424a80f90c8500f61658623007a56eca49403d9962041424a864309360b2c310861f007a482c6c78307022100f614c86510bc6567ca6083a3290604941c8861d087a00f49b7412593020d42088c04917590416080806d892a01b2080c0ff00921254321849b05961884ad0861d074608ec01e843d2b3a5254ac440ff892a032432140f98bc611b424d815101ce077c2d994431d5e16f41ad85fd2452387c18b94aa81e73314256891e80d301a44fb40e580d20c42060c069101d02fe03480f2815701a418a40a380d219aa045c0690e39021603493c680af01a498f403180d2199a007c069254900260fd8537001e002402b85572426194cb1f8031092a186c31a858104ca4ce44028deb1ff21ee202bc5370c6a55c402b82c900df09942c040578a6e003c2ab8031267a18d4b1f94ad0012253c14c877d0ca6484c24a861b05a207e41e6805700960304aa8405784d6015c4c6400f8c6a19240078387047600c40ee837500120e1c24286350c3614dc007823b092a00c41e682eb016a3c442aa9697017e537c0518383131a132c1b88fe0801f002431a861b0a6e12541d4864d00620f341758375070e121478880a324f22af400796468063002424a85370c3618d4909954f1fb6172c1ba86532b8600c41d483ab014649e40fc90230ad500c6004954f1fb6194c1ba861b0a6e172cae184852b2628b49098495286e18d411d95e924f2096c06194df17a61e4c3be808b00de00c498389c08063254c85081cb13fd0026a1b85370c3618d47ab8031010a08ecaf480092426553c7ed85cb145a564c1ba825b24f21214ae180c329be2f4c3be90d101161e4c03793111059002604283cd23ce00241da4085806202aca1b83cf23da47d42bd808507520eb48f283db24262ba44028ff8810b03941d580ab0af600c41c183a323f219344028ff9160e2bec24e84a101090396055857b07460e847ab85370c3618d4aa783bb0082121478c40ab8a6e18d4b3a40a3817e537c1e0898c806300c429b869323ce5544004c3cd20321554004835d23d9002600485612c921c8c91f827707063d5c29b861b0c6a3c444cb8f57055602ac05f80c329be446c89e90d102f2044407c4031801203942df9437074215ec00091f50762150c15591f907520eb48f2901907a200c405191ed13c60d241ed864306de1eec38c86db0ce64acc34181010bbd039629b8693286e150c31a91ff0b024de41e683a1203247d420483b123f20ea48f2825b07a200c49c5872d23d9037e1b481cf080e17d42fb854d2882114a065d391287d02b613082550675029e262808e812f55d4ab3409181ae4d02043c223293501769b9819d09ba094ca9a889880a301746e6808f00d230b40288c89051a01746e6849b098213242638d9d1b7e259c6b992ff0c5603dc21680d724d658b43a6873509de13b435786fb0ea21bdcabb8123024a0adc23d82a9013e15a4a2f4051985a01740288dcc80bb30b4a66814d010e370402e942528e6021c6e080911a9635cc2dc861b0ca237241808d0f1a0636fc25486430f7619cc04b8d9d0d56372c20d86d5248a16fc4398dc4812f1ed43a2861b0b721944681956b1b7d02460438dc12c1616a40108dc51b7e36743ff87bb0ce601746a58309148657c46e58f331b91021e2e394510032021c3da86430c7e168480184a9009235ca043c77b1f0e372202ed45b284901469929450807f0c5c738400b8d561924909808f264a1814005805106860954000805d138e0f340339593007e025c1018083228243e408790a080bb4c94324862f021601441a1800b24261aac02e8b2d0d56484c99286490c5e002c02883430216017412a800104123f4c2e8901b010e175480a40879b5a326407b897e80bb0954000856500ba08242e8901a80bb234c2e88b7080a3002c90986ab01221b9c0288ff9166a174404340518c92002c04892130d56094c2e88337264a1b9c000805d0c5e042c0538565203644748e491e320e608241578050814f484c324862f0122002c992810b0dce00045968c9b1b62260c1049326812f2cd4592858b1659024602e8281079a0cf412e8248810f021c8e985db23ed021e2ea85d72399017695886e700ba3fbc1208ff880bb1aac90986490c06002c59a80c50c5e4c9430c810b11a606840b1835302be389412280570ba213ec47985d706a9002e03486490c5e4c9404782270652042c88d80530016021c373805d043647f40488181066e3fe48e8962123e902460489325010e1b9c00586490c5e042c301833d1c46090411b89e080bb0244043805d24261b9c00586490c06186435581571fde066454a4091810e1b9c113832920e20a0480c8097005600047fc91d104f21bac33e9616810f01a404783af23ca4c94324862f0216446c02982270dce0f3497d92b1000246048688f4720e20eb48fa81ab015a479c71983470121002e99286490c5e042c88d82270652455c0b9800b2562019c8388029007e434408786c280174c941a1825522ae002c324862f0216017447b88d303d6245202ec05d2032484c99286e70c92) (q (ReplayFast.packedGroup 6 0x23a00dc0a90322144200ac015079a00bc00a801b0cb2186c30c8657003a0ebc2f592b104a210040958a2f1c8a049200ec02d009e0c5c23680c7005e007430c861d12a60e7c00a8619256257ac171404f805e005400d861b0c32195c7778a2f25620942016c01525f6195c00d802d04a200bc30d8619022100be00e80150036196430d86190cae0fec958969505c610040a8402da5620052014cd7f27b230da00ec01b1e563d54a8d8f4b0bb63d5400d8f2b002a2cd410683cd1db900564c080150036013c2b0807f013e007470e8f131dee380499692e10cf2006c30d861d1c56018476d8029005a4e6c0758e6c803b027c03f804f0ac2005400d861b0cae00bc0ef939b044e431c00e81a9020a38040968f0503de4b9497086eb0cf209e41948106825b006c70086570c36077c863801d044e4e6c59a86590c3a176c096832927d6018401680eb153104b630c86570036186c0ef90c7035200749cd8561020e19e497081ef05c60002083c61d00c200b40759414820b027c0828b34813f00540968107013d04b600d80151dee04b479f410784220814786409f9c2a04b471a402f802a027c59a802f020b38b42ed8e34805f005404f8b35005e3c142ed8f0c805f013c00a809f166a0414017856125d64bca082ceeb0bb63bc204fc09f020a38441028ed4820b082c33b409f8036387476d82011ded01fe02780150bfe17ec811404f802a186c30c8b1f1c6a3c3430c861b163e3e5400d8f3f040a2cd42ec85d11f45005600d861b0c32195c0f48015163e096c71a8f3f1f2a013c03f8ef10496082c5178a7d14f629e42ec89a480ff006c30d86570366027a027c61b044e077c03f4015802a0414027861b03be039c7784105820a00542bd8e351f2a3e8c2ec8b350416041c778404f802a38d400a8f7f020a00542b0801b0cae3e541da804f04a23bc49f1802f02623e2c3369456820b005400d8f3e802b006c30d8657020a005400d81331c3a3b6c1078b34802b006c0998e1d1e6e15842ea8f430af63cc41da83b90276006c0278edb1ca2186430d8ef9080a006c30e867925b20e7423682df05c6132c24a82bd26e6005209dc01b1e5604ce2b081330276175c2ed8f970af63de41da8141009f013c10b41418422006c700861b0c32195c775802f0f7e3e0c9f18e5704a208cc1b58a2e827704cc1088b34826738b42ed801b0c36195c59a820d020a3842098c20b2c1900561848014825b006c10482071c39041e00d861b0cae04160d9825b013f431c0ef407f9e4e08bc778401b8c32006c9e1807f0209006e082801b00ff05347aa401b820a18642fd860105c60b7c19984951da24eb430c82df055601fc32c861b0cae0b0408393191e1a006c9cd8a9900ce3bc471a809f1331041630c861b025a0414517412d825a041614185ff0bf6186412a828100060b8c082412d8c36077c0968285289d005630d8619002904b630d85ff0bf618640958003163d049630d86191aa101fe03f82550bfe5342082c5fb0c02186412b825304b20b3417795c516f63da203fc1050c36186458f807f020a0492095c61b0c3228e2092c6190ba22dec7d1407f84a6041430e814d0ba23e8c49082691e4e01fc6f9861b024a24046f141258c3a24840a680cd00261ed43dd877b0ce630e46ab812b024a060c628412b829a169406680130f6a1dec2a581c525520d843c8829f1b362eb41838c40824b35ec184946080ff186c09285c11bda314406680130f6a1dec03f8b34824b186c6f48dc9085e3134310814d019a149400987b30cde0a8c9114111945e3992082c255050a1864141861b03be513c1718a2f0bf6180412b82cd0129040e0f590b682030b1c48240ff836e407207dc2fb060e2d7a07cc30922f103560288ddb1bae07046a740c380261d9a05ac7811799011eaca8cf6807f011c29b82990ca2186c002803f090d01b6274832c80bb22cc023c1d9119d002630a828b249e11a2002c5370d26011c00280091412017430a829b0e06077202ed5fb0cb6194c1c1943710f6110413880e30169001602385370d26001402e865105323c4494b8e6b088d002631a800927720a6418f8a1a80bb0bec2ca80130f6a1bc40e282fb0e8a035448f85f729c22d02023c3b1092a16e413984250a6e068c01f960b000a0bec004861b2b865acc91d82c301861254212863b05c6526c48f8499117a0dc4265400580ba582ca1b8005167e14dcb018c512bf6196c32983b1029e004c3de874b016a11ac07c84c3186d001629b805d2c063144b05814f286e57ec32d86530762004c3de874b00da02d42358047098630dc2bc80f9061620bc00240f9a896211205ad2971e4901b69dc800880bb017403685b900df2274332406d80261ed43a2806c80bb017429b863500120af4037405da86e01f405a94f7298e017433240b580261ed43a285b900db30948258c172866495a035c27517f1004e03682cb0c42004c024968d002604047978049087a10c4081861d0a3e199201fc1db071a01f2009c4950026190c01f84ad1ac100fe60b801328a500f605a929a802703fc01e84950c86126c165862101f2363c1d1803f020a01ac29b80fb00260e1c11d84250aaa0b4a035c495059618843218d8f00a20e8c07c849b0b7a582454380e9136a03cc095806a820b4ac400681512d2a019c92f83f880d7) (ReplayFast.packedGroup 6 0x51dc52e408580261ed43c88d591aba30146ab82fb25464fbc65d827504263c046734075806201f403881db03b201d431b93e511da511a03ac0310c7602946588651053205ac5134071a9ee01c4a6395a50cc901c6a7b80a5012901762e089e6808f16e49af929b076252ca01cc05d008d00c60188015013500c60718031003200546f48ded187e01c40528dd100a201d464a96610f6a1d7c01c808901ea361a01cc0151ba2354c042803880eb00540528dd100a237b46f480130f6a0bec3af8cd32936068c0948d872a7602246a94071802a559201cc1b71b5500c600a80390da202940184039806213740a38151136500c60a18015010e089c06682e500e2054403a8095065202740288c95110637a46a98d870c4a12a421786410f6a1d143af903b27563dd4a9d80af00720d8c275812f0d721af4018830d0a6a3a5a03ac087019a054403a80e3802a557a03ac5b5025601d4b38949a80e3021c3558070819b0054a154087802a32b2038c0151591012607a859a807701f45d0807080335644024803b0bc62cd40a6822700322bf454e880109520c24a7a864328b61eec3de8aeb060219cc3a5800f0529012601d85e3166a053400c850301ea008402483e9160a419402840498076178c59a814d0b720064afd80f500420ec432187bb0ce62bac20d9245165900ee00a8b24803357344d48b1d014a55a200ac0cd092a004c3da877b002a00642cd81c51f0e506c1954019819a004c3de874b0f6a1d7c3bd849500760124028843d088210ac0d584e101e600647c3854f06c20cac3698301018e442c0718087047a091c780946e8033012430a81c50c1a181c00a817d019a125402880190c76063ca2c83bf05c647b2079c0490c1a385c01d40878762021a071c049007610f41d884e1019a004c3de874b0f6a1d7c3bd849500a210ac7c3854f06560d843698301018e442c0c780879a0a345427481328093033404380130f6a1dec24a803b002a06342cd81af01c6038402492f106c24aa499b80f28093021c0b78049039e554a024c03b0356012400a818d0b3606bc070926d00261ed43af8019189a212461b8f9d00a106be0b7803b002a06342cd808700261ed43bd84952a1a0d8495489bb189906360e2816f892a004c3da877b0a9e0d8401d8f87010e0cac36993d3142d021e00987b50ef6125401d801500ea07142a78361010e543419580c70da5021e24a80130f6a1dec00a8075038a3e1c2a1808717b903ce626939d06020634693401981e606bc00c40f3802a535a04ec177199900ee06680150076027407995ad02dd03ce00987b50ef6125433485ed01e5027601d80130f6a1d143bd8495035e0f0c1b4866906f617b4153809c835f005403a8015092a004c3da877b038a3e1c6ac418f802a01d20b7c03b092a0054673878b126103ce00987b5092a0da41c7809c807700ec00a8d3e80770144a90829905ca004c3da87910ebe1dec24a81ab044e03cc4328d930a4e4aa41df8f6b00760d9410982dd05ea10eca8a40f380261ed43bd84951f0e364a00ac1ab031e05bc00a80cd00261ed40d5818f05f6247c07a87910ef6125466280f301ae169c1828cdc831f005406680130f6a12540de86d3039e03d40d781ab09b616ec095818e837b03d44da41af936a005406680130f6a125436981cf159a005406680130f6a125436981cf2d46033400987b50e8a40ec02840898952022200ac0cd00261ed43bd832b038a1e4462681ab0a4e12549548361053e16ec4ef81af09b60bfc00a41af802631340d584950f6a1dec9548361065607143c88527053e30dc07a8c1700261ed43a28051136a40ea0d5d4c70032004c3da877b092a06aca778f868357531c0d58019189a0bec4de95a516d906aea63801900261ed4183877b29de0caa06ac91d01a905de0bb86530502094495881770ca60a04125857d0d0e0bac0d581e70682097c33041ab866a207a0bbc3cd05d605dc02f83d30caa194407a808128e105de19a833303ce1a1c1328660814b067435293c88117034c92384a129510216236814d2c1e32544418d530c4a06ac31e87b50f761ef43a2875f0ce61d2c36a903d108a53b448085c309ce05dc05282f7010a022c6c392dd0d9e13dc93d83cb2a7506ae257897a834730fc22481a3035e01240d5932528d106de02889172cc506be0d79325159106be0248dd1035737bc6d58d530762188c20d891724b9068e3958d86833f37b46fd8d970ca2067c96093e8833f16a428d80f500ba05d4780949b042604a40288429033e356c5bd84d4833f004c3da875f1249066e2dc829903b20884a1f951c80bb0a64328805d1e210666abc8d04801f211436a903d082a003a0c8d3711b61005600a86a0817b005405e418d802a147a0bec0150f2505ee00a90ac82e700544ae416f802a36920b6c0151c1d059600a964e82c7005437f4157802a537a0a9c0151c15054600a957a828f0054a794145802a38a20a0c0150c2d04ee31589d08267134c913850e826300546e3412d85be47f207ac0f50b760ab41be84df06260c6a07ac0f500dd04ae00a92c2824b00841d8411181ae041e2d39340820b005432e40f981f20e6a007c84529da006c0bb800e815310b414793be813f49cc16c407fa8ba035c2548294809f39ac494402f8f320dfc1bc93350e5100b62dc801d9446)))) (q (q (ReplayFast.packedGroup 6 0x2632044c0050141021e0028df8810b00142d5407f800a17c203ec005088501d6002864680e300144a9406f800a532a035c0051b6901960028bf680bb001459b4055800a2ee2027c0051bb901260028d34808f00146ff4043800a357a01fc00519c500f60028db8807700146f04031800a3282017c0051b3100660028a66802b00146fe4013800a314a004c25b03fa0984a9a400580e200bc0188013001200140ba806e802700c401780152be201440048031005e005401d807100261ed401e821909c21ef43a5875f029a0064021870500de0764a2d8125007e11dc21a826309d20e4c09983bd01c20d6443b835e808701440048031005e01c400987b5007a08643af801902524ec407a803f8432027417d8307198e05d40218b6a807b00c4017801509c201c470684d0802b511c00480130f7a1d2c3da8791005e112403580710062006400a86511e0200f403285b90d56067c1d88049279a00fc04280d501f2211201fc4df2bb500f6004802f00d600c414c949b063e06c4a47943505aa1814027814e801300bc03580710062053400c863b070603d403e81c5007a0224355802100aa18e406187b50de200241848a6114ba01d4532400982ee1384004855d08aa22cc0a0403d806200bc038814d0c76582c9af803d074a13ec096403d80e20534018802f01ea01f49af960b0c7601ac00c84d11cd60b7c08486e7079a3fe412b824e805f01c401e8d7f006200bc04485b9029a00fc1d886430f6a1d1405a9433089d00fe017935f006100f6023803100e201ac01e802f011200fc2dc8fdb038a1aac02e8bb115fe365c048898a80bb16e40a6935f286e4a6c1d883610c861ed439887450b5a106c1f18050808f00c4038802f0112053461b8c170952190c3da87450b724d7c94d9583184900fe0a689d90c7e1ed43a28d93008e0142017c03f005e5904017807f007e00c4a2d89e8805f01fc01f803d00d600c400c802f0d56516c502807517b900bea98802f010e2ecc02e8bb6810f0254a98805d05fa3382017c02f02d22b1a03fc03f007a01c403583290062006403f86ab2c823e7c043409585fa3372043c14d17662dcc5c4852d01861ecc37c87b50f2201447b582e705662d6a03fc14d01861ed43de874b0f7619cc03e81c500aa0bec668952109520c240888087012a20e403f4087907e021a04ac7bb0ce6053404a80af1971021e0a680c30f7a1d2c3dd867300fe021c62480e51971021e04a8ce080ff335c0728cb680ab053406187bb0ce630dc6288c4d013602545ff403f80aa00c4043945b00fa07140a680710bc6030c3da86f1007e00f403580190156313403f945d0296041a03fc07100d600f401f803100aa178c043945b00fa071400c80ab1bf601c40358329007a00fc01880550bc6053406180870286516c03e81c5003202ac626807f2a620a943da80b50f56033c06d80d71bb6053406187b50e8a01ac19484a9089e02bc42b80c0815f223c14a407f8f6a1bc40a68c971be235546e9888700fd02ae0a680c30f761c6c3da9531065202ac62880af095204449a082a5016a40044bf40b5885e0142057cdd51bb240cc64740ab8156375c3838c908157050c06187bb0ce6025425480c30f7a1d2c3dd86730f6a311c4448d570222039204ac70701a24912043c0310bc600f400c894d287a280403ac7070169015601e80710032134402a95312b4226f46b1805d80ba2ad202ac07109a200c42d8802f09ca04aa01fc071007e13444e6403f829a01c406187bb0ce61c6c6bf803d006200642f18921190600fca2d80550daa36448198d8a80ab34e48198d3a807f006401e8c831242053406187bb0e364f5c8199490807b01c40358031029a006400a863b0556004c3dd87bd0ce61ac403a803d010e0b94780831f042600fc2e8825b012a03a45398d7f1242434c85c805500de067c08085df0bba12bc10284190156049a01fc03f0af1025603580871e020a6418f949b0ca200f403a80710062096c04a86930c0a4daa04ac63b042629cc00987b5038a06d403781db012a06245134095829a08ac1d881071849021ea23803d80e201d403580310032025403780870b72516c0bb807d038a105c057803d000902be00987b504325484088809d80261eec339814d18a23134042809baab21b52043c0130f6a1e443af865109a20a64780949b28b600fc0288221025204dc03e81db144e021c06a409580e20322044c07100dd021e9d894991b6501ae03580758bc600c2035c0710062006403a808727ca16e4035821d196101ae04a80130f7619cc0a68089189a32c401f806b03050226658945b012a0c040a1803f19ee014404a80130f7a1d2c3dd86730f6a1e443a2863b029a0354042904910963dcc0724087a8ce314203acbdf00e301c403a8927006101d601885e3003201440388075012a0294043808918a22f346268707188e04d4a2340898062178c04a80a500320c245328a6113ea1c1ca23813514b9021e04a80a50b52021c33a8c04810f05341d88c870c7a1ed43c8875f0e8a025405283290bc602241848a651466011c0434089989a277c60b826d24f501d601880510bc6006400987b50f2201d40028085011231446269477188d022602880130f6a1e443af82fb0602021c6998dfb14a23384a7f921c810f0c2404380a51a5651dc697408794c2) (q (ReplayFast.packedGroup 6 0x151429180bd210d021e009800105ae013c047849b254e27b4042c0f72ae604ea03fc013009e0c24047849b13364a9c51b40758026013c047849b11a601d403f84510bee10b4953927712b501fe009804f11a6023c24d87490e1600ec4bd40758026007c03a806300de023c24d85b900a210bc93d87490e861d343a286730dee1dc403f8a23130501fe009800111a6013c18482d7011e126c194859300f61f3448780e5121101ee027945d296252da03ac0130002013c17d891f11a60c2416b808f0936010c074889f051a4a9c2c2802d037623644588593216d01be0628012803f004c0628013009e0bec93b801f027d00f6268891e803f004c027830700020b5c00f93bf0e861d3437c86b30dee2d6c009804f011e126c14680f702765174ab98a80803f002c02784d100dd002eaee804e8003004c9928033007a010c000873f00f6019c05d808501310006009807508da00f402180e90066013c03f88d3010e0314042800100164344b37856721920e9c01181390212428400f80ef2101021e992801280ff004c03f9325010d01fe009803d008603a403f90c9018a01d4236847509fe433a043c03d008603a403a846d0329021601e81a1015901fe009808f007a010c07483ad1f82434410882092182095400040758026010c03f805f15da4c9403a407f802600f40279277078a013c1848013006649dc6d8807f007a010c07480851476178c51b858f21a102160099277007a00cc6d8804300fe03a42c990d080ff004c01e804f24ee0f7203ec309009d01d601980431b62061463e403d807a004c29e800b28d900f6009932500261924317804f001600f4037c2fb060e2d8a01ec0130016010c5a080130016013c17d804f123e00f45a9406d85f6013e036804f180901b6037806d0bc630fa036c013189a01b40628c37011e126c628841b2a320142037c043182e004c0368905018a30dc047849b290a1d0c3a7806f00e34994028406f80264c945e6406d80be3092027c013009e018c062806d0916013c0318b510026031402787ad00c604c45a38013018a01bc482804f02621eb4031805f05fa077c5429325039a16640858bbb01ee4402037c013009e0314098806300be2f5417e8b4280db004c0238b4a80c705dc0b1404f8026017c021804f120a03a40318c3f0bc64c9490b87990a464e44626806d180e273c6108db1151a2f0c0698593020501b6482805f008601b46078a8b18262f042c980f703d6042c884406d93be004c48280c5186e023c24d818b153a491c045874917922f2c38d86270b261704038856c80c7004c48280c5186e013c02f8043286e4c9460e8c0d13aa01bc5e3404f8026013c02180c527be332c9928c37120a03a44e689df0a86077c02f818b01a601b403190a10672423a036c18b01162f32027cc51120a010c074806d009e2a742cc8ad513bd01c6069818b248e1d343b986b308ea048a027c013120a031461b805f05ae013c5468991150601be0c5808a809f004c0628c37120a277c069804e80db010c60b40658026023c24d93ab00a1017e93b801280bb04f461b40578026023c32294a51339015654880930139013e281804301d2166418489050316068484c4049808626d2023c043008e03a402489b509e1012600980472596180c32486550ca6010c074808f0c164c941d792b10aae10040248e41009e4e0496d89b90429013e02f92ad07a9012694f8496808f4d74009932524ee180c324810b00a2023c26484fb00861a542798019008e13d408784f1289a0f5c730876c808f004c93b808f099213ec34a818100a60cd419c805f0d0e0ef49748699082211d402b931b07320d14ae440438182004a01fcb8312dd00f6009862b01ee0a34047849b01ae58b435786fb02463a0415a403b94324a9a019d21300250066acb8972802b13ec8f9401380260064019801505f600fa019c03300fd00c6291963e804341b489c814921950016010803127660012018d3b30042037403e400580fe01f4002803080670c1c0194005802a00140f2849b0b7a01bc019830300c900ce00a805480630054268402f886a01b200ac015014a025200ac09b00a200ec098804300ea00cc00280150a4e0efc0238049293600c4009828d007a00840178085085e0f8c399875b0e8e586c79d403d815e00f40449376807701440948131008600cc0028015077e01d4048803b004200bc47c912c807700ec057803d094a1dba023c301002500ce04a805118360294a2d85e3002a00cc038836100ba011c9af80a7009d011e00a8047010d01760cd805c80e31814b1f405d863e03f2019c6511c4a01c402e949b063e056405095f5006501762f1801528b6011e021804700ba1e1c0184071814a178ca2d808700e2029e0218075808e106c01d4071814a516c00a85b925364d7c1b0804f80860efc1f1872f0eba013c01d802f0ed200f200fc3a71076008c00f86d680cf0314052807109b2130c2908075018e458c308860d0c0e029c88584c3070a3e440bd809100ce0f0203ac19d014e031c19a910b070a0dcc8b192192a4601d2035d117021e454a027c04f241a01aa060c4c7011d02be01d84e9007902ae314927481432884167406980a601a200bc1df1fbe2a4400b809d9f76082484d409b8d5602560098301009100661848018800b00146f74091800a) (ReplayFast.packedGroup 6 0x3c0278043051a00b46bf805d080e00f46e7402d802600a43a686f70e861d3c0078043005e00b401ec0130036003c0478001008e0b5c02780d728ba0bec0e2848b1c4a16e4982959315a201441d78613019610bc02a858700f6057419982f119ad00be009801b009e00a4146801f001e00f406b8407010a00ba01ec01300521d0c3a7800f008600b693b80711ad500a6014802c805f49dc6d4402d8026003c00082d7009e010c64080d71ede49dc64240298026007c02892770086003c0148d7f1b4601747b74029801e013c0218f731b2209fc6b5401f8026010c007804f003e34f449f80d7005a3dbc014402d8026013c007800105ae31dc146893f008634f406b801b010a00a693b8d42803f1aac26880fb009d006e0078b3500361aaca74401b801e2cd435581f70026013c0078b350bc6023c24d82fb0d5653a41838a6d02e629e2007c00f00862bf4023802900362a5c00780431a7e004c014801b00de014c26885b9003a0144016801f001e010c6bf841b005e49dc01e8d6880a7004c01680470052006c54b801f001e010c0378d7f009e01b455c8cb3197e0c1c20d8b610b72014400e9277005e00f63c38db0805b004c007804300de35fc0478001008e00a400d8a9705ae31bc20d849b00a249dc63f951918f900a6009800f0086000416b804f136e004c027828d0052010c00f801b001e01bc6bf807d143e014493b9217144a148c1b64029801e010c4e683d900de010c023801b09ca389200dc00f0086006c014803d020100a6009805f0036003c021806f1afe000416b804f005a00f4014830913ca0a34028836d0a4e4f5a01ec00f008601bc0988063168100b600780431b0d006e00780431a7e004c00d9277001e010c6b74029801e010c6c2804e8037003c0218d87001e010c0378d7f0836006c00fc00f0086255200dc01b0b32013c0e7846d003e465402180f107c243741e680fe803f004c00d8599009e073c00082d7232a4e6c08491268037003c0218afc801f004c00082d7009e010c007806701b2035c469801b003e00b42dc801d019600f401488a511b222c420d8593237500f600f802d0036003c02780d7018e014401e805706c2014a02bc01300020b5c48485b9003a24ec314804f051a10bc047849b1f4a14b449e403d8026007c01685b900a20074027800f01ae234c03380d9018e023c24d8329007a0a34029836127561d243a187450ce61be43b889830b2618a43c3963101ca25b2029c5b900025794027855f0aae076c29c82fb123e3a4ca9c8335054100f6009801b0002013c00780d700ce174c16b808f0936243c527927712225464486402d805a003c02780d712f500b6009804f001e035c46981cf0b32006c047849b12865534028401f809e003c06b8067005a01b401e401b809e003c06b801b003d00b6021834d009d007e033804f05f6247c098889a8037004c0078001009e035c02180d905ae018c05d8051085e006c4a5938f0026013c469842f051a149ca0f87790cde49dc31588a88037004c027800105ae010c03180bb051a234c01688ff11b222c42c986291cd1003e009804f011e126c184801f00ea003c2dc801b00a6018c028842f014a49ec3a487430e9a1d1439086730dee1dc402b801d00fe2114274807924ee36c203cc0130b72174c00082d70b2601ec03c86d480ff16e42e9807f0026000416b804f1916374ca2e83bf038a564c192951080ff004c00082d700f651dc64640578026023c24d927b0e9a1bdc3a1842f0b72000416b805718e600b403d8d4c80af004c217804f1ee61d0c3a687450dee1dc493b80130e9e16e42e9800105ae023c24d801d00ae01ec63884e901a2143202bcdb124ca31d200ec01d0025014e00985b9011e014c93b8a230026000416b804f13de36c41468085277d014e0098001008603a4af285d305ae15842c981fd020627c42e085d121cd006e009804f0036015c029807f00a200b44d18f73085e268465e874280ff004c2dc804f00c601447b9842f005a1d0c3a6807f15c9015e00985b9011e126c02b80a500a210bc93d802d0e861d3458a807f8dee01ea02bc0570001014e00d841b00a216e40278f73085e1d243a1874d0e261bdca2e807b038a157c568836107c62c9a00dc01300020b5c0278993014a018c028802d15522a8c5578f73137e2ab2007c01300ea007c027800105ae023c24d80b529c201fc0528063010e003c50a801300c6013c047849b29c22c9493b874d0dee517400d841b15d5006e052804f12f202a42938b16801f004c00f807f014a018c0278075011e126c05a94e1010e1d143b88b250e9219cc183800f002649dc03a80b500020b5c5598013009e023c24d94e10e9a1bdca2e854501522c22007c01324ee000416b808f009e126c021832921ba17742f08b0d289a0f848938533232a014c495920103a60724007963300360d9c05f8aa2810f004c3a4870b011e013c24d803b010e022493b8dab010b004c3a686f7009e0aa435987430df2023c24d80848113004c00082d71929021e009800105ae013c1468c9480ff004c027808f093601d405a94e10e921c2c184800105ae01fc1468993007627b203fc013009e023c24d8075016a53843a686f70d661d0c37c82a924ee004c000804301d2013c184808f008e0b5c322807f010e264c4cf80a901ee))) (q (ReplayFast.packedGroup 6 0x4bec00a40058006016402d800d000a002c00c80158002004c00a8a0700460f840b284c708b60eea011c0130a3649dc00093191e420b6450380b704ae0b5200cc01f22ce08248ca40058032004c002800d234247641048003002a18c4a5288d3004e050c01282bf222204548a7882702aa396c8338023226e00ac33c867b02f202c403993431b85009e00088d3034e231c8a74025a342234c1558143004a396c8338023005619e433d92e126864d240f6807722ea06a43ce40258026057c012914f098e04848eb402580260114318944d2a7e1214b5640239cb6419c0158060801b004c002805b00060054011825500320b0415e9111001a475408a84c7229e03a40b0815f02aa050c0828e5b20ce44dc12d91c3006a45d4b3685b91c85008e002800304aa004c8ec805b00b2234c10791752cda390c09c92770b720046008929b1c2500368eb811922210016006800503fe0aac00c400580260014006820500b2000c00c82ab289a03a401184c1004e0f848ca8025230e0ed4726867925c21f9c0f94025800209a40128532804f004c01184c1289a18c402d8059004e46543cc8031009a116c1d484850282462c96b89a708164632018c3b52a9e0e9a013c01309825134318805b00b23c8405c80b702ae3c442a98e128047004c10288d3003618c402d805900460f8479085cf02ad008e00081a5004d001600682050006008c46980130002131c002801500621f040ff4031a326046498c90fa804f464c09091428047004c00084c70a36016c02c8003002a397c20e81b9140e41441dd400d8026000c0068005098e146c011966d004e234c009851b2cda08448dd4027a372046498c9104804b15f44c7400d801a008e005821104164652006c003001a0f84009804b002a016c02c927707760ed4322944d01d6055c29b83a6801b004c001800d002a09a402d8059002246ec09c80230bc649dc2a98b350bae46f4012927902ae051432283b8804b00040ec898e8047012c72f81df27360e440da928101d9003602d8211001a46ec008c013036659b42a98375002218b40ab92788023004c0d9804b2722009c3188156801b0004009801500b601641dd91bb076a1914260966d1c86566c2dc82b92536054a001c00321ba0034005803d2186178c12a90b10406077c852400d8002000c86e8289218600f44c74003802600449b89655006211b486e800b007a430c00184ff21b600340284011acaa004c0008011006211b400a809f09fd0046018846d21ba39e400a800b006e00f486f90c30006004401190d50ac637dc2cc8de680470e9c011816d0219004600990dd001600f4861800321b600c4841801108e2436426483ad007e00940414037a1ba002c12c803d218500c6009927721ba00dc01e90c300060104018858f1b55010600089651a0a00fc84a81931b4d00fe00081a4807b08441068fc3079a429201bc01324ee00040cc4031802612fc0c8400d89d2002c6e885991bbd000e2f18013001a14dc3168002801b004c000800d1f86437400a92771afa095432284c92162566c0d28209212a234c4d89317014244ea006c0011cf20a24b4a85b9001a58fc2af86130c0a01040a99404805f0004a29402d8982004a010c013095649dc603401f803e46ec10792fb1ff9007e101820125f6407200ed4a50025006e93980128033000416c8015802649dc91984c900a2006c00c80148037004c00d90151dae007200dc01f22a6006c8f88117023a445c86580b326320014b1d401b803e006c03592fb2195006e00980010982131c00d92b1003e454c98c963d2196059c010805d032605c200fc01f00533b5c009401f8026000497d83c92196445c08991f10992069200ec001003a454c00d81a4803b004c02c8121023653f48f890cb09822c3200dc0130992004c90891f10c96006c8658b0d222e046497d90148037047c08990150792445a00bc00127c9003e00094c680170004ab4400785b2000602783090052004c00d800b009e0004003801d011e126c0cb88b88017178c355801e8003004c00082d7003a003c0278309135a1aac4f94007800e006c143801d0015001e009808f002e0eb400082d7138e4ac493b8043003a03a400789b50036001c2f18ccb0d56039c0ef907d214a428ca6180368053010c00e9419009d005e00b8013018a007450640178052005c00dc01d001e508c02740178026000419c8043018a0074074801b009e178c143834d002d00a6021801d01d2006c0248fb0803f007416d804e803b004c0628013003a018c0238b4b001e122a00ec02d009e00a406b801f0036037c00e86ab0bc632b2016c043003a1aac02784d11c9500a6009801d0bc6023c027849b0052061c17d81e5123d00a6355801d8026007c00d800f009e010c014895112de00744bb81cf24ee258404b8984803b00a4027802d0dde1bd439a801d09a20fb200ec01300020b5c00789130086254402785b900a20074032842f12fe0d8401894b6805b004c027800105ae003c0148913051a1f744b7804312a2007c0a1830711ca16e4028801d085e25fc314802d0e8601941b092772c7e00fc4c2852304f900b6314801b03d610bc2dc804f051a1d7437c807b296e02ac15b80cf01b614bc298817f014601a435d808d276100a6009800f00020b5c64f80290e9a1bdc3a1801f0036) (q (ReplayFast.packedGroup 4 0x64c00b80270b3200440009437187d00460218c37035a0082000c01d002e00340078025002630dc0118193004e1664008802900860004606402983263014a7687710e8a49ec02840278086003c00e800d213203a4001829314d1009600693f300470034015401d801a314200ac01d186d003602f83010086001401a8027004a00dc02284a10016007400a8f6f0e921d1438587710076008c006803d2542014200fc19306623a5200cc4ab00b9001e0228010800b00141558006802f004c01f4011800e00160148004801b003ca2d801680130bc40288129108d0016019800b008e01040168005006e00d4013802b00620a3431580f72c5a1bec15b81eb003100160f88301188e026417c800917c5000e005804300064bec0088003000a00341f0801f1fe1004600192fb0006001412a80108003000401c404b80022512024c0011961004e9b88012808f48cc00940458c62004a020c4c7002500f60008ce6806f00046824035800233da018c001126100ae0008bf8804f00046364025800234ca011c0011a4900660008d2a802b000468d4011801a59b47f8900d041a4072006c01324ee003400a8e43079a16e434881390021005697d901d1fe2083412a900c801b003400f92fb1fe1003600683cd0d21003600692fb203a3ff4103900c801b) (ReplayFast.packedGroup 3 0x4b2a800e8003000401883ff0003010c001800101ae00ba001c05f0056000c0378c3700020014612830f0326012414c8008800b002c5e68c250056001c61b4003800a000a005c043003206b460340078326056c028400398a2010c00089b5001e010c0008003186e031c60b802b001612ac13a801f0836301427180810095000e00d8bcc8003010c000800f004a194400e800d0016001c6238c3f0b2631342e885c121ce03a414b945b000629a461b4007800e140c005801d0b3200340158193007e009a003c00d000e0052000c00b001a00740118013186e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37423 : (runProg 6 (evenMask 217) (s37423,get4 s37423 0) p37423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h76 h84 h87 h90 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z6816 u116 116),(R u1 Z3 1)⟩,⟨Z973,Z4974,(R (R Z7810 u104 104) u116 116),Z973⟩,⟨(R Z1976 u104 104),(R Z5370 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),Z5954,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z293,Z4683,(R Z7043 u28 28),Z293⟩,⟨(R u87 Z1210 87),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2222,Z5470,Z2222,Z2222⟩,⟨Z3357,Z6168,Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4796 u76 76) u90 90),(R Z7213 u116 116),Z519⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5158 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z5622,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3606,Z6424,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z723 7),(R Z4896 u76 76),(R (R Z7529 u28 28) u116 116),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),Z5245,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2661 u116 116),Z5774,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3782,Z6652,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4303 u90 90),(R Z6879 u116 116),(R u65 Z31 65)⟩,⟨Z1054,(R Z5008 u117 117),Z1054,Z1054⟩,⟨(R Z2052 u36 36),(R Z5387 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3020 57),(R Z5990 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4737 u76 76),(R Z7085 u28 28),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5089 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,(R (R Z5508 u63 63) u127 127),Z2246,Z2246⟩,⟨Z3417,Z6236,Z3417,Z3417⟩⟩,⟨⟨Z564,(R Z4828 u76 76),Z7268,Z564⟩,⟨(R u87 Z1581 87),(R Z5180 u84 84),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5640,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3645,(R Z6476 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4916 u84 84),(R Z7583 u104 104),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u100 Z1794 100),Z5296,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2689 u36 36),(R Z5798 u117 117),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3827,Z6708,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4419 u63 63) u127 127),Z6897,(R u65 Z64 65)⟩,⟨Z1114,(R Z5033 u109 109),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R (R Z5408 u90 90) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6040,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4758 u76 76) u84 84),(R Z7118 u28 28),(R u65 Z430 65)⟩,⟨Z1375,(R Z5110 u84 84),Z1375,Z1375⟩,⟨(R u100 Z2276 100),Z5548,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3469,Z6304,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z4857 u76 76),(R Z7401 u28 28),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5198 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z5720,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R Z6528 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),Z4935,(R Z7632 u116 116),(R u65 Z856 65)⟩,⟨Z1885,(R Z5317 u90 90),Z1885,Z1885⟩,⟨Z2826,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2826,Z2826⟩,⟨Z3866,(R Z6738 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4567,(R Z6972 u28 28),(R Z164 u36 36)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2180,Z5433,Z2180,Z2180⟩,⟨Z3318,Z6108,Z3318,Z3318⟩⟩,⟨⟨Z473,(R Z4778 u76 76),Z7167,Z473⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5140 u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),(R (R Z5585 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z6368,Z3522,Z3522⟩⟩,⟨⟨Z691,(R Z4873 u76 76),(R Z7486 u116 116),Z691⟩,⟨Z1712,Z5225,Z1712,Z1712⟩,⟨Z2613,(R Z5753 u109 109),Z2613,Z2613⟩,⟨Z3737,(R Z6584 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R Z913 u84 84),Z4953,(R (R Z7739 u28 28) u116 116),(R Z913 u84 84)⟩,⟨Z1937,(R Z5338 u90 90),Z1937,Z1937⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z5852 u63 63) u127 127),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z6783 u28 28),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4231,Z6825,(R u1 Z7 1)⟩,⟨Z980,(R (R Z4978 u63 63) u127 127),(R (R Z7846 u104 104) u116 116),Z980⟩,⟨(R u7 Z1987 7),(R (R Z5374 u90 90) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z5966,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4705 u63 63) u127 127),Z7054,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5077 u84 84) u90 90),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2230,(R (R (R Z5487 u63 63) u109 109) u127 127),Z2230,Z2230⟩,⟨Z3375,Z6184,Z3375,Z3375⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4802 u76 76),(R Z7225 u116 116),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2463,(R Z5627 u109 109),Z2463,Z2463⟩,⟨Z3611,Z6436,Z3611,Z3611⟩⟩,⟨⟨Z770,(R Z4901 u76 76),Z7542,Z770⟩,⟨Z1755,(R (R Z5267 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2665,(R Z5779 u117 117),Z2665,Z2665⟩,⟨Z3789,Z6664,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4331,Z6885,Z35⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R Z2056 u36 36),(R (R Z5394 u90 90) u109 109),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3033 57),Z6004,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4742 u76 76),Z7092,(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5095 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,Z5516,Z2254,Z2254⟩,⟨Z3427,Z6252,Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z4833 u76 76),Z7287,Z599⟩,⟨Z1606,(R Z5184 u84 84),Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z5644,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z6492,Z3661,Z3661⟩⟩,⟨⟨Z811,(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7589 u28 28),Z811⟩,⟨(R u100 Z1846 100),(R (R Z5302 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5804,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3833,Z6715,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4447,Z6903,(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),Z5039,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,(R (R Z5412 u90 90) u117 117),Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),Z6052,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z443,(R (R Z4762 u76 76) u84 84),(R Z7130 u28 28),Z443⟩,⟨Z1384,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨(R u100 Z2285 100),(R Z5559 u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3489,Z6324,Z3489,Z3489⟩⟩,⟨⟨Z657,(R Z4861 u76 76),(R Z7413 u28 28),Z657⟩,⟨(R u1 Z1666 1),(R Z5203 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5728 u109 109) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3712,(R Z6548 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z873,(R Z4939 u90 90),(R Z7651 u28 28),Z873⟩,⟨Z1895,(R Z5322 u90 90),Z1895,Z1895⟩,⟨(R (R Z2849 u23 23) u63 63),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,⟨(R Z3975 u76 76),(R Z6746 u116 116),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4591 u109 109),Z6988,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5057 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2187,Z5438,Z2187,Z2187⟩,⟨Z3322,Z6120,Z3322,Z3322⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4783 u63 63) u76 76) u127 127),Z7184,(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5146 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2402,Z5608,Z2402,Z2402⟩,⟨Z3546,Z6380,Z3546,Z3546⟩⟩,⟨⟨(R Z701 u94 94),(R Z4883 u76 76),Z7497,(R Z701 u94 94)⟩,⟨Z1729,Z5229,Z1729,Z1729⟩,⟨Z2629,(R Z5757 u117 117),Z2629,Z2629⟩,⟨Z3755,Z6598,Z3755,Z3755⟩⟩,⟨⟨Z917,(R Z4958 u109 109),(R Z7753 u28 28),Z917⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5343 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R Z4107 u117 117),Z6793,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4251 u63 63) u127 127),(R Z6837 u116 116),(R u1 Z14 1)⟩,⟨Z989,Z4984,Z989,Z989⟩,⟨(R u7 Z1995 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z5974,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7069,(R u7 Z308 7)⟩,⟨(R u57 Z1244 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2237,(R (R Z5493 u63 63) u127 127),Z2237,Z2237⟩,⟨Z3382,(R Z6196 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R Z4809 u76 76) u117 117),(R Z7243 u104 104),Z548⟩,⟨Z1554,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1554,Z1554⟩,⟨(R (R Z2480 u46 46) u64 64),Z5632,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3632,Z6448,Z3632,Z3632⟩⟩,⟨⟨Z776,(R (R Z4905 u84 84) u90 90),(R Z7555 u116 116),Z776⟩,⟨Z1763,Z5274,Z1763,Z1763⟩,⟨Z2671,(R Z5783 u117 117),Z2671,Z2671⟩,⟨Z3803,(R Z6676 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4367 u63 63) u127 127),Z6889,(R u1 Z39 1)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z5398 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),Z6016,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u76 76),(R Z7102 u104 104),(R u1 Z398 1)⟩,⟨Z1359,(R Z5099 u84 84),Z1359,Z1359⟩,⟨(R Z2263 u36 36),(R (R Z5520 u63 63) u127 127),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3437,Z6272,Z3437,Z3437⟩⟩,⟨⟨Z621,(R (R (R Z4837 u63 63) u76 76) u127 127),Z7294,Z621⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2522 57),Z5650,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3672,Z6506,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z823 1),Z4924,(R Z7593 u28 28),(R u1 Z823 1)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5308 u117 117),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2809 126),(R (R Z5810 u63 63) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3854,Z6720,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4515,Z6918,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),Z5044,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5416 u63 63) u90 90) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6076,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z452,(R (R Z4766 u76 76) u84 84),(R (R Z7135 u28 28) u116 116),Z452⟩,⟨Z1391,(R Z5120 u84 84),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5571 u63 63) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R Z6342 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u30 Z664 30),(R Z4865 u76 76),(R Z7447 u28 28),(R u30 Z664 30)⟩,⟨(R u65 Z1694 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2593,Z5741,Z2593,Z2593⟩,⟨Z3718,(R Z6556 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z882,(R (R Z4944 u90 90) u109 109),(R (R Z7695 u28 28) u116 116),Z882⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5329 u90 90),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z5842 u63 63) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z3995 u76 76),Z6753,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4635 u109 109) u117 117),(R (R Z6999 u28 28) u116 116),Z247⟩,⟨Z1197,(R Z5062 u84 84),Z1197,Z1197⟩,⟨Z2196,Z5455,Z2196,Z2196⟩,⟨Z3328,(R Z6130 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z493,(R (R Z4788 u76 76) u90 90),Z7198,Z493⟩,⟨(R Z1496 u94 94),(R Z5150 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,(R Z5613 u117 117),Z2412,Z2412⟩,⟨Z3564,(R Z6394 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z4887 u76 76),Z7508,(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),Z5233,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2651,(R Z5763 u109 109),Z2651,Z2651⟩,⟨Z3759,(R Z6612 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z941,(R Z4962 u117 117),(R (R Z7759 u28 28) u104 104),Z941⟩,⟨Z1960,(R Z5347 u90 90),Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R Z5863 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4137 u84 84),(R Z6801 u104 104),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4283 u90 90) u109 109),(R (R Z6846 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R Z1046 u23 23),Z4988,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2038,(R (R Z5382 u90 90) u109 109),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5982,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4733 u76 76) u84 84),(R Z7080 u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R (R Z5085 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z5500,Z2241,Z2241⟩,⟨Z3388,(R Z6216 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z555,(R Z4817 u76 76),(R Z7253 u28 28),Z555⟩,⟨(R (R Z1577 u23 23) u63 63),(R Z5175 u84 84),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5636,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3639,Z6460,Z3639,Z3639⟩⟩,⟨⟨Z782,(R Z4911 u84 84),(R Z7562 u116 116),Z782⟩,⟨(R Z1787 u36 36),(R (R Z5284 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2679,(R (R Z5788 u63 63) u127 127),Z2679,Z2679⟩,⟨Z3818,(R Z6688 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4401,Z6893,(R u1 Z44 1)⟩,⟨Z1106,Z5024,Z1106,Z1106⟩,⟨(R u57 Z2099 57),(R Z5403 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u127 127),Z6028,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4750 u63 63) u76 76) u127 127),Z7106,(R u65 Z422 65)⟩,⟨Z1369,(R Z5105 u84 84),Z1369,Z1369⟩,⟨(R u100 Z2270 100),(R Z5538 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3445,(R Z6288 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4853 u76 76),(R (R Z7357 u28 28) u104 104),(R (R Z646 u69 69) u79 79)⟩,⟨Z1649,(R Z5193 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z5712,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z6516 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),Z4931,(R Z7623 u104 104),(R u65 Z847 65)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5312 u63 63) u127 127),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),(R (R Z5816 u63 63) u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,Z6733,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R Z4539 u117 117),(R Z6949 u28 28),Z141⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5048,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2166,Z5425,Z2166,Z2166⟩,⟨(R u126 Z3205 126),(R Z6084 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,(R Z4771 u76 76),(R Z7163 u104 104),Z459⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5124 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R (R Z5580 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z6356,Z3506,Z3506⟩⟩,⟨⟨Z682,(R Z4869 u76 76),(R Z7452 u28 28),Z682⟩,⟨(R u65 Z1701 65),Z5216,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3727,(R Z6568 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z897,(R (R Z4948 u90 90) u117 117),(R (R Z7725 u104 104) u116 116),Z897⟩,⟨Z1924,(R Z5334 u90 90),Z1924,Z1924⟩,⟨Z2888,(R Z5847 u117 117),Z2888,Z2888⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z6762 u116 116),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨Z269,(R Z4659 u117 117),(R Z7036 u116 116),Z269⟩,⟨(R Z1203 u23 23),(R Z5067 u84 84),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2212,Z5462,Z2212,Z2212⟩,⟨Z3351,(R Z6152 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z514,(R (R Z4792 u76 76) u90 90),(R Z7205 u28 28),Z514⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5154 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z5618,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3572,Z6408,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R Z4892 u76 76),(R Z7520 u116 116),(R u7 Z716 7)⟩,⟨Z1744,(R Z5239 u109 109),Z1744,Z1744⟩,⟨Z2657,(R Z5770 u117 117),Z2657,Z2657⟩,⟨Z3775,(R Z6634 u104 104),Z3775,Z3775⟩⟩,⟨⟨Z958,Z4968,(R (R Z7764 u28 28) u116 116),Z958⟩,⟨(R Z1972 u104 104),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5868 u63 63) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4163 u84 84),Z6807,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4187 u63 63) u84 84) u127 127),Z6817,(R u1 Z4 1)⟩,⟨Z974,(R Z4975 u117 117),(R Z7817 u116 116),Z974⟩,⟨(R u7 Z1981 7),(R Z5371 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z5956,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4689 u63 63) u127 127),(R Z7048 u104 104),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1212 87),(R (R Z5073 u84 84) u90 90),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2224,(R (R Z5472 u63 63) u127 127),Z2224,Z2224⟩,⟨Z3359,Z6172,Z3359,Z3359⟩⟩,⟨⟨Z535,(R (R Z4797 u76 76) u90 90),(R Z7217 u28 28),Z535⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5160 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,Z5623,Z2454,Z2454⟩,⟨Z3608,Z6428,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z7530 u28 28),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),(R (R Z5246 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2662 u116 116),Z5776,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3783,(R Z6654 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4309 u63 63) u90 90) u127 127),Z6882,(R u65 Z32 65)⟩,⟨(R u87 Z1060 87),(R (R Z5011 u63 63) u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R Z2053 u36 36),(R Z5388 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3021 57),(R Z5992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4738 u76 76),Z7088,(R u7 Z341 7)⟩,⟨(R u30 Z1293 30),(R Z5091 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2248,Z5511,Z2248,Z2248⟩,⟨Z3422,Z6240,Z3422,Z3422⟩⟩,⟨⟨(R Z569 u28 28),(R Z4829 u76 76),Z7279,(R Z569 u28 28)⟩,⟨(R u87 Z1584 87),(R Z5181 u84 84),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2507,Z5641,Z2507,Z2507⟩,⟨Z3647,Z6480,Z3647,Z3647⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z4917 u84 84) u117 117),Z7584,(R (R Z808 u72 72) u79 79)⟩,⟨(R u100 Z1799 100),(R (R Z5297 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2692 u36 36),Z5799,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3828,(R Z6710 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4431,Z6898,(R u65 Z65 65)⟩,⟨Z1115,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1115,Z1115⟩,⟨(R u121 Z2123 121),(R Z5409 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6044,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4759 u76 76) u84 84),(R Z7123 u104 104),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z5111 u84 84) u117 117),Z1377,Z1377⟩,⟨(R u100 Z2279 100),Z5549,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3470,Z6308,Z3470,Z3470⟩⟩,⟨⟨Z652,(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z7406 u104 104),Z652⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5199 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2560,Z5722,Z2560,Z2560⟩,⟨Z3707,Z6530,Z3707,Z3707⟩⟩,⟨⟨Z859,(R (R Z4936 u63 63) u127 127),(R Z7638 u104 104),Z859⟩,⟨Z1888,(R Z5318 u90 90),Z1888,Z1888⟩,⟨Z2828,(R (R Z5828 u109 109) u117 117),Z2828,Z2828⟩,⟨Z3868,(R Z6743 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4575 u117 117),Z6976,(R Z165 u36 36)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5054,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2183,Z5434,Z2183,Z2183⟩,⟨Z3319,Z6112,Z3319,Z3319⟩⟩,⟨⟨Z484,(R Z4779 u76 76),(R Z7168 u116 116),Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5142 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R (R Z5586 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z6370,Z3524,Z3524⟩⟩,⟨⟨Z693,(R Z4874 u76 76),Z7490,Z693⟩,⟨Z1717,Z5226,Z1717,Z1717⟩,⟨Z2619,Z5754,Z2619,Z2619⟩,⟨Z3738,Z6588,Z3738,Z3738⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4955,(R Z7740 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z5854,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4091 u109 109),(R Z6788 u104 104),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4239 u117 117),(R Z6829 u28 28),(R u1 Z9 1)⟩,⟨Z982,Z4981,(R Z7849 u116 116),Z982⟩,⟨(R u7 Z1990 7),(R Z5375 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z5968,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4707 u63 63) u127 127),Z7055,(R Z298 u69 69)⟩,⟨Z1235,(R (R Z5078 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2232,Z5489,Z2232,Z2232⟩,⟨Z3376,Z6188,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4803 u76 76),Z7227,(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5165 u84 84) u109 109),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2472,(R Z5629 u109 109),Z2472,Z2472⟩,⟨Z3613,Z6440,Z3613,Z3613⟩⟩,⟨⟨Z771,(R (R (R Z4902 u63 63) u76 76) u127 127),(R Z7547 u104 104),Z771⟩,⟨Z1756,Z5268,Z1756,Z1756⟩,⟨Z2667,Z5780,Z2667,Z2667⟩,⟨Z3799,(R Z6666 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4339 u109 109),Z6886,(R u1 Z36 1)⟩,⟨(R u30 Z1078 30),Z5016,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2083,(R (R Z5395 u90 90) u109 109),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6008,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R (R Z4743 u76 76) u109 109),(R Z7093 u116 116),Z387⟩,⟨Z1341,(R Z5096 u84 84),Z1341,Z1341⟩,⟨Z2255,(R Z5517 u117 117),Z2255,Z2255⟩,⟨Z3428,Z6260,Z3428,Z3428⟩⟩,⟨⟨Z609,(R (R Z4834 u76 76) u117 117),(R Z7288 u116 116),Z609⟩,⟨(R u30 Z1608 30),(R Z5185 u84 84),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2516 57),(R (R Z5646 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,(R Z6494 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),(R Z4921 u90 90),(R Z7590 u28 28),(R u1 Z814 1)⟩,⟨(R u100 Z1848 100),Z5304,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5806 u63 63) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3835,Z6716,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4465 u63 63) u127 127),Z6905,(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),Z5040,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2145,(R (R Z5413 u90 90) u117 117),Z2145,Z2145⟩,⟨(R Z3120 u128 128),Z6056,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z444,(R (R Z4763 u76 76) u84 84),(R (R Z7132 u28 28) u104 104),Z444⟩,⟨Z1388,(R Z5116 u84 84),Z1388,Z1388⟩,⟨(R Z2291 u76 76),(R (R Z5562 u109 109) u117 117),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3491,Z6328,Z3491,Z3491⟩⟩,⟨⟨(R u30 Z658 30),(R Z4862 u76 76),Z7419,(R u30 Z658 30)⟩,⟨(R u1 Z1672 1),(R (R Z5204 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3713,(R (R Z6550 u28 28) u104 104),Z3713,Z3713⟩⟩,⟨⟨Z875,(R Z4941 u90 90),(R Z7676 u116 116),Z875⟩,⟨Z1897,(R Z5324 u90 90),Z1897,Z1897⟩,⟨(R (R Z2850 u23 23) u63 63),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,⟨(R (R Z3979 u76 76) u84 84),Z6749,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4603,(R Z6994 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5058 u84 84),Z1193,Z1193⟩,⟨Z2188,Z5440,Z2188,Z2188⟩,⟨Z3323,Z6124,Z3323,Z3323⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4784 u76 76) u90 90),Z7188,(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1455 30),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2405,Z5610,Z2405,Z2405⟩,⟨Z3547,(R Z6382 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z702 u94 94),(R Z4884 u76 76),(R Z7499 u116 116),(R Z702 u94 94)⟩,⟨Z1730,Z5230,Z1730,Z1730⟩,⟨Z2632,Z5758,Z2632,Z2632⟩,⟨Z3756,Z6600,Z3756,Z3756⟩⟩,⟨⟨Z926,Z4959,(R Z7755 u28 28),Z926⟩,⟨Z1956,(R (R Z5344 u90 90) u109 109),Z1956,Z1956⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z5860,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨Z4111,Z6794,Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4275 u90 90),Z6838,(R u1 Z15 1)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5379 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z5976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4725 u63 63) u127 127),(R Z7072 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z5494,Z2238,Z2238⟩,⟨Z3384,Z6200,Z3384,Z3384⟩⟩,⟨⟨Z550,(R Z4810 u76 76),Z7244,Z550⟩,⟨Z1556,(R Z5172 u84 84),Z1556,Z1556⟩,⟨Z2484,Z5633,Z2484,Z2484⟩,⟨Z3633,Z6450,Z3633,Z3633⟩⟩,⟨⟨Z777,(R Z4906 u84 84),(R Z7557 u104 104),Z777⟩,⟨Z1765,Z5275,Z1765,Z1765⟩,⟨Z2673,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2673,Z2673⟩,⟨Z3805,(R Z6680 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4383,Z6890,(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5020 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R Z5400 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3058 121),Z6020,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4747 u76 76) u117 117),Z7103,(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u36 36),Z5532,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3439,(R Z6276 u104 104),Z3439,Z3439⟩⟩,⟨⟨Z623,(R Z4849 u76 76),Z7316,Z623⟩,⟨Z1637,(R Z5190 u84 84),Z1637,Z1637⟩,⟨(R u57 Z2524 57),(R (R Z5651 u63 63) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3674,Z6508,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z840 65),Z4926,(R Z7594 u28 28),(R u65 Z840 65)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2812 126),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3858,(R Z6721 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4523 u109 109),Z6919,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5045,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6078,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z453,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),Z7144,Z453⟩,⟨Z1392,(R Z5121 u84 84),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5576 u63 63) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6348,Z3501,Z3501⟩⟩,⟨⟨(R u30 Z669 30),(R Z4866 u76 76),(R (R Z7448 u28 28) u104 104),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),Z5208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R (R Z5742 u63 63) u127 127),Z2596,Z2596⟩,⟨Z3719,(R Z6560 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z884,(R Z4945 u90 90),(R Z7696 u28 28),Z884⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z5330 u90 90),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z2878,(R Z5843 u117 117),Z2878,Z2878⟩,⟨(R Z4007 u76 76),(R Z6754 u28 28),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨Z259,(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7000 u28 28),Z259⟩,⟨Z1198,(R Z5063 u84 84),Z1198,Z1198⟩,⟨Z2198,Z5457,Z2198,Z2198⟩,⟨Z3335,Z6136,Z3335,Z3335⟩⟩,⟨⟨Z496,(R (R Z4789 u76 76) u90 90),(R Z7200 u116 116),Z496⟩,⟨(R Z1497 u94 94),(R Z5151 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2423,Z5614,Z2423,Z2423⟩,⟨Z3568,Z6400,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z7512 u28 28),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),(R (R Z5234 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2652,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2652,Z2652⟩,⟨Z3760,Z6620,Z3760,Z3760⟩⟩,⟨⟨(R Z942 u23 23),Z4963,(R (R Z7760 u28 28) u104 104),(R Z942 u23 23)⟩,⟨Z1968,(R (R Z5348 u90 90) u117 117),Z1968,Z1968⟩,⟨(R u57 Z2945 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4139 u84 84),Z6802,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u90 90),(R Z6847 u28 28),(R u65 Z21 65)⟩,⟨(R Z1047 u23 23),Z4989,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2044,(R Z5383 u90 90),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),Z5984,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4734 u76 76),Z7082,(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5086 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z5502 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3390,Z6220,Z3390,Z3390⟩⟩,⟨⟨Z557,(R (R Z4818 u76 76) u109 109),(R (R Z7255 u28 28) u116 116),Z557⟩,⟨(R (R Z1578 u23 23) u63 63),(R Z5176 u84 84),(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R Z2503 u128 128),(R (R Z5637 u63 63) u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3641,Z6464,Z3641,Z3641⟩⟩,⟨⟨Z783,(R Z4912 u84 84),(R Z7566 u116 116),Z783⟩,⟨(R Z1788 u36 36),(R Z5290 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,(R Z5793 u109 109),Z2681,Z2681⟩,⟨Z3823,Z6692,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4405 u117 117),Z6894,(R u1 Z45 1)⟩,⟨Z1108,Z5026,Z1108,Z1108⟩,⟨(R u57 Z2102 57),(R Z5405 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z6030,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4751 u76 76) u84 84),Z7107,(R u65 Z424 65)⟩,⟨Z1370,(R Z5106 u84 84),Z1370,Z1370⟩,⟨Z2271,(R (R Z5541 u63 63) u127 127),Z2271,Z2271⟩,⟨Z3446,Z6292,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z4854 u76 76),(R Z7358 u28 28),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1653 u94 94),(R Z5194 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2542 121),(R Z5713 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,Z6520,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),Z4932,(R (R Z7625 u104 104) u116 116),(R u65 Z851 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5313 u90 90),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),(R Z5818 u109 109),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,Z6734,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z158,Z4543,Z6953,Z158⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5049,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2171,Z5426,Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z6092,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z460,(R Z4774 u76 76),(R Z7164 u104 104),Z460⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5125 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),(R Z5581 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,Z6358,Z3517,Z3517⟩⟩,⟨⟨Z683,(R Z4870 u76 76),(R (R Z7481 u104 104) u116 116),Z683⟩,⟨(R u65 Z1703 65),(R (R Z5221 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),Z5750,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3732,Z6572,Z3732,Z3732⟩⟩,⟨⟨Z909,(R Z4949 u90 90),Z7727,Z909⟩,⟨Z1925,(R Z5335 u90 90),Z1925,Z1925⟩,⟨Z2897,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2897,Z2897⟩,⟨(R Z4027 u76 76),Z6764,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨Z270,Z4667,Z7038,Z270⟩,⟨(R Z1205 u23 23),(R Z5068 u84 84),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2213,(R (R Z5463 u63 63) u127 127),Z2213,Z2213⟩,⟨Z3352,Z6160,Z3352,Z3352⟩⟩,⟨⟨Z515,(R (R Z4793 u76 76) u90 90),(R Z7210 u104 104),Z515⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5155 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5619,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3574,(R Z6410 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4893 u63 63) u76 76) u127 127),Z7521,(R u7 Z719 7)⟩,⟨Z1746,Z5240,Z1746,Z1746⟩,⟨Z2658,Z5771,Z2658,Z2658⟩,⟨Z3776,(R Z6636 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u87 Z961 87),(R Z4971 u109 109),(R Z7765 u28 28),(R u87 Z961 87)⟩,⟨(R Z1973 u104 104),(R Z5364 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2949 121),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4167 u84 84),(R Z6808 u28 28),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4197,Z6818,(R u1 Z5 1)⟩,⟨Z976,Z4976,(R Z7842 u116 116),Z976⟩,⟨(R u7 Z1984 7),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z5960,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4691 u63 63) u127 127),Z7049,(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 Z1217 87),(R (R Z5074 u84 84) u90 90),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2225,Z5478,Z2225,Z2225⟩,⟨Z3372,Z6176,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z7222 u104 104),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5161 u84 84) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2459,(R (R Z5624 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3609,(R Z6430 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z758,(R (R Z4898 u76 76) u117 117),Z7535,Z758⟩,⟨(R u100 Z1753 100),(R Z5260 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2663 u116 116),Z5777,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3784,(R Z6656 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z6883 u116 116),(R u65 Z33 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5012,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2054,(R (R (R Z5389 u63 63) u90 90) u127 127),Z2054,Z2054⟩,⟨(R u57 Z3022 57),Z5994,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4740 u76 76),(R Z7090 u104 104),(R u7 Z342 7)⟩,⟨(R u30 Z1294 30),(R Z5092 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2249,Z5514,Z2249,Z2249⟩,⟨Z3424,Z6244,Z3424,Z3424⟩⟩,⟨⟨(R Z570 u28 28),(R Z4831 u76 76),(R Z7283 u104 104),(R Z570 u28 28)⟩,⟨(R u87 Z1590 87),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 Z2509 57),(R (R Z5642 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z6484,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z4918 u84 84),(R Z7586 u116 116),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1805,Z5300,Z1805,Z1805⟩,⟨Z2732,Z5800,Z2732,Z2732⟩,⟨Z3829,(R Z6712 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4439 u109 109),(R Z6899 u116 116),(R u65 Z66 65)⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z5410 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3107,Z6046,Z3107,Z3107⟩⟩,⟨⟨Z436,(R (R (R Z4760 u76 76) u84 84) u109 109),Z7124,Z436⟩,⟨Z1379,(R Z5112 u84 84),Z1379,Z1379⟩,⟨Z2280,(R (R Z5550 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3471,(R Z6310 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z653,(R Z4859 u76 76),Z7407,Z653⟩,⟨Z1659,(R Z5201 u90 90),Z1659,Z1659⟩,⟨Z2564,(R (R Z5724 u63 63) u127 127),Z2564,Z2564⟩,⟨Z3708,Z6532,Z3708,Z3708⟩⟩,⟨⟨Z864,(R Z4937 u90 90),Z7639,Z864⟩,⟨Z1893,(R (R Z5319 u90 90) u109 109),Z1893,Z1893⟩,⟨Z2837,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2837,Z2837⟩,⟨Z3875,Z6744,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4585 u63 63) u127 127),Z6978,(R Z166 u36 36)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5055 u63 63) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2185,Z5436,Z2185,Z2185⟩,⟨Z3320,Z6114,Z3320,Z3320⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4781 u76 76),Z7171,(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,(R Z5143 u84 84),Z1447,Z1447⟩,⟨(R Z2396 u109 109),Z5606,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3525,Z6372,Z3525,Z3525⟩⟩,⟨⟨Z696,(R (R (R Z4875 u63 63) u76 76) u127 127),(R Z7491 u28 28),Z696⟩,⟨Z1718,(R Z5227 u109 109),Z1718,Z1718⟩,⟨Z2620,Z5755,Z2620,Z2620⟩,⟨Z3739,Z6592,Z3739,Z3739⟩⟩,⟨⟨(R Z915 u90 90),Z4956,(R (R Z7746 u28 28) u116 116),(R Z915 u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5341 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z5855,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4099,Z6789,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4243,(R Z6834 u104 104),(R u1 Z12 1)⟩,⟨Z983,Z4982,Z983,Z983⟩,⟨(R u7 Z1992 7),(R Z5376 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z5970,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4711 u117 117),(R Z7058 u28 28),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R (R Z5079 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R Z5490 u117 117),Z2233,Z2233⟩,⟨Z3378,Z6192,Z3378,Z3378⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4804 u76 76),Z7234,(R (R Z545 u67 67) u79 79)⟩,⟨(R u30 Z1521 30),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5630 u109 109),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3618,(R Z6442 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z774,(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z7552 u104 104),Z774⟩,⟨Z1757,Z5270,Z1757,Z1757⟩,⟨Z2668,Z5781,Z2668,Z2668⟩,⟨Z3800,(R Z6668 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4359,Z6887,(R u1 Z37 1)⟩,⟨Z1079,(R Z5017 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z6010 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4744 u76 76),Z7096,(R u1 Z389 1)⟩,⟨Z1352,(R Z5097 u84 84),Z1352,Z1352⟩,⟨Z2258,Z5518,Z2258,Z2258⟩,⟨Z3430,Z6264,Z3430,Z3430⟩⟩,⟨⟨Z615,(R Z4835 u76 76),Z7291,Z615⟩,⟨(R u30 Z1609 30),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2518 57),(R Z5648 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z6496 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z817 1),Z4922,(R Z7591 u28 28),(R u1 Z817 1)⟩,⟨(R u100 Z1853 100),(R (R Z5306 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5808,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3837,Z6717,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4467 u63 63) u127 127),Z6906,(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R (R Z5041 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z2151,Z2151⟩,⟨(R Z3121 u116 116),Z6060,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z447,(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7133 u28 28),Z447⟩,⟨Z1389,(R Z5117 u84 84),Z1389,Z1389⟩,⟨Z2310,(R Z5563 u109 109),Z2310,Z2310⟩,⟨Z3495,(R Z6332 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u30 Z660 30),(R Z4863 u76 76),(R Z7421 u116 116),(R u30 Z660 30)⟩,⟨(R u65 Z1689 65),(R Z5205 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5733,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3715,(R (R Z6552 u28 28) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z877,(R Z4942 u90 90),(R (R Z7692 u28 28) u104 104),Z877⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2851 u23 23) u63 63),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨(R Z3989 u76 76),Z6750,(R Z3989 u76 76),(R Z3989 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4607 u117 117),(R (R Z6996 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,(R Z5059 u84 84),Z1194,Z1194⟩,⟨Z2189,(R (R Z5442 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3326,Z6126,Z3326,Z3326⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4785 u76 76) u90 90),(R Z7192 u28 28),(R Z491 u90 90)⟩,⟨Z1461,(R Z5148 u84 84),Z1461,Z1461⟩,⟨Z2406,Z5611,Z2406,Z2406⟩,⟨Z3550,(R Z6384 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4885 u76 76) u117 117),Z7500,(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5231 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2634,Z5759,Z2634,Z2634⟩,⟨Z3757,Z6604,Z3757,Z3757⟩⟩,⟨⟨(R Z938 u23 23),Z4960,(R (R Z7757 u28 28) u116 116),(R Z938 u23 23)⟩,⟨Z1957,(R Z5345 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R (R Z5861 u63 63) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4119 u63 63) u127 127),Z6795,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4277 u90 90),(R (R Z6843 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z1032,Z4986,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5380 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z5978,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4727 u63 63) u127 127),(R Z7077 u104 104),(R (R u7 Z317 7) u23 23)⟩,⟨(R u57 Z1250 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,(R (R Z5498 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3385,Z6208,Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R (R Z4812 u63 63) u76 76) u127 127),(R Z7251 u28 28),Z551⟩,⟨(R Z1574 u23 23),(R Z5173 u84 84),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2487,(R Z5634 u117 117),Z2487,Z2487⟩,⟨Z3635,Z6452,Z3635,Z3635⟩⟩,⟨⟨Z779,(R Z4907 u84 84),(R (R Z7559 u104 104) u116 116),Z779⟩,⟨Z1779,(R (R Z5276 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2675,Z5786,Z2675,Z2675⟩,⟨Z3806,(R (R Z6682 u104 104) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4391 u109 109),(R Z6891 u28 28),(R u1 Z41 1)⟩,⟨Z1103,(R Z5021 u109 109),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5401 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z6022 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4748 u76 76),Z7104,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5102 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u36 36),(R Z5534 u109 109),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3441,Z6280,Z3441,Z3441⟩⟩,⟨⟨Z625,(R Z4850 u76 76),(R Z7322 u28 28),Z625⟩,⟨Z1638,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1638,Z1638⟩,⟨(R u57 Z2525 57),(R (R Z5652 u63 63) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3675,Z6512,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),Z4927,(R (R Z7595 u28 28) u116 116),(R u65 Z843 65)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5310,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2813 126),Z5814,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3859,Z6731,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,Z6932,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5046 u63 63) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5418,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6080,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z454,(R (R Z4768 u76 76) u90 90),(R Z7153 u104 104),Z454⟩,⟨Z1393,(R Z5122 u84 84),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5577 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3503,Z6350,Z3503,Z3503⟩⟩,⟨⟨Z679,(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z7449 u28 28),Z679⟩,⟨(R u65 Z1698 65),Z5209,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,(R Z5743 u117 117),Z2605,Z2605⟩,⟨Z3722,(R (R Z6562 u28 28) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z885,(R Z4946 u90 90),(R Z7700 u104 104),Z885⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5331 u90 90),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2884,Z5844,Z2884,Z2884⟩,⟨(R Z4011 u76 76),(R Z6759 u104 104),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7025 u116 116),Z267⟩,⟨Z1200,(R (R Z5065 u84 84) u109 109),Z1200,Z1200⟩,⟨Z2207,Z5459,Z2207,Z2207⟩,⟨Z3337,Z6144,Z3337,Z3337⟩⟩,⟨⟨Z499,(R (R Z4790 u76 76) u90 90),Z7203,Z499⟩,⟨(R Z1498 u94 94),(R Z5152 u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2425 u63 63),Z5615,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3569,Z6404,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R Z4889 u76 76),(R Z7517 u104 104),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z5237,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,Z5768,Z2655,Z2655⟩,⟨Z3762,Z6628,Z3762,Z3762⟩⟩,⟨⟨(R Z943 u23 23),(R (R Z4965 u63 63) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z943 u23 23)⟩,⟨Z1969,(R Z5349 u90 90),Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z5866,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4145 u84 84),(R Z6804 u116 116),(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4299 u90 90) u117 117),(R (R Z6876 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R Z1049 u23 23),(R (R Z4990 u63 63) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2045,(R Z5384 u90 90),Z2045,Z2045⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5986,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4735 u76 76) u90 90),Z7083,(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2243,Z2243⟩,⟨Z3413,Z6224,Z3413,Z3413⟩⟩,⟨⟨Z559,(R (R Z4822 u76 76) u117 117),(R Z7256 u28 28),Z559⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5638,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3642,Z6468,Z3642,Z3642⟩⟩,⟨⟨Z800,(R Z4914 u84 84),(R Z7568 u28 28),Z800⟩,⟨(R Z1790 u36 36),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2684,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2684,Z2684⟩,⟨Z3824,Z6700,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4407 u117 117),Z6895,(R u65 Z62 65)⟩,⟨Z1109,(R (R Z5028 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u121 Z2112 121),(R Z5406 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6032,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7108 u28 28),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5107 u84 84) u109 109),Z1372,Z1372⟩,⟨(R u100 Z2273 100),Z5542,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3447,Z6296,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z4855 u76 76) u117 117),(R (R Z7360 u28 28) u116 116),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5195 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z6524,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R Z4933 u117 117),(R Z7626 u104 104),(R u65 Z853 65)⟩,⟨Z1871,(R Z5314 u90 90),Z1871,Z1871⟩,⟨(R Z2821 u117 117),(R (R Z5819 u109 109) u117 117),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3863,Z6735,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z162,Z4555,Z6955,Z162⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5050 u63 63) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2175,(R Z5427 u117 117),Z2175,Z2175⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6100,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z461,(R Z4775 u76 76),(R (R Z7165 u104 104) u116 116),Z461⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2390 126),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z6362 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z685,(R Z4871 u76 76),Z7483,Z685⟩,⟨(R u65 Z1704 65),Z5222,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R (R Z5751 u63 63) u127 127),Z2611,Z2611⟩,⟨Z3733,Z6576,Z3733,Z3733⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4950 u90 90),(R Z7728 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5336 u90 90) u117 117),Z1928,Z1928⟩,⟨(R (R Z2899 u54 54) u64 64),Z5850,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4037 u76 76),Z6779,(R Z4037 u76 76),(R Z4037 u76 76)⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4671 u63 63) u127 127),Z7039,Z290⟩,⟨(R Z1206 u23 23),(R Z5070 u84 84),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2219,Z5464,Z2219,Z2219⟩,⟨Z3353,(R Z6162 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z517,(R (R Z4794 u76 76) u90 90),Z7211,Z517⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z5620,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3579,(R Z6412 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4894 u76 76) u117 117),(R Z7523 u28 28),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),Z5241,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,Z5772,Z2659,Z2659⟩,⟨Z3778,Z6644,Z3778,Z3778⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4972,(R (R Z7766 u28 28) u116 116),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1974 u104 104),(R Z5366 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2950 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4177 u84 84),(R Z6813 u104 104),(R Z4177 u84 84),(R Z4177 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,(R Z6819 u28 28),(R u1 Z6 1)⟩,⟨Z977,Z4977,(R (R Z7844 u104 104) u116 116),Z977⟩,⟨(R u7 Z1986 7),(R Z5373 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z5964,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4693 u117 117),(R Z7051 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨Z1223,(R (R Z5075 u84 84) u90 90),Z1223,Z1223⟩,⟨Z2226,(R (R Z5480 u63 63) u127 127),Z2226,Z2226⟩,⟨Z3373,Z6180,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4800 u76 76),Z7223,(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5163 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2461,(R Z5626 u109 109),Z2461,Z2461⟩,⟨Z3610,(R Z6432 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z765,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z7541 u104 104),Z765⟩,⟨(R u100 Z1754 100),Z5266,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2664 u116 116),(R (R Z5778 u63 63) u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3786,Z6660,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4313,Z6884,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R Z5013 u109 109),Z1076,Z1076⟩,⟨(R Z2055 u36 36),(R (R Z5392 u90 90) u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3032 57),Z5996,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4741 u76 76),Z7091,(R u7 Z343 7)⟩,⟨(R u30 Z1305 30),(R (R Z5094 u84 84) u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2252,Z5515,Z2252,Z2252⟩,⟨Z3425,Z6248,Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),(R Z4832 u76 76),(R (R Z7285 u104 104) u116 116),(R Z572 u28 28)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5183 u84 84) u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2512 57),(R Z5643 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z6486 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4919 u84 84),(R Z7588 u28 28),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5301,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2735,(R (R Z5801 u63 63) u127 127),Z2735,Z2735⟩,⟨Z3830,Z6713,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,Z6900,(R u65 Z67 65)⟩,⟨Z1121,(R Z5038 u117 117),Z1121,Z1121⟩,⟨(R Z2131 u109 109),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6048,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4761 u76 76) u84 84),(R Z7126 u116 116),Z440⟩,⟨Z1381,(R Z5113 u84 84),Z1381,Z1381⟩,⟨(R u100 Z2282 100),(R (R Z5558 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3472,Z6316,Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R Z4860 u76 76) u109 109),(R Z7409 u116 116),Z654⟩,⟨(R u1 Z1663 1),(R Z5202 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z5727 u109 109),Z2576,Z2576⟩,⟨Z3710,(R Z6536 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z866,(R Z4938 u90 90),(R (R Z7650 u28 28) u116 116),Z866⟩,⟨Z1894,(R Z5321 u90 90),Z1894,Z1894⟩,⟨(R Z2848 u23 23),(R (R Z5832 u109 109) u117 117),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3881,Z6745,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4587 u63 63) u127 127),(R Z6987 u104 104),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u87 Z1177 87),(R (R Z5056 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2186,Z5437,Z2186,Z2186⟩,⟨Z3321,Z6116,Z3321,Z3321⟩⟩,⟨⟨(R Z488 u76 76),(R Z4782 u76 76),(R Z7172 u116 116),(R Z488 u76 76)⟩,⟨(R u30 Z1449 30),(R (R Z5144 u84 84) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2401,(R (R Z5607 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3545,Z6376,Z3545,Z3545⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),(R Z7496 u104 104),(R Z699 u94 94)⟩,⟨Z1720,Z5228,Z1720,Z1720⟩,⟨Z2623,Z5756,Z2623,Z2623⟩,⟨Z3754,(R Z6596 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4957,(R (R Z7752 u28 28) u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5342 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z5856 u63 63) u127 127),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R Z4105 u117 117),(R Z6791 u116 116),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4249 u63 63) u127 127),Z6835,(R u1 Z13 1)⟩,⟨Z986,(R Z4983 u109 109),Z986,Z986⟩,⟨(R u7 Z1993 7),(R Z5377 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z5972,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4717 u63 63) u117 117) u127 127),Z7068,(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z5491,Z2236,Z2236⟩,⟨Z3380,(R Z6194 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z547,(R Z4806 u76 76),(R Z7238 u28 28),Z547⟩,⟨Z1553,(R (R Z5169 u84 84) u109 109),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,(R Z6444 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z775,(R Z4904 u84 84),Z7553,Z775⟩,⟨Z1758,Z5271,Z1758,Z1758⟩,⟨Z2670,(R (R Z5782 u63 63) u127 127),Z2670,Z2670⟩,⟨Z3801,Z6672,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4365 u63 63) u127 127),Z6888,(R u1 Z38 1)⟩,⟨(R u30 Z1081 30),Z5018,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2089 57),(R Z5397 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z6012 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4745 u76 76),(R Z7097 u28 28),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5098 u84 84) u117 117),Z1358,Z1358⟩,⟨Z2261,Z5519,Z2261,Z2261⟩,⟨Z3433,Z6268,Z3433,Z3433⟩⟩,⟨⟨Z620,(R Z4836 u76 76),Z7293,Z620⟩,⟨Z1614,(R (R Z5188 u84 84) u117 117),Z1614,Z1614⟩,⟨(R u57 Z2521 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3671,Z6500,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z821 1),Z4923,(R (R Z7592 u28 28) u104 104),(R u1 Z821 1)⟩,⟨(R u100 Z1859 100),(R Z5307 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5809,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3840,Z6719,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4513,Z6913,(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),(R Z5043 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5415 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6068,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z450,(R (R Z4765 u76 76) u84 84),(R Z7134 u28 28),Z450⟩,⟨Z1390,(R Z5118 u84 84),Z1390,Z1390⟩,⟨Z2313,(R (R (R Z5565 u63 63) u109 109) u127 127),Z2313,Z2313⟩,⟨Z3498,Z6340,Z3498,Z3498⟩⟩,⟨⟨Z663,(R (R Z4864 u76 76) u117 117),(R Z7439 u104 104),Z663⟩,⟨(R u65 Z1692 65),(R Z5206 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5737 u63 63) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3716,(R Z6554 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z879,(R Z4943 u90 90),(R Z7693 u28 28),Z879⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5327 u90 90),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u87 Z2858 87),Z5840,(R u87 Z2858 87),(R u87 Z2858 87)⟩,⟨(R Z3991 u76 76),Z6751,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u109 109),(R Z6997 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,(R Z5060 u84 84),Z1195,Z1195⟩,⟨Z2194,Z5454,Z2194,Z2194⟩,⟨Z3327,Z6128,Z3327,Z3327⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4786 u76 76) u90 90),(R Z7197 u104 104),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1495 u94 94),(R (R Z5149 u84 84) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2408,Z5612,Z2408,Z2408⟩,⟨Z3563,Z6386,Z3563,Z3563⟩⟩,⟨⟨(R Z704 u94 94),(R Z4886 u76 76),Z7506,(R Z704 u94 94)⟩,⟨(R Z1735 u36 36),Z5232,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2635,(R (R Z5760 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3758,Z6608,Z3758,Z3758⟩⟩,⟨⟨(R Z940 u23 23),Z4961,(R Z7758 u28 28),(R Z940 u23 23)⟩,⟨Z1959,(R Z5346 u90 90),Z1959,Z1959⟩,⟨(R u57 Z2940 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4123 u84 84),(R Z6796 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4279 u90 90),(R Z6844 u28 28),(R u1 Z17 1)⟩,⟨(R Z1044 u23 23),(R Z4987 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2032,(R (R (R Z5381 u63 63) u90 90) u127 127),Z2032,Z2032⟩,⟨(R u121 Z2964 121),Z5980,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4731 u63 63) u127 127),Z7078,(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2240,(R Z5499 u117 117),Z2240,Z2240⟩,⟨Z3386,Z6212,Z3386,Z3386⟩⟩,⟨⟨Z553,(R Z4816 u76 76),(R (R Z7252 u28 28) u104 104),Z553⟩,⟨(R (R Z1575 u23 23) u63 63),(R (R Z5174 u84 84) u117 117),(R (R Z1575 u23 23) u63 63),(R (R Z1575 u23 23) u63 63)⟩,⟨Z2493,Z5635,Z2493,Z2493⟩,⟨Z3637,(R Z6456 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z780,(R Z4908 u84 84),Z7561,Z780⟩,⟨Z1782,Z5278,Z1782,Z1782⟩,⟨Z2677,(R (R Z5787 u63 63) u127 127),Z2677,Z2677⟩,⟨Z3808,(R Z6686 u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4399,Z6892,(R u1 Z42 1)⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),(R Z6024 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4749 u76 76),(R Z7105 u116 116),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5104 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,Z5537,Z2269,Z2269⟩,⟨Z3443,Z6284,Z3443,Z3443⟩⟩,⟨⟨Z631,(R Z4852 u76 76),(R Z7348 u104 104),Z631⟩,⟨Z1640,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1640,Z1640⟩,⟨(R u121 Z2535 121),Z5710,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R Z6514 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),Z4930,(R Z7596 u28 28),(R u65 Z845 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5311 u63 63) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2815 126),(R (R Z5815 u63 63) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,Z6732,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4537 u117 117),Z6933,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5047 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2164,(R Z5423 u109 109),Z2164,Z2164⟩,⟨(R u126 Z3204 126),(R Z6082 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R Z4770 u76 76),(R Z7158 u104 104),Z456⟩,⟨Z1427,(R (R Z5123 u84 84) u117 117),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z5578,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,Z6352,Z3505,Z3505⟩⟩,⟨⟨Z680,(R (R Z4868 u76 76) u109 109),(R (R Z7451 u28 28) u116 116),Z680⟩,⟨(R u65 Z1700 65),Z5212,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),(R (R Z5746 u63 63) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3725,(R (R Z6564 u28 28) u116 116),Z3725,Z3725⟩⟩,⟨⟨Z887,(R Z4947 u90 90),(R Z7723 u104 104),Z887⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5333 u90 90),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z2885,(R (R Z5846 u63 63) u127 127),Z2885,Z2885⟩,⟨(R Z4015 u76 76),Z6760,(R Z4015 u76 76),(R Z4015 u76 76)⟩⟩⟩,⟨⟨⟨Z268,Z4651,(R Z7032 u116 116),Z268⟩,⟨Z1201,(R Z5066 u84 84),Z1201,Z1201⟩,⟨Z2210,Z5461,Z2210,Z2210⟩,⟨Z3339,Z6148,Z3339,Z3339⟩⟩,⟨⟨Z503,(R (R (R Z4791 u76 76) u90 90) u109 109),Z7204,Z503⟩,⟨Z1499,(R (R Z5153 u84 84) u117 117),Z1499,Z1499⟩,⟨(R Z2427 u63 63),(R (R Z5616 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3570,Z6406,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4891 u76 76),Z7518,(R u7 Z714 7)⟩,⟨Z1743,Z5238,Z1743,Z1743⟩,⟨Z2656,Z5769,Z2656,Z2656⟩,⟨Z3763,Z6632,Z3763,Z3763⟩⟩,⟨⟨(R u87 Z954 87),Z4966,(R (R Z7762 u28 28) u104 104),(R u87 Z954 87)⟩,⟨(R Z1971 u104 104),(R Z5350 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2947 57),(R (R Z5867 u63 63) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4147 u84 84),Z6805,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4301 u90 90),Z6878,(R u65 Z23 65)⟩,⟨(R u87 Z1051 87),Z5002,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2050,(R Z5385 u90 90),Z2050,Z2050⟩,⟨Z3018,Z5988,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),(R Z4736 u76 76),Z7084,(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5088 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R (R Z5507 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3415,Z6232,Z3415,Z3415⟩⟩,⟨⟨Z561,(R (R (R Z4825 u63 63) u76 76) u127 127),Z7261,Z561⟩,⟨Z1580,(R Z5178 u84 84),Z1580,Z1580⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5639 u117 117),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3644,Z6472,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z4915 u84 84),(R Z7578 u28 28),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1791,Z5292,Z1791,Z1791⟩,⟨(R Z2687 u36 36),Z5796,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3825,(R Z6704 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4409,(R Z6896 u104 104),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z5032 u109 109) u117 117),Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6036,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4755 u76 76) u84 84),Z7114,(R u65 Z428 65)⟩,⟨Z1373,(R Z5108 u84 84),Z1373,Z1373⟩,⟨Z2274,(R Z5547 u117 117),Z2274,Z2274⟩,⟨Z3449,Z6300,Z3449,Z3449⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z4856 u76 76),Z7398,(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5197 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z5716 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3694,(R Z6526 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z854 65),Z4934,Z7627,(R u65 Z854 65)⟩,⟨Z1879,(R Z5316 u90 90),Z1879,Z1879⟩,⟨Z2825,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2825,Z2825⟩,⟨Z3864,Z6737,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4559 u109 109),(R Z6961 u28 28),(R Z163 u36 36)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5051 u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2177,(R (R Z5430 u63 63) u127 127),Z2177,Z2177⟩,⟨Z3317,Z6104,Z3317,Z3317⟩⟩,⟨⟨Z462,(R Z4777 u76 76),(R Z7166 u104 104),Z462⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5138 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z5584,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z6364 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z689,(R (R Z4872 u76 76) u117 117),(R Z7484 u116 116),Z689⟩,⟨Z1706,Z5224,Z1706,Z1706⟩,⟨(R Z2612 u116 116),(R (R Z5752 u63 63) u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,Z6580,Z3735,Z3735⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7732 u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨Z1931,(R Z5337 u90 90),Z1931,Z1931⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z5851 u63 63) u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4039 u76 76),Z6780,(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨Z292,(R Z4679 u117 117),Z7040,Z292⟩,⟨(R Z1207 u23 23),(R Z5071 u84 84),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2220,(R Z5469 u117 117),Z2220,Z2220⟩,⟨Z3355,(R Z6164 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z518,(R (R (R Z4795 u76 76) u90 90) u117 117),Z7212,Z518⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5157 u84 84) u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5621 u117 117),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3603,Z6416,Z3603,Z3603⟩⟩,⟨⟨(R u7 Z722 7),(R Z4895 u76 76),(R Z7527 u28 28),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z5244,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2660 u116 116),(R (R Z5773 u63 63) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3780,(R Z6646 u116 116),Z3780,Z3780⟩⟩,⟨⟨Z971,Z4973,(R (R Z7768 u28 28) u116 116),Z971⟩,⟨Z1975,(R Z5368 u90 90),Z1975,Z1975⟩,⟨(R u121 Z2951 121),(R (R Z5872 u63 63) u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4179 u84 84),Z6814,(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37423 ok37423)
