import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s20319 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008916276754251848) (lf 155653) (lf 155653)) (node (lf 7046832137) (lf 9150611991234194735176) (lf 7046832137) (lf 7046832137)) (node (lf 101553901350691461298487312) (lf 693635708891643924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1080995317645164718) (lf 7969903275824812474438) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552868493) (lf 963856087935844376) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606357) (lf 131956428636256) (lf 12416606357) (lf 12416606357)) (node (lf 66526963769431) (lf 8191147084731138834454) (lf 66526963769431) (lf 66526963769431)) (lf 17181802716)) (node (node (lf 30238247673875) (lf 819740897981153308) (lf 30238247673875) (lf 30238247673875)) (node (lf 1613893) (lf 84669374873608) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 7453340377673756033056) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 6375612447) (lf 9150593961442522431532) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 108857020432392) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273252903) (lf 972878685722574886) (lf 57731273252903) (lf 57731273252903)) (lf 3539321))) (node (node (node (lf 1597579) (lf 981901276328181844) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 8855464088253328293964) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698569875) (lf 7305658332095684329492) (lf 14698569875) (lf 14698569875)) (lf 811091)) (node (node (lf 1302667) (lf 123151745237016) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 693635714730115092) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764553) (lf 891795196571336726) (lf 119311441764553) (lf 119311441764553)) (lf 3195149)) (node (node (lf 48929945346057) (lf 7822338307344378200092) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377215173) (lf 104457765683208) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245099679) (lf 792724797103849508) (lf 122610245099679) (lf 122610245099679)) (lf 3342673)) (node (node (lf 14966841503) (lf 8412634131997808754742) (lf 14966841503) (lf 14966841503)) (node (lf 14698504387) (lf 666609713080860684) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 972868784883367974) (lf 66527500755045) (lf 66527500755045)) (lf 109960223064088))) (node (node (node (lf 107762072780933) (lf 14362402902) (lf 107762072780933) (lf 107762072780933)) (node (lf 7449485359) (lf 9150593983432754987092) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 972858889278717972) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121147447)) (node (node (lf 5436219409) (lf 1026937269984591896) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 76972793364488) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 101165404815386) (lf 52232909905947) (lf 52232909905947)) (lf 3293463)) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821735768226848774) (lf 999890383049900040) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441441) (lf 972874282441244708) (lf 141302345441441) (lf 141302345441441)) (lf 3318163)) (node (node (lf 15100813457) (lf 981896874993221690) (lf 15100813457) (lf 15100813457)) (node (lf 1062962225558880396) (lf 7010456379322219577356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906463915) (lf 891820490707484740) (lf 15906463915) (lf 15906463915)) (lf 963856091224653852))) (node (node (node (lf 221195) (lf 15301640203) (lf 221195) (lf 221195)) (node (lf 7583703087) (lf 9150611998930776129622) (lf 7583703087) (lf 7583703087)) (node (lf 119311441649815) (lf 8191075027137100775446) (lf 119311441649815) (lf 119311441649815)) (lf 141303956054201)) (node (node (lf 12013756563) (lf 1080989262411497496) (lf 12013756563) (lf 12013756563)) (node (lf 140749837828256) (lf 855766396733407240) (lf 140749837828256) (lf 140749837828256)) (node (lf 6241869909) (lf 7305793443383040573466) (lf 6241869909) (lf 6241869909)) (lf 3260711)) (node (node (lf 85837127663781805736280084) (lf 8412616112101741101100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 12348686344) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 122052099571748) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 6912663591) (lf 112163608428616) (lf 6912663591) (lf 6912663591)) (node (lf 14966972619) (lf 972878683977744396) (lf 14966972619) (lf 14966972619)) (node (lf 1941733) (lf 118759604682840) (lf 1941733) (lf 1941733)) (lf 954863185621057590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875280517398604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 693635711844433940) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 108858631127110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552966797) (lf 1116978477548142616) (lf 112711552966797) (lf 112711552966797)) (node (lf 1507476) (lf 126459138850916) (lf 1507476) (lf 1507476)) (node (lf 66526426882073) (lf 101165136740374) (lf 66526426882073) (lf 66526426882073)) (lf 17248952545)) (node (node (lf 84022336846697872777953286) (lf 9150404801462079504412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042054213) (lf 792721498568917000) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 7453376406470775062560) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 14497161414) (lf 111056043720712) (lf 14497161414) (lf 14497161414)) (node (lf 108203214755541699262988326) (lf 855775195645329446) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 1035944471588290644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 9150666036628746534988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632852) (lf 909828289731313684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023635)) (node (node (lf 1433735) (lf 1008916274136809496) (lf 1433735) (lf 1433735)) (node (lf 1515703) (lf 111063023394890) (lf 1515703) (lf 1515703)) (node (lf 136903762043081) (lf 999881586957221910) (lf 136903762043081) (lf 136903762043081)) (lf 3326221)) (node (node (lf 10330573011789929414664) (lf 112160655638556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289221) (lf 118753161674760) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926708908190) (lf 909818389160312868) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473749)) (node (node (lf 53328528777241) (lf 8265105215404137693238) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921869) (lf 5682272791614206427148) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032807) (lf 972868785957175334) (lf 8121032807) (lf 8121032807)) (lf 117656804573208))) (node (node (node (lf 319495) (lf 1080983766665396314) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 9150611997831264501844) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 5903651740395191353366) (lf 52232641372183) (lf 52232641372183)) (lf 16712130775)) (node (node (lf 96767761850508) (lf 14227767320) (lf 96767761850508) (lf 96767761850508)) (node (lf 105015575691422) (lf 101165002031112) (lf 105015575691422) (lf 105015575691422)) (node (lf 104576584816600607743361050) (lf 6272640667264605274138) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522841)) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127008023060679) (lf 855777391849848840) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564941984) (lf 12348686372) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490145)) (node (node (lf 2886000675) (lf 14362001466) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 7231844329804901122060) (lf 1695823) (lf 1695823)) (node (lf 130857723248810) (lf 909835988728627270) (lf 130857723248810) (lf 130857723248810)) (lf 1035913685262712860))) (node (node (node (lf 1269899) (lf 1117019160754192486) (lf 1269899) (lf 1269899)) (node (lf 16174686383) (lf 8412724223781565628506) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571270) (lf 909809593067274262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707)) (node (node (lf 46731190542357) (lf 16643981336) (lf 46731190542357) (lf 46731190542357)) (node (lf 5570617411) (lf 972859988789870600) (lf 5570617411) (lf 5570617411)) (node (lf 6510321741) (lf 765699900402073632) (lf 6510321741) (lf 6510321741)) (lf 3162411)) (node (node (lf 88521223397517) (lf 8043699245025388494892) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745223) (lf 891817184522125320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 122052770775076) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 8412670170690432434248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412365) (lf 882782499758440460) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 909831583702794302) (lf 16175177933) (lf 16175177933)) (lf 981884783653765174)))) (node (node (node (node (lf 1335429) (lf 1026932874555457612) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 8265096220299510841420) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 7305631310497920057364) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 999910174259544138) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7527046286980976582794) (lf 1026915279751708696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503578646) (lf 9150666050922397696102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 8191210135125922136086) (lf 66526426865737) (lf 66526426865737)) (lf 3227907)) (node (node (lf 963857191810515078) (lf 981870486714007580) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681079912863791333380) (lf 87966299193352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105784551419033653416149022) (lf 909815091028377632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227975)) (node (node (lf 10805829783) (lf 12214288438) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 118753162035208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805189808295) (lf 882796793409601574) (lf 135805189808295) (lf 135805189808295)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 8412679184486756958292) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 891794095449096212) (lf 117112149942421) (lf 117112149942421)) (lf 1728691)) (node (node (lf 1695919) (lf 1008918473160097816) (lf 1695919) (lf 1695919)) (node (lf 33539064422427) (lf 666609712007053320) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930377) (lf 999881587628425238) (lf 136904298930377) (lf 136904298930377)) (lf 3260687)) (node (node (lf 32437539397651) (lf 117658213859356) (lf 32437539397651) (lf 32437539397651)) (node (lf 7822338331541218279556) (lf 765703198936973320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332689952801) (lf 91266444738596) (lf 53332689952801) (lf 53332689952801)) (lf 3408215)) (node (node (lf 10625756950164884652048) (lf 8486511180285328752694) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 100344827939109294114947084) (lf 7453160222693544607756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161893) (lf 7305766433879904206896) (lf 7584161893) (lf 7584161893)) (lf 126452897726488))) (node (node (node (lf 1630343) (lf 1026943869671735392) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215052822) (lf 7010456384819777716246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577650871)) (node (node (lf 1812127763) (lf 1117010363385823256) (lf 1812127763) (lf 1812127763)) (node (lf 12819243169) (lf 972858889278226440) (lf 12819243169) (lf 12819243169)) (node (lf 122610245001371) (lf 828755800259641370) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 7896134315035445444742) (lf 891809487940616200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040483) (lf 107757508788260) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 15235080355) (lf 15435874362) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 765688905285795852) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 108864000032838) (lf 1941613) (lf 1941613)) (lf 10469212167))) (node (node (node (lf 42333143965709) (lf 16107266160) (lf 42333143965709) (lf 42333143965709)) (node (lf 1080961229026328720) (lf 126458467762266) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 828753600967917590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007677)) (node (node (lf 10182981046451145187332) (lf 7895981168451274506268) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 14161584323) (lf 720660604922314760) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 7453232291282698944544) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 990879889489084564) (lf 112161729380396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874309) (lf 104460584468488) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076771388835266596) (lf 765703203097755686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506547)) (node (node (lf 2617548809) (lf 9150548940839411433544) (lf 2617548809) (lf 2617548809)) (node (lf 53331750395977) (lf 6124994653782087483412) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 7969885260326791331908) (lf 15906480301) (lf 15906480301)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335431) (lf 13690830859) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8486484170782192386124) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 8191075026037589147668) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 122052770775120) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 918834384642424856) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 111058526748680) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 7453376400973216923670) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 18143619768341) (lf 1116978477548388380) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 91262015537160) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195679) (lf 999887084515360800) (lf 123710025195679) (lf 123710025195679)) (lf 3342667)) (node (node (lf 12819095707) (lf 8855337975369133785142) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 118754235842568) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 909818389563260966) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1105931))) (node (node (node (lf 4630814725) (lf 1026938371845161046) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303820) (lf 119860995244116) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510330671253) (lf 909808493958610964) (lf 121510330671253) (lf 121510330671253)) (lf 958549)) (node (node (lf 5435957261) (lf 1117004865827602456) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 882782497342062600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 7231844337501482516506) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227925)) (node (node (lf 85231410240267290920763402) (lf 9150566931048665137180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670172896167501956) (lf 891803990382395400) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212121) (lf 909820588183601188) (lf 123710025212121) (lf 123710025212121)) (lf 3391835)) (node (node (lf 15100813471) (lf 126456051843126) (lf 15100813471) (lf 15100813471)) (node (lf 112713566560397) (lf 6125012663782550487052) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 972874283515314224) (lf 66528037642313) (lf 66528037642313)) (lf 1138712))) (node (node (node (lf 4899151881) (lf 15033524320) (lf 4899151881) (lf 4899151881)) (node (lf 12819226791) (lf 8412724221582542372950) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 6125039690877872898070) (lf 122610110881991) (lf 122610110881991)) (lf 1693419988264583272)) (node (node (lf 12013707411) (lf 1035951066443415576) (lf 12013707411) (lf 12013707411)) (node (lf 17248428193) (lf 82465788182536) (lf 17248428193) (lf 17248428193)) (node (lf 990912328639266970) (lf 909828290133966874) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211553)) (node (node (lf 15944730714125) (lf 1035922479140782124) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 1071953475719790600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876195) (lf 108858631045156) (lf 1876195) (lf 1876195)) (lf 3359079)) (node (node (lf 6778298403) (lf 8043699260418551283784) (lf 6778298403) (lf 6778298403)) (node (lf 6375989319) (lf 7231889365801174908940) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 118759604551760) (lf 7315693645) (lf 7315693645)) (lf 11543830572))) (node (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 8855464099248444571744) (lf 1466531) (lf 1466531)) (node (lf 48934106603593) (lf 8191102048734865047574) (lf 48934106603593) (lf 48934106603593)) (lf 14020074998952721350716)) (node (node (lf 117108525670533) (lf 8486276978811053899804) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 855768595756695560) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 792721502327144480) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 972885277557686280) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369781444) (lf 792724800862027814) (lf 15369781444) (lf 15369781444)) (lf 3424633)) (node (node (lf 7046750217) (lf 9150593976835685220424) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192777) (lf 675621313334919188) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 999906875724660804) (lf 16175194287) (lf 16175194287)) (lf 1138746))))) (node (node (node (node (node (lf 155659) (lf 1026930675263766600) (lf 155659) (lf 155659)) (node (lf 1333122667527847972) (lf 125357748158536) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 101553901350691461298454544) (lf 6125012668180596998164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 8191264204709729747014) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 1008892084880637976) (lf 95118293049477) (lf 95118293049477)) (node (lf 1507506) (lf 136354475212896) (lf 1507506) (lf 1507506)) (node (lf 53332287348761) (lf 792716004769005590) (lf 53332287348761) (lf 53332287348761)) (lf 17249018097)) (node (node (lf 30238650343447) (lf 7527091322972686172188) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042021443) (lf 87963346403336) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832803997) (lf 7305793446681575456800) (lf 14832803997) (lf 14832803997)) (lf 3211583)) (node (node (lf 2080595991) (lf 123156845821996) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 972886377069330440) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808136231) (lf 999900283486847014) (lf 61029808136231) (lf 61029808136231)) (lf 3187075))) (node (node (node (lf 1335443) (lf 1008922873824018516) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 9150611993433217990732) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 7453232284685629177876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 811059)) (node (node (lf 1433739) (lf 475160) (lf 1433739) (lf 1433739)) (node (lf 135802505322647) (lf 891794098334777364) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043093) (lf 909809593470238742) (lf 136903762043093) (lf 136903762043093)) (lf 3244301)) (node (node (lf 18143619751945) (lf 8265060165114212745244) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111478853765) (lf 108856349065224) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926708973774) (lf 101166210138148) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375445)) (node (node (lf 8191210140627843104918) (lf 112162400469046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8043708269824413548682) (lf 6124985642184786214924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274597) (lf 999890383050244134) (lf 7047274597) (lf 7047274597)) (lf 112159246352408))) (node (node (node (lf 1105927) (lf 14362435670) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 999880487445594132) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986798647)) (node (node (lf 10805715085) (lf 1035944469373550616) (lf 10805715085) (lf 10805715085)) (node (lf 34638576148527) (lf 675621309442588680) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 855768595756777498) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821735768159698950) (lf 91266444738568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942040) (lf 96764002959396) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342687)) (node (node (lf 1008894837821505680) (lf 13690830906) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1062970472097464460) (lf 7231817308207136849932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040878251) (lf 107764488208452) (lf 16040878251) (lf 16040878251)) (lf 981870489734168604))) (node (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 7583703085) (lf 125358687682646) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 720658410730946582) (lf 122609976631495) (lf 122609976631495)) (lf 140754200477880)) (node (node (lf 14161240211) (lf 15301640216) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 891795194289242120) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 882790196339834906) (lf 6241869901) (lf 6241869901)) (lf 3309863)) (node (node (lf 85837127663780156267462668) (lf 8855337969871575646252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852103) (lf 118759604551688) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 6979977252) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 88859811120685952352403462) (lf 7896161336625625464904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 855760901994168332) (lf 14966972615) (lf 14966972615)) (node (lf 1941709) (lf 122058139566174) (lf 1941709) (lf 1941709)) (lf 954863185889493046)))) (node (node (node (node (lf 1106053) (lf 963882479772155980) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 9150666034429723279432) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933443) (lf 720657306655916052) (lf 5704933443) (lf 5704933443)) (node (lf 13577312604388730732592) (lf 8191327255104513048646) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 6346382602072256233604) (lf 10469212184) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 9150666049822886068324) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 972878684648833046) (lf 53332287332425) (lf 53332287332425)) (lf 2105585)) (node (node (lf 84023517438318590189256710) (lf 100066027552796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042086981) (lf 101165807435784) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690034775) (lf 891800692518862880) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 14497161412) (lf 999910174259494920) (lf 14497161412) (lf 14497161412)) (node (lf 131407143526599) (lf 7305793449980110340134) (lf 131407143526599) (lf 131407143526599)) (lf 3416479))) (node (node (node (lf 1089541) (lf 1080980467862077524) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307602444) (lf 131955086458956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726246480931749908) (lf 101165002522644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023603)) (node (node (lf 1695879) (lf 1117002666804314136) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 111063023444042) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 82470352060438) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 10330573015638421438472) (lf 8043735265026314502172) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125907840311429) (lf 122052099211272) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008928926440472734) (lf 91264834125860) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490133)) (node (node (lf 53328528744465) (lf 117659958689846) (lf 53328528744465) (lf 53328528744465)) (node (lf 42336231399437) (lf 5903633720499123699724) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274569) (lf 999890383721447462) (lf 7047274569) (lf 7047274569)) (lf 123154362794008))) (node (node (node (lf 581639) (lf 1117012563415990362) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 693636808403271702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130743)) (node (node (lf 1204243) (lf 1008923970718318616) (lf 1204243) (lf 1204243)) (node (lf 12819308721) (lf 891794094777597960) (lf 12819308721) (lf 12819308721)) (node (lf 122610379350219) (lf 828753601236353050) (lf 122610379350219) (lf 122610379350219)) (lf 3162395)) (node (node (lf 981871590655615114) (lf 819749694074175532) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 118211393151171) (lf 891806189405683720) (lf 118211393151171) (lf 118211393151171)) (node (lf 1153045214564909216) (lf 12348882980) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3514795)) (node (node (lf 6644097059) (lf 14630469690) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 7453205258689818394636) (lf 5436465227) (lf 5436465227)) (node (lf 130857723052202) (lf 108863999836230) (lf 130857723052202) (lf 130857723052202)) (lf 1080949681536499740))) (node (node (node (lf 1400971) (lf 15436144742) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 9150593986731289870426) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 972859988789985302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 10182728842672787832836) (lf 6715389547731715719196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 6644359235) (lf 999881586956746760) (lf 6644359235) (lf 6644359235)) (node (lf 6510321693) (lf 972865486348124192) (lf 6510321693) (lf 6510321693)) (lf 3195179)) (node (node (lf 88521223348365) (lf 8412634126500250615852) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166964745) (lf 909831583300042760) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930162520133) (lf 130849266532388) (lf 59930162520133) (lf 59930162520133)) (lf 3359091)) (node (node (lf 1035927981061849222) (lf 9150539933640156676168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412361) (lf 76972793921548) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177901) (lf 7969903271426765963326) (lf 16175177901) (lf 16175177901)) (lf 1008906381418037302)))) (node (node (node (node (lf 1597573) (lf 1080976069815566412) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 116561923440716) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 7453205263087864905748) (lf 14698586323) (lf 14698586323)) (node (lf 140753663541424) (lf 8191327257303536304202) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 7527046286980775231620) (lf 1080958476085461016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512780695877238806) (lf 136354877866086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 7305793441184017317910) (lf 48933972287513) (lf 48933972287513)) (lf 3318163)) (node (node (lf 963870385950048390) (lf 1026906483658801180) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342723) (lf 972865486348091400) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913148743045081579550) (lf 8191264183819008819232) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 12819112095) (lf 7822320307239519846454) (lf 12819112095) (lf 12819112095)) (node (lf 12175202411205714526218) (lf 122052099571720) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846534) (lf 891803991053746214) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 9150548947436481200212) (lf 96768634470540) (lf 96768634470540)) (node (lf 121510599237829) (lf 7969885233938512265236) (lf 121510599237829) (lf 121510599237829)) (lf 135255098540210)) (node (node (lf 7600842271574581133446) (lf 1026932871938015256) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 693631310173929480) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905638600) (lf 720660605190799386) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3293455)) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412634141899923931268) (lf 792724797103849480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1071947978161569828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 10625756950164884619280) (lf 123157516910646) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 100344827939109294114897932) (lf 675616915288408076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500738633) (lf 882802290967740464) (lf 66527500738633) (lf 66527500738633)) (lf 131950455947288))) (node (node (node (lf 1677795333) (lf 1035951068658057312) (lf 1677795333) (lf 1677795333)) (node (lf 11745452199) (lf 9150666041026793046100) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 7231817313704694988822) (lf 122610110882003) (lf 122610110882003)) (lf 1117028512710705334)) (node (node (lf 5570256915) (lf 14362001432) (lf 5570256915) (lf 5570256915)) (node (lf 12416589985) (lf 999880487445102600) (lf 12416589985) (lf 12416589985)) (node (lf 999920078253867210) (lf 7010528444612839030810) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440925)) (node (node (lf 18143888236565) (lf 954857684640153644) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486430125394151096454) (lf 909823886718533640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778806339) (lf 107759119400996) (lf 6778806339) (lf 6778806339)) (lf 3457381)) (node (node (lf 12013887651) (lf 16107044922) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 792710503452672012) (lf 5302214727) (lf 5302214727)) (node (lf 7584194661) (lf 111063023091786) (lf 7584194661) (lf 7584194661)) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 16643981319) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 131956025983066) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 7453232285785140805654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 893021)) (node (node (lf 10537312403) (lf 8043555121041219354652) (lf 10537312403) (lf 10537312403)) (node (lf 15235326147) (lf 747682203089190920) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 7969741125347505913888) (lf 15101305051) (lf 15101305051)) (lf 3391789)) (node (node (lf 990879889489084556) (lf 8265096202707324796972) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120437257) (lf 891820483057057800) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304034852) (lf 7305703377987562766374) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3252619)) (node (node (lf 7046750245) (lf 117661166649416) (lf 7046750245) (lf 7046750245)) (node (lf 62127843418185) (lf 828744804740546580) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 8191246189211708604484) (lf 1957999) (lf 1957999)) (lf 12214919222)))) (node (node (node (node (lf 1597575) (lf 13691347020) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 8855419052257054507084) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 720657311219318804) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 999917871512141912) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 963870381587218456) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 111058929401864) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769369) (lf 891795194960723990) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 13745439023113) (lf 10469457948) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 93461307228168) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025162959) (lf 87967910199328) (lf 123710025162959) (lf 123710025162959)) (lf 3391821)) (node (node (lf 14966579355) (lf 9150485880549023481910) (lf 14966579355) (lf 14966579355)) (node (lf 13758980291) (lf 122052770775048) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720617126) (lf 7969903258232626429990) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85771235328024))) (node (node (node (lf 10000375941) (lf 1035945571099918422) (lf 10000375941) (lf 10000375941)) (node (lf 129754184654988) (lf 8412724220483030745172) (lf 129754184654988) (lf 129754184654988)) (node (lf 990910679573217476) (lf 7969903248337021779988) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023543)) (node (node (lf 2214731785) (lf 13690830872) (lf 2214731785) (lf 2214731785)) (node (lf 94905178115550791936065562) (lf 891789696731021320) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454554312) (lf 747682203089272858) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162391)) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630279) (lf 909818389160312840) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 855780690384781348) (lf 141302345490649) (lf 141302345490649)) (lf 3440987)) (node (node (lf 10805813393) (lf 131953610063926) (lf 10805813393) (lf 10805813393)) (node (lf 130305886822541) (lf 6272586616372495335436) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121098345) (lf 1071953475720249392) (lf 8121098345) (lf 8121098345)) (lf 819740903148535836))) (node (node (node (lf 79791760533807327459983364) (lf 1035953267949748324) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 8855446079352376918102) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 828750302432985110) (lf 135804653084887) (lf 135804653084887)) (lf 1693419988264583256)) (node (node (lf 14161191059) (lf 1080987063388209176) (lf 14161191059) (lf 14161191059)) (node (lf 140750240546992) (lf 765694402843820040) (lf 140750240546992) (lf 140750240546992)) (node (lf 999919527894007962) (lf 101165405175834) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244321)) (node (node (lf 18143888187405) (lf 1080958476085575724) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 107764488110088) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 111056043720740) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 6778363941) (lf 8412634141893413404744) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 7010555458514021908492) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 122058139484240) (lf 7315693613) (lf 7315693613)) (lf 11543863340))) (node (node (node (lf 86321394720901) (lf 774704900767711256) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466515) (lf 9150612004428334268512) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 747680008495218710) (lf 66526426882133) (lf 66526426882133)) (lf 2105581)) (node (node (lf 14295474325) (lf 8855211860285916020764) (lf 14295474325) (lf 14295474325)) (node (lf 14161633475) (lf 891797393312530440) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 909828290536620064) (lf 15101305045) (lf 15101305045)) (lf 3522871)) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 57730333810761) (lf 999906875724562440) (lf 57730333810761) (lf 57730333810761)) (node (lf 129757741859012) (lf 891813892429758502) (lf 129757741859012) (lf 129757741859012)) (lf 3449251)) (node (node (lf 3288637449) (lf 123158724870216) (lf 3288637449) (lf 3288637449)) (node (lf 53331750363153) (lf 7969669061156398088212) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058063) (lf 107759119499332) (lf 132507192058063) (lf 132507192058063)) (lf 918844284475113544))))) (node (node (node (node (node (lf 286731) (lf 1035937874518523976) (lf 286731) (lf 286731)) (node (lf 1333122667527847944) (lf 8855473093253559795784) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1728595) (lf 828747003763834900) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 972886377069412422) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479093893) (lf 1026906483658555416) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349489300) (lf 8855473108646722584676) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882121) (lf 891813891356016662) (lf 66526426882121) (lf 66526426882121)) (lf 17249018081)) (node (node (lf 47830836387863) (lf 8043600157037493141532) (lf 47830836387863) (lf 47830836387863)) (node (lf 46734412161093) (lf 747685501624123400) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 882793493264105504) (lf 14832738461) (lf 14832738461)) (lf 3277119)) (node (node (lf 4228112411) (lf 8855464070661142249516) (lf 4228112411) (lf 4228112411)) (node (lf 118760746303684) (lf 999907975236206600) (lf 118760746303684) (lf 118760746303684)) (node (lf 65427854647335) (lf 101166210678822) (lf 65427854647335) (lf 65427854647335)) (lf 3219847))) (node (node (node (lf 1597587) (lf 1008922874092453972) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 747678907372978196) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586)) (node (node (lf 1695883) (lf 954873077803057176) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 81372115501076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 7969903249436533407766) (lf 123709622509769) (lf 123709622509769)) (lf 3260685)) (node (node (lf 48930482233353) (lf 8412634117704157593628) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907571875973) (lf 111055640756232) (lf 125907571875973) (lf 125907571875973)) (node (lf 8265145767599913156766) (lf 855775192826560548) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391829)) (node (node (lf 1318945) (lf 8486457137089800208438) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 91266445082662) (lf 66528037642343) (lf 66528037642343)) (lf 112159514787864))) (node (node (node (lf 73735) (lf 1008926172627337306) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 8486529211176512684116) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 81370840432660) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 11879456909) (lf 1080980466318344216) (lf 11879456909) (lf 11879456909)) (node (lf 11732412989545260630046) (lf 693635708220506120) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357961290) (lf 909811792090529818) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408153)) (node (node (lf 120407194820755) (lf 126454307012636) (lf 120407194820755) (lf 120407194820755)) (node (lf 118210990497987) (lf 1071947978161569800) (lf 118210990497987) (lf 118210990497987)) (node (lf 1013431976714764448) (lf 1071953475719790628) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408225)) (node (node (lf 2617548835) (lf 1008922871206674490) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 720652908609404940) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040681643) (lf 972885284000301124) (lf 16040681643) (lf 16040681643)) (lf 981870490002604060))) (node (node (node (lf 614411) (lf 1080990363466727526) (lf 614411) (lf 614411)) (node (lf 7583703057) (lf 131955757547606) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 765694402843934742) (lf 135804653068487) (lf 135804653068487)) (lf 1153058410315055288)) (node (node (lf 1220629) (lf 15435874328) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 909809593067159560) (lf 5033730115) (lf 5033730115)) (node (lf 6241869853) (lf 84669375315994) (lf 6241869853) (lf 6241869853)) (lf 3457321)) (node (node (lf 85837127663781805736230924) (lf 9150485875051465343020) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874311) (lf 122058139484168) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859779) (lf 999917870841004068) (lf 1859779) (lf 1859779)) (lf 3441009)) (node (node (lf 127005338427555) (lf 8043735289215570313288) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714439) (lf 7453367388276404027404) (lf 16040714439) (lf 16040714439)) (node (lf 1941677) (lf 7305793463174249873470) (lf 1941677) (lf 1941677)) (lf 963870384875814966)))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 10994466657705893576714) (lf 131954818023496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 6125039689778361270292) (lf 6107619411) (lf 6107619411)) (node (lf 140753663541484) (lf 972886378143219782) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7526974222789667537028) (lf 954857684640038936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 999900282413105174) (lf 66526963769429) (lf 66526963769429)) (lf 2105569)) (node (node (lf 84023517546408279781031942) (lf 918820090991296540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505150469) (lf 891800691847462920) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690034767) (lf 7969885240535582031904) (lf 53332690034767) (lf 53332690034767)) (lf 3178821)) (node (node (lf 6375858207) (lf 131952938975276) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 111057654333448) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 882796791798988838) (lf 127008828350631) (lf 127008828350631)) (lf 3441021))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 136353133035596) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 7453340371076686266388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859795)) (node (node (lf 1433759) (lf 13422362648) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 909831586185822270) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 8191327228716233981974) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 6979616776) (lf 125908377182341) (lf 125908377182341)) (node (lf 1004422578034032798) (lf 972868784883023908) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539285)) (node (node (lf 10625473221738958618640) (lf 8412697182392592056374) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535388872717) (lf 675616912335618060) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 1071947978162110502) (lf 66528037642341) (lf 66528037642341)) (lf 123154631229464))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 8855473099850629562452) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 6272586621870053474326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781975)) (node (node (lf 1543675923) (lf 1026938369496236056) (lf 1543675923) (lf 1543675923)) (node (lf 12819308705) (lf 909808493555515400) (lf 12819308705) (lf 12819308705)) (node (lf 121510733373595) (lf 7453232287984164061210) (lf 121510733373595) (lf 121510733373595)) (lf 3195163)) (node (node (lf 981870491076804746) (lf 8412535047308448284716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 127008023044291) (lf 909820588183601160) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214430691488) (lf 104460584468516) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375461)) (node (node (lf 11476983971) (lf 15033172026) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 720652913172807692) (lf 5436465223) (lf 5436465223)) (node (lf 129757540335786) (lf 972886383511928902) (lf 129757540335786) (lf 129757540335786)) (lf 1080949681804935196))) (node (node (node (lf 1663115) (lf 1117024658312331376) (lf 1663115) (lf 1663115)) (node (lf 16174686381) (lf 123159932829786) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 82470351699990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007725)) (node (node (lf 83418980732527781374738436) (lf 7527046286976412385308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13356277955) (lf 82470351585288) (lf 13356277955) (lf 13356277955)) (node (lf 6241820749) (lf 87967909838880) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 121506840682645) (lf 8855355984270085161004) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259986953) (lf 104458973855752) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304280644) (lf 6494019617145101828134) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391859)) (node (node (lf 1035927981531652230) (lf 116561655005256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843434569) (lf 5682272796012252938260) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676941) (lf 8191264200311683235902) (lf 15906676941) (lf 15906676941)) (lf 1026920779927552054)))) (node (node (node (node (lf 1138823) (lf 1080976070084001868) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 117661435084876) (lf 11745452195) (lf 11745452195)) (node (lf 14295916739) (lf 720657309608706068) (lf 14295916739) (lf 14295916739)) (node (lf 140753663525040) (lf 999917870841004112) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091763) (lf 136355548954736) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865689) (lf 882787995705966614) (lf 66526426865689) (lf 66526426865689)) (lf 3326211)) (node (node (lf 963870386419851398) (lf 1035913683047759900) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111478853827) (lf 999887084514967560) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195735) (lf 909815092638990368) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 14966595743) (lf 8043681236124437119030) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 6979977224) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720846502) (lf 8191246172719034187814) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 981902375571374166) (lf 2483200005) (lf 2483200005)) (node (lf 129754184655018) (lf 117661971955796) (lf 129754184655018) (lf 129754184655018)) (node (lf 121510599237781) (lf 8191246162823429537812) (lf 121510599237781) (lf 121510599237781)) (lf 991349)) (node (node (lf 1140957193) (lf 1035940071326973976) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 720652908340805640) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 6125039693076896153626) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326223)) (node (node (lf 50031738740763) (lf 8412697168098940895260) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670170696942895236) (lf 101166210138120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517664) (lf 792726996127137828) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490135)) (node (node (lf 10625756950164750401552) (lf 8855464076158700388406) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121509793849541) (lf 675616916899020812) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121032805) (lf 972874282441506864) (lf 8121032805) (lf 8121032805)) (lf 136348502523928))) (node (node (node (lf 1677860873) (lf 1080987064931844192) (lf 1677860873) (lf 1677860873)) (node (lf 12819226795) (lf 131955623329876) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 693636811356061718) (lf 119311441748167) (lf 119311441748167)) (lf 2039929)) (node (node (lf 10134659219) (lf 14630469656) (lf 10134659219) (lf 10134659219)) (node (lf 17248493745) (lf 81370839941128) (lf 17248493745) (lf 17248493745)) (node (lf 999920078253867162) (lf 7453250302382673575962) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522845)) (node (node (lf 18143888236557) (lf 1008900880973905964) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466154191170060422) (lf 972874282441244680) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778806307) (lf 108857020432420) (lf 6778806307) (lf 6778806307)) (lf 3506533)) (node (node (lf 15235113123) (lf 16643981370) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 855760899175383052) (lf 6375989323) (lf 6375989323)) (node (lf 7584194637) (lf 972888582535184458) (lf 7584194637) (lf 7584194637)) (lf 10469212171))) (node (node (node (lf 80999653353768227677749252) (lf 16644104312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 136354072559706) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 747680006884605974) (lf 1777753) (lf 1777753)) (lf 892989)) (node (node (lf 14295408787) (lf 8264916049926136627228) (lf 14295408787) (lf 14295408787)) (node (lf 13624729795) (lf 765696601867108360) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 8191102054232423186464) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 990878240020267148) (lf 9150539918246993887276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 909834881834975240) (lf 57730333745221) (lf 57730333745221)) (node (lf 129757741859012) (lf 7453277330577507614758) (lf 129757741859012) (lf 129757741859012)) (lf 3375481)) (node (node (lf 3288653833) (lf 8412697192288196706376) (lf 3288653833) (lf 3288653833)) (node (lf 62128917192781) (lf 7305586274501646270484) (lf 62128917192781) (lf 62128917192781)) (node (lf 1648378493358686254) (lf 891820485338775620) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12214951990)))) (node (node (node (node (lf 1204363) (lf 963886877550231636) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 119860458373196) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 891794094777729044) (lf 14430134419) (lf 14430134419)) (lf 1007715)) (node (node (lf 1433745) (lf 12214255640) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 76974069186572) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 7969885235038023893014) (lf 66526426767385) (lf 66526426767385)) (lf 3227913)) (node (node (lf 18143619768329) (lf 9150485866255372320796) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747322053) (lf 96760244764680) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025162911) (lf 972865487422292000) (lf 123710025162911) (lf 123710025162911)) (lf 3490125)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (node (lf 14698520779) (lf 130849266532360) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 8191264187117543702566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266648))) (node (node (node (lf 13221601413) (lf 1080981567373705302) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 8486511196778003169364) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 8191264177221939052564) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121147495)) (node (node (lf 5435957257) (lf 963886874261880856) (lf 5435957257) (lf 5435957257)) (node (lf 4094124077) (lf 909804095508938760) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 765696601867190298) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 85232590957989897477251082) (lf 8412724189696705167388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687899719) (lf 91264834125832) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025179297) (lf 891809487940616228) (lf 123710025179297) (lf 123710025179297)) (lf 3162463)) (node (node (lf 123705863938193) (lf 136351656640566) (lf 123705863938193) (lf 123705863938193)) (node (lf 1062970472097464516) (lf 6493947545257412608012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584161865) (lf 909831590682116158) (lf 7584161865) (lf 7584161865)) (lf 819740903416971292))) (node (node (node (lf 1138699) (lf 1117018061242564708) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 9150593984532266614870) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 7453205264187376533526) (lf 122610110881943) (lf 122610110881943)) (lf 1693419988130267224)) (node (node (lf 10403111059) (lf 1117015860944044056) (lf 10403111059) (lf 10403111059)) (node (lf 140750240546976) (lf 792716001010696200) (lf 140750240546976) (lf 140750240546976)) (node (lf 1810525) (lf 999900282681540634) (lf 1810525) (lf 1810525)) (lf 3277089)) (node (node (lf 33537319477261) (lf 1116987273641410604) (lf 33537319477261) (lf 33537319477261)) (node (lf 44535120453701) (lf 108863999754248) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 111057654333476) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 1368103) (lf 8855355999663247949896) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 909828289194442764) (lf 7449862223) (lf 7449862223)) (node (lf 7315497005) (lf 12348883024) (lf 7315497005) (lf 7315497005)) (lf 900819990092513334))) (node (node (node (lf 95118293082253) (lf 900805692213133336) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 125359358771296) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 8191120063133374562326) (lf 48934106603545) (lf 48934106603545)) (lf 2105565)) (node (node (lf 14295408773) (lf 9150359765465805717532) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 909811792090447880) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 101165807829024) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 2214846487) (lf 8412724198492798189612) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 107759119400968) (lf 48933703852041) (lf 48933703852041)) (node (lf 15839568068) (lf 909828290939273254) (lf 15839568068) (lf 15839568068)) (lf 3473785)) (node (node (lf 7046832165) (lf 8486529204579442917448) (lf 7046832165) (lf 7046832165)) (node (lf 62128917192721) (lf 8191029990041315360788) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 972885278631592004) (lf 16040911055) (lf 16040911055)) (lf 954873081225707592))))) (node (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (node (lf 1333122667527831560) (lf 9150620998433449492552) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5839167571) (lf 7305604288900155785236) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 999907975236288582) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552835717) (lf 1080949679992307736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1458324) (lf 9150621013826612281444) (lf 1458324) (lf 1458324)) (node (lf 48934106505241) (lf 909828289865531414) (lf 48934106505241) (lf 48934106505241)) (lf 2105593)) (node (node (lf 47832447000599) (lf 8412535038512355262492) (lf 47832447000599) (lf 47832447000599)) (node (lf 55530505183301) (lf 765699900402040840) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265136760400524181660) (lf 882793494874718240) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309887)) (node (node (lf 6375596059) (lf 9150611975841031946284) (lf 6375596059) (lf 6375596059)) (node (lf 13490503876) (lf 108858631045128) (lf 13490503876) (lf 13490503876)) (node (lf 108203214782563847118798886) (lf 7453340380972290916390) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485))) (node (node (node (lf 1597603) (lf 1026937272601968724) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 126457528238156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 891813891221798932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023651)) (node (node (lf 1302663) (lf 963880277192015896) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 765696606900404250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 8191264178321450680342) (lf 136904298930391) (lf 136904298930391)) (lf 3293453)) (node (node (lf 10330573015638421454868) (lf 8855355975473992138780) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125908377247941) (lf 5369004040) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926708973726) (lf 891803990382395428) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3424597)) (node (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535388921925) (lf 666609717644263436) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161895) (lf 8191327237512327004198) (lf 7584161895) (lf 7584161895)) (lf 116557561364504))) (node (node (node (lf 188423) (lf 1026940571136852058) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 8855464092651374805076) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 972858890352525332) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791)) (node (node (lf 11879587985) (lf 1117009263874179096) (lf 11879587985) (lf 11879587985)) (node (lf 11732412989545260630046) (lf 720657306387382280) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584825608357357961242) (lf 84669374955546) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490073)) (node (node (lf 711654513434574986) (lf 131951865233436) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 127007083520195) (lf 792726996127137800) (lf 127007083520195) (lf 127007083520195)) (node (lf 9445746397716005191840) (lf 108863999754276) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440993)) (node (node (lf 2885984291) (lf 14227767354) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097415308) (lf 6125039685380314759180) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130857723248842) (lf 107764488405060) (lf 130857723248842) (lf 130857723248842)) (lf 1026906486276390940))) (node (node (node (lf 1155211) (lf 1117019160485757030) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 792716001010810902) (lf 122609976533143) (lf 122609976533143)) (lf 140754200232120)) (node (node (lf 46730922074131) (lf 16107044888) (lf 46730922074131) (lf 46730922074131)) (node (lf 5033746499) (lf 82468740972552) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 747685501624156192) (lf 6510321749) (lf 6510321749)) (lf 3522857)) (node (node (lf 88521223397525) (lf 109962706092076) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535120453641) (lf 12348882952) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859747) (lf 118754235842596) (lf 1859747) (lf 1859747)) (lf 3457393)) (node (node (lf 819750800901554310) (lf 8265096218100487585864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 882782498147827724) (lf 16040845519) (lf 16040845519)) (node (lf 16175177957) (lf 7453376422963449479230) (lf 16175177957) (lf 16175177957)) (lf 981884783385329718)))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 136352864600136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5839151123) (lf 828750302298767380) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990128) (lf 972888576092667978) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046280383705464964) (lf 1008900880973791256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 7453340372176197894166) (lf 53332287332377) (lf 53332287332377)) (lf 3195139)) (node (node (lf 819742003734659206) (lf 954848888547131420) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042021381) (lf 909815090625380360) (lf 55531042021381) (lf 55531042021381)) (node (lf 52232909938767) (lf 8191246169420499304480) (lf 52232909938767) (lf 52232909938767)) (lf 3227973)) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 50033081294923) (lf 1071967769371164680) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805726941383) (lf 7969876236634862157862) (lf 135805726941383) (lf 135805726941383)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 8265105231896812109908) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307530389) (lf 882786897804951572) (lf 119311307530389) (lf 119311307530389)) (lf 1859763)) (node (node (lf 1695903) (lf 954875276826345496) (lf 1695903) (lf 1695903)) (node (lf 2039993) (lf 909831586588475454) (lf 2039993) (lf 2039993)) (node (lf 136903762026697) (lf 972859989864153110) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 32437673631771) (lf 116558702215196) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172896167502018) (lf 130849265975304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 999890383049900068) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 87046200935750735069642768) (lf 119858981978166) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 100344827939109294114947140) (lf 7231799293808627335180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227529) (lf 972878686393663536) (lf 62129454227529) (lf 62129454227529)) (lf 125353386082328))) (node (node (node (lf 1368199) (lf 14630871130) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 9150621005030519259220) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 828747003898052630) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577781943)) (node (node (lf 1812111379) (lf 1080981565829988376) (lf 1812111379) (lf 1812111379)) (node (lf 17248542905) (lf 81369229328392) (lf 17248542905) (lf 17248542905)) (node (lf 122610245066907) (lf 6494019610548032061466) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 981871590588432522) (lf 9150404810258172526636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127008023109831) (lf 93465468026888) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 891820483057057828) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 12013854883) (lf 15301640250) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 747674506507878412) (lf 6376005711) (lf 6376005711)) (node (lf 130857051963562) (lf 999907981276201030) (lf 130857051963562) (lf 130857051963562)) (lf 1116978478555529244))) (node (node (node (lf 1155085) (lf 16107233392) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 125358956118106) (lf 16174686353) (lf 16174686353)) (node (lf 9076770979996205891734) (lf 6494001593950499291158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007709)) (node (node (lf 10182981046450943836164) (lf 7822194192156302082076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 1071939182068416520) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 6494001599448057430048) (lf 6241820701) (lf 6241820701)) (lf 3260715)) (node (node (lf 720662262378037388) (lf 9150503889449974857772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852101) (lf 972881979022753800) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076773038304280612) (lf 7453250308979743342630) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424627)) (node (node (lf 3288653861) (lf 8265105225299742343240) (lf 3288653861) (lf 3288653861)) (node (lf 62128917192783) (lf 5903633724897170210836) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 891820483728162884) (lf 15906676909) (lf 15906676909)) (lf 1035927978913873974)))) (node (node (node (node (lf 1204359) (lf 13691314252) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 8412697194487219961932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 7969714097152671875092) (lf 14295916691) (lf 14295916691)) (node (lf 1007735) (lf 118754235842640) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 11543085080) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 81372115009544) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 882787997316579350) (lf 66526963769417) (lf 66526963769417)) (lf 3482023)) (node (node (lf 7896026205551422750854) (lf 1080949679992553500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 87967909806088) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195727) (lf 8781559994178788212768) (lf 123710025195727) (lf 123710025195727)) (lf 3244363)) (node (node (lf 10671579287) (lf 8412616117599299239990) (lf 10671579287) (lf 10671579287)) (node (lf 13893214411) (lf 999917870841004040) (lf 13893214411) (lf 13893214411)) (node (lf 1071983720075411622) (lf 891803992664358950) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9059893259))) (node (node (node (lf 4630683653) (lf 1008923973335646294) (lf 4630683653) (lf 4630683653)) (node (lf 1062946280693907596) (lf 8265123246295321624660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 891794097059708948) (lf 119311307415701) (lf 119311307415701)) (lf 958565)) (node (node (lf 2214731789) (lf 1080976068271767576) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 765688905285599240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962530504) (lf 828750302701420570) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3195157)) (node (node (lf 50031738707987) (lf 8855419025868775440412) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172895966150788) (lf 882796790993436680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944727638820388896) (lf 855777391849848868) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359067)) (node (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (node (lf 130305886871749) (lf 693631310845132812) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047258185) (lf 96764003221552) (lf 7047258185) (lf 7047258185)) (lf 1105944))) (node (node (node (lf 4899086345) (lf 15033491552) (lf 4899086345) (lf 4899086345)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 8191048005539336503318) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 1026943867054456856) (lf 10403094675) (lf 10403094675)) (node (lf 17248493729) (lf 693636807732150280) (lf 17248493729) (lf 17248493729)) (node (lf 999920078253801626) (lf 765696604417376282) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178785)) (node (node (lf 33537319477275) (lf 1026915279751823404) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466157489772093574) (lf 96764002959368) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504023779) (lf 999907975236206628) (lf 15504023779) (lf 15504023779)) (lf 3539301)) (node (node (lf 1017911383730471075) (lf 7822338331533634011208) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 7449731147) (lf 828753600296828940) (lf 7449731147) (lf 7449731147)) (node (lf 7584194605) (lf 999910180299456586) (lf 7584194605) (lf 7584194605)) (lf 10470121500))) (node (node (node (lf 81000833945388945089052676) (lf 16643981323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499315) (lf 8486529217773582450784) (lf 1499315) (lf 1499315)) (node (lf 53332287348821) (lf 7969741119849947774998) (lf 53332287348821) (lf 53332287348821)) (lf 761917)) (node (node (lf 10537312389) (lf 8412490002516081475612) (lf 10537312389) (lf 10537312389)) (node (lf 14161600707) (lf 101165404733448) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 747685506053357600) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 990879889489035404) (lf 116559775957036) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166948361) (lf 107757508788232) (lf 48933166948361) (lf 48933166948361)) (node (lf 15839568098) (lf 7969786164642314584102) (lf 15839568098) (lf 15839568098)) (lf 3408249)) (node (node (lf 7046832167) (lf 119860189937736) (lf 7046832167) (lf 7046832167)) (node (lf 62127843418129) (lf 7453160227091591118868) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 972885277557784644) (lf 16175194343) (lf 16175194343)) (lf 1105978)))) (node (node (node (node (lf 1335435) (lf 963886877818667092) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 81369229459476) (lf 14698569923) (lf 14698569923)) (lf 1007699)) (node (node (lf 1695889) (lf 116553870163992) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 675621316220600340) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 8191246163922941165590) (lf 123709622509781) (lf 123709622509781)) (lf 3178765)) (node (node (lf 48930482233367) (lf 109961632350236) (lf 48930482233367) (lf 48930482233367)) (node (lf 112713432342661) (lf 12348325896) (lf 112713432342661) (lf 112713432342661)) (node (lf 122610245099727) (lf 765703198936973348) (lf 122610245099727) (lf 122610245099727)) (lf 3178833)) (node (node (lf 14966579351) (lf 8043699250522946633782) (lf 14966579351) (lf 14966579351)) (node (lf 14698537163) (lf 5534689831825006821388) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243941) (lf 909818391173873702) (lf 62129454243941) (lf 62129454243941)) (lf 100064886702104))) (node (node (node (lf 13221666949) (lf 1117010364392734806) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8855446078252865290324) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 8781559987581718446100) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147479)) (node (node (lf 5436088337) (lf 1008922871206674456) (lf 5436088337) (lf 5436088337)) (node (lf 4094124061) (lf 76971182751752) (lf 4094124061) (lf 4094124061)) (node (lf 52233044189211) (lf 792718200034066458) (lf 52233044189211) (lf 52233044189211)) (lf 3277079)) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98530627489893313900199942) (lf 972868784883023880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961569) (lf 909823886718533668) (lf 123709890961569) (lf 123709890961569)) (lf 3277151)) (node (node (lf 15100813469) (lf 13422362682) (lf 15100813469) (lf 15100813469)) (node (lf 990904631520952460) (lf 828747003226963980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121032777) (lf 999903583229689918) (lf 8121032777) (lf 8121032777)) (lf 918820095219302428))) (node (node (node (lf 106507) (lf 15301640199) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 7969714098252183502870) (lf 135804250415303) (lf 135804250415303)) (lf 136905775325369)) (node (node (lf 12013723795) (lf 15033171992) (lf 12013723795) (lf 12013723795)) (node (lf 140750240481440) (lf 101165136265224) (lf 140750240481440) (lf 140750240481440)) (node (lf 6510321755) (lf 8191210137324945391642) (lf 6510321755) (lf 6510321755)) (lf 3227943)) (node (node (lf 51129505521677) (lf 11543199788) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729259987013) (lf 111063023042568) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892579) (lf 118753162035236) (lf 1892579) (lf 1892579)) (lf 3285391)) (node (node (lf 3691372583) (lf 9150503904843137646664) (lf 3691372583) (lf 3691372583)) (node (lf 13893198023) (lf 101164465651724) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 999917876880851032) (lf 1974509) (lf 1974509)) (lf 918834388870463542))) (node (node (node (lf 112710479126669) (lf 918820090991050776) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 7969786155846221561878) (lf 53332287348809) (lf 53332287348809)) (lf 1941725)) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 84667764260872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 972878685319921696) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 4228128799) (lf 8855446056262632734764) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874249) (lf 909835981346619400) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 101166210482214) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 7046733833) (lf 8855464086054305038408) (lf 7046733833) (lf 7046733833)) (node (lf 101553310987325458780586000) (lf 675621314945531924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 909835981749305414) (lf 16040911023) (lf 16040911023)) (lf 963880280480464968))))))
set_option maxRecDepth 524288 in
private def p20319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3942262c669098915c631b85708273018409c407980be01e2106c063041904ee030813a827f018409f407580be01d21c9c06507250cfe025833e8687012c1a1434180960d0209ec0610279078e02481e2821b011c086410b808e042a1c8c065072101de02f8076885b18e4216442b8c7210aa214c6390851083e031820e8cb318d432c42b78cd60ada264c6690991131e33484c68ebf19a471242bb8cd60aea15cc66b0571197631a865c884f18e421345738c6e15ca2b6c6370ad915be31b856e8eb71dec3b747518ef61d6a399c77b0e651d2e3bd87508e371e2c3c447158f161c6a379c78b0de51a463b986908d731dcc35c46ab8f061aaa385c7830e291c0638587008dcf1c2c37346d58e161b52364c70b0d911d263a587488e6b1d2c39a472b8e961caa38ec74b0e391d763b4875c8ea71da43a946958f2a1a523acc7950eb11c2638487608e871c243a147218e121c8239fc75f0e7d19e63c986788f1b1e4433c47898f1219e23c3c7870cf11dc63c786788ed71e3433c46258ee2189234ac76b0c49002634a80088d231a440044edd8566061412282c49d57013c7554eb38cd23aca73ec6491cf9398e0358e62874701b41d1409380ce024a047c067011d079e02781e683d7013c0f541e9809e07a20f6c04f03d9085e03582169c6301ac718435380a20d4a087c04d021d04560268114822f013408b408d80ce0232045c067011502460338090822701340894111809a04420a4c0690291051e0348146829b01a40a6435580a20d521abc05106ad0d4602883509c8b0bd472241ad8db606b276dc5ed0d013b66566815915793b5e0c886e1809a1b8276ac56500513b4e3448614974b030c03386dd02a22e92762cb3b03f634a25d2c08d01163aec0e147858d1a389a3a0c04d0322043a378c0cb01aa1b74378815502a62e92378cbcb02b2304a353c0630566083c37887410d4e1b7400080748dbb018c0c282b31da604e2366c0630dba1b643af87850dde1b347624ebb8d1a38a275ac18500920a3475a470780c23b52360c1c71a51143e287810d0d821c1c163450f8a1e3aec1634703832a14f40e1435980a20d62375c7030dd53b5609f8ed38da2083a757c41909b11b4675786d08e0f1d043834ed19afa3b3e1468c868e331c2438c4ecd8d3e1b2e3c186ca8213033408c81089d37064405946b19d36083a04ac6b101293a1e0248e868d471a8c03c4ecb8a7a11ba764c0c501653a3604a8e8d02153b1e0c2806101a20a3474c4ec5841e001c09c46b58d6a0252761c28b058d3b0621b84ba8d571aac04a4ebb9d76025275fc0fb08811db63c5876d0c493af629884029d771ac4382c75f0e091b5e04a86d703653ae61278ea09d0f03440c1806305660a3409c8eb50d9f1af4367468f80120254743868e9d6f1d043784e91809a067c22e81109d0b039414347038f0a1c0c163470f8ee61c3a356c0d51d091a8e74880948d3b1ab404a405b808a02d403a805b0d3a1a8a75ac0d102113ace26f840d0a16131a758c50b14f91bfe3c586fe9d5f1d7c3774ead8de21d043534eab849a079a754c6591d4f19e43bb878b0f111b963b486e49d073a0c0d8465b8c6a102424a84e10cb51a6634c872a9d4b396429a47398f161ce23bcc77b0ef11ace35980948e4b1e2c3924ea3837e0b7a750c19905913a7e2d08e2e9d0b01340ce8e849d3b083474dc0951d0e1baa374c7830dd1160e0e4858303c51b7e3b986de8d3b1dcc34e4e99808e0254746810c8dfb1e5437e4e97815e0b22350c7850d4138ce31286791c661daa371c6250dc61d3274ac7850dd53a4e0df82e09d231aac3c1869e8d5f1abc04a47118ee61c42747c3e10a591af63b986bc9d1b1af43b986ae8d771e0c35d4e8b8ebe1b42744c7850d993a1e3c286ac9d07025436bce830dad052e034814a8dc3035408746bf8d7e1d7c37046b78db21e1435b46e38f2a1daa349c6930dc53a1614c810e9d071e0c3554e8181361d9e04e82c88d2f1a5c3b3414f80d2053a73fc31d0df7140421d469b8d361bea73ec4a30cc9073e0e781d10c6539a62828e688cb710a4395865b0d331a643bf4e7b89d606a429a41618266058273cc277050939de20885031ceb03ec21e46f78f2a1bda739c6350cb539c627b86808edf1dbc3124e6f8da61c9e3bd87268d8f1a6436347378f2a1cda736c7230e5f1e543974e6b84de09a40594e69837601fc0b94e678c8a120c732c1070899398e12a82169cc314042f683270779397e2f184f7073a0ef272ec6571cb714cc72cc7790ef61d1a72bc00f004a0cc2293c2f50a4d0da61b48b9106ca2e0a1b4ce51172a0da45c04e5587c6067c23385249ca7027c05781c29ca30dec1b18b869c9f01441a9864d06a139363af86be9c97029405580289c9318dc2b98e478cf21d443bd878c88d71934235805107be0d4a722c05107be0d42721c3e70165390606d84229c7f189c316846c8e7b1e0c39e4e3d84a21802293c06d07be0e8a238c4710c5211aa291c527015e148a71dc631050538e6320849b0cb538de28286809c6b19e439b8e338f2a1e1a718c1cd042d38be31a86590ade38b63bb874f8f161d3a715c2270deb19e437a87690f1d38a62f88e2789fa1a02712c4df098d388e31a86410cb5388620a84170051387e26f86690a1610342624e1d83c2080a32bc6350cad) (ReplayFast.packedGroup 6 0xf12106c54b0cfa151209fc0e1028d04e60cb810e8177035c0c78167028d01162f08e50800300046b78a9b16990006000804500aa01145928ed1161d011602280bb0dba088405d8045000204e43bd413d8ace3b5209cc139027e067409e413f82720b1412181c90092018c09f813d01aa1ab408781111bae33ec6e98aab1552083415082a3088a115c0c083cf0a62118431986b30d5e1aac04a8dc90a9e3adc388871f0e7e0d9c1a08585067e083c288876f07fe0ba415a82b1097e1e2a09fc139058a04fc06a86ad1d22083667d81251ba904fe09c813d827a04741658c86827b0b2c67d4139858a090c0e4804900c63b9409c80ad013604f406a819f027e37a46808ded079e14c435986ab1d6e1c7c106821900b209c43018402827f072402482450dd61bc41458125022604fc23082c7079e0f646ff42c79c220f34701413f9c1e0f3c709413d9dca04fc09e811d0da10a5e2c5858f0c6504f60e482430566083c3778705058e317209ccee504860724024806304be04f406a810f02220a2c222865102721bac6f48d01155a2abc6f68125079e14c46de8deb0d661aac04a829708ae11843498eb70e3e1cfc3198de703c6083c288854f06ce160c2c28581056a13043ad840307fe1d942ea860882733b9474884670272091468081251bd504e609c81251c1e0f34700413d9dca090c0e4804900c604fc1598245027a0f6c068811d051a1c1c2878d12827b04fc772813c8d3b12f4296413f9a020474647413d8486072402482b3048a083c1e486ef1d161c1476e828d18ba328c09283cd194a326422c852d0a5612f429c813f027a1364065815102aa104c07f803b17610b1602481c904861ba416582c51dca1a7412286ed033e1b0409186f19a220f3c68946ed87920b1402686ed02461e0c6888bcb07a2019c0628d1704a202ca376c3c9058a01346098c390d8204941e88c3b187e3a44128801d1d921bc2374cc29024633ea360c6c118711a7661681231a010b161628c5d02462fda162c11b023a304a110c77b04421dec02282c505a21a72163c28d058d1a7612181c905a61bb46de42c585a20b4c0e48dbd0d3a0b4c6de81c904860acc10786ef0e0a0614162828b1d9e30a40c8810f019e003c5d246c1879e30f21edcca3079e329a05dc04503921dec7688afd161e02ec1ed8afc8d63140c34043db96be2e241ed82cb16d50f6e0bd81c9009209141e783cd17162dfc1ed8ae501aa067c233811087b7072412182b3041e1bbc382828d1db902ee54c83db0ee501160008ccd167601143588cf10176048c092811d1afa308c6cd8c7301aa1ab47488d871b3a1b041e78d9885ef0be417b86328d8333c40bd86c104891ac66be82d30ef50916031824505661ac2000c001171e02f437481f11ab531a616c8680971f3b440008b0f164b02fc5c44acd85aa1a023b9cb6b0ee62b3254ccacd02a62c3a000c0010dd22a6454dc1f11a712a660008b4c8f1f09dc141478784e21a2c16e46dd83e23312000c6e9000207c40fc8d5c8da307c4634469d8d3a2f72366c19f021d1a9e2f185cc8d3b1e0c61440018ef600041edc2cb16bd04e65928d1081a715642ba40018dd2090c0e4806300921dec06980c5018e2bf45b58b0f157a3b945c482b302aa1b34368820f027206bc0008e950d3e1a741f4807681a7034c57e422185a63362069c6e90486072403180490ef60f6c5c78ee51b3e2a6454d8b6b161e0acc36e86a702721b34107800101a60884111869f035e1bbc74a807709d23a2c34e87870f1e04f26cfc155161d2e3e12181c9171e2dac15981850f063a1c1078acd15ca1bbc76b87051d852e3e037824303922dac76c86ed8566083c6cf86ee87b71ba412181c900c601243bd86ed1d363b945b58abd161e0acc74380670d9a083c57281af0dde3a54026852f1d161a7409e83c9097a14345c5819f1caa02cc5bf825107b62e3a74dc6ed0dd2090c0e4877b16d60acc36e820f019e1bbc5668d9f8e0a367a376c6e90486072403180491dc63a6c7728b6b157a0acc033820f0dda3a5435e869d1d6a0f24572804d0166067c5c583cf17113a6e77186e904860724031804916d62af4159818500ce083c3768e950d7a1a7475a83c915ca013474d4ee38ef609447688abd1dc608c42e54ee5830a05ec6804ee382a2022c587803b02a62b32768c77b05a62d7a6cfc2d31dba0a2c76b8ed09a5317a434046e9967634a40ff8d9e8d97140434041398566091436586e90272001c10741398566061409c425d83420972770c0ff01b20a0a76fc6011d8f157c2e64ec58942104473f42e385c60cfa75ec5e504713ab60d780770d421b62721c2f30669097612e8e429ca315642e64d758abe16625a9c5df0b9900ce10f80328f130eb403b477b8ef635d43c48b529c4b1bf43c34d3f85da0cc2684c02706651b3e08586cf02751dee3bd8ec48da304e4368820e964b0f346844795833a1b823c9c5e30d011e4672385708f1f1cdc28684c4838f0bb419a40338066071c03a8ead04191e2e2ea8e3285e70bcc17886328f1307c469f478382b21dca375c2b3048a0724375477b83de07d459246eb8dd6083a3b9c0cf0db9143e0c6850e8d4f091435346a380be1a8a235c46b08d91b7612286dc8edf0f3c75e4769848e3b1a2c1c04b0b05016e02f805a821305f4084476186fa)) (q (ReplayFast.packedGroup 6 0x218a287cc3b0a1e03a43cf4b4980da01ac0224b478aae15da598c3ad08592c6e1d683a717b92c1e0e181a9196d005600a885b0fb52bd6033806b04712b6e033806b0bde08e2119c06700d608ca55bc4ab0875216e033806b1d791fb634684fb0f7f17943404015802a1fe2233c06700d2140c07d8174858b019c03482c4870713ec24f86b28437302c0aa8ba0802b0abc43c8c29002a086c23380a3003e079c0358d1f0f7e0e0c69a47bf80d201ac65e80a3003e079c16582d317a1119e051801f03ce01ac23387bf166207fc6b847bf80ce01ac0f887bf15b62adc16582d316922c1c14681550f79119e0358069191d0e0e0fa8b1a843b16d4431421b843a19fc61482af10f2028c10c809700da019c035821b059609c402285cb0bee0e0c15984670b5216d442d446797c6087c6a64383803e028c0f3806700d20e0c3f685b503b6331a1c1c383043e321c661438397522ee41468bc08437087433e80a30142086c61f422587061daa10dc067059a086c5de421d844a0b4c10e8bbd0146007c0f3806b00d2332466781f515e9087616980a3003e079c035821d08ce1efc59881fb1ad91efe0f881ef168d119e051801f03ce01ac233421d859a0b4c033821b8566087410f821b17b5089661482af10f2005466687bf04492f466328bd10f791efe10c80a3012e1f341388bbb0f9a1efc3208bed0f791f3634587048f7f01b40358045014a028c3e687bf0bc6315a3dfc7bf026620323e6c5dd0f9a2f4c4234bbb814a02840368069187a14ac26b4225844a2eec5decbbd19452eee10c80a3012e0b543828270844b028c00f81e70432025c036806700d601a45dd8c4d1992335465e8225199e0b5416582710d02334c2f48cd7051a0ea43ef4bbd80ce01a410f821b177908765ea821d1a75337e03680670785331631a8cc4999b1a3434082190146028404b85df04e230fe16482de97a3019c0358bd102aa33a25e9c0670f9a1f14424807304c6076c5e947cd857a19ac31a84e3187e1f34662cea7164130fe033806b00d204cc0398ca3177a086c5dd4b218b761962233cd35163607d468f401580ce01a400a82c589fe06fc0b940158146007c0f382bd0cd60294050801500ce01a42338cc50a0a0b140ba82d3059a0b5c07280fb0d0217442f68c3f0a1e1fac5908850987f028c00f81e70fc6209c590c1db1641143e273850e88cf0af433585dd199a119c33f850309f2336466f806d00d630fa66fc66b01ca143c3d687eb108a190432d4467999a177415e866b0c6a019c034817501ca03ec66c850f0f5a1fac24a84670ed5143e31a848d0f1a1dac395850e99b318d43d387e3104a3a9c71c4ccd80ce01a426e84ed09d205d407d8824998b0af4335863500ce01a43d287df101e38e43bc8c510ed61374273817501f62022628c06d00d6176c6284b2180d6328c63282b31a4a2c840fa8d3a98cb34dc632828d1a3d32fe2478c99881210a25f7c06d00d213d464c4bed82661fa25cfcbed173e05545f74cbb880e11f42144ca789de1914083847d01d21134652ce6d0851328e033806b00d22edc65e821d197d326620984d8992319fc0b94c8f95ea07c46644c8799760a346254c73851a2b5c0f88c4a954f19ac035806905762a9c7124c579dbe172a628c045102130fe2e687818c5e0a1a148c64105211a6e0338069196e2efc0ad8c0485230a44739869b0f0130ee036806b0bb630ea61ec06d00d23aba61dc0450fd930e63f1848d0fd51a6634c8428985b19243324c29803a02840874c238d2e1dc22a5c54b0ed5304e31a86570eee1d3c38d861d0add2fde12981cd03d1112e01e808e83ab1864310844a83a7074c0ea863297971ce43a28534976303445564ba589fa0edc34040c7818e06540594b8f9b8a0dcc6ec4b8b87ca0d5a5b5c2d3059a36c2592c04d1649200e27f849f082239d2182c30b060a200a5afc609169b1a5c3be4b3b8b9e178c1d14b2580a211c2352c6a500ed2c3e3a4878c95fb178c2e44aaf84b2079a556c0471d19045e0cb80dd022d2aae1f183568d070f7c3414aa9846203140474a9b8a0a02240bb4a99849e0b223c5c5510add1d66203847708511d363ac874c8f071a1c340477b89f61a023b9c4fb06811dbe27d843a8eb7106426a474781ae051a38fc4131cfd1c1e209843a8e0b177c340468385ea0d4a19cc6830d010cbe197801306711bc6317857a8d0b1a1434046ef89be14d2376c4f5082610f2375c7250e9e15b431084268dd30c0472f46dd88261102368c65108e51b06208843e8d771a342a146b3882210f2356c3270af51aae2d686588d271a24340458f8ab2171a2c5c68d037e0b722c2c4f7073a134a2c1c55d0051152e39384288a8b1a2c340451f8e8a1d1c392850f8ef210a430d8e7289830fd42ea83b081f303e422044bf8aba156c01442c78826134a0dec4e1058d06de0de81b70165119e3bc8e2288af03ec14344038ab215da1edcea70cad0e0e3bc8e7286831a3434042c78812132212ac2551d410b162828e690166019c0b942b589ee13620c2c2ed07060d42084c185030604220c2c18518a2062c66f4185831206140c68c568213061c0c28c9080eb00c402380b700ea042435d869e80eb056c03a42b18abe171a151c4ff02ed0a8627984fd0292003c04642458a3e10642694221832e03740a3420f8be2) (ReplayFast.packedGroup 6 0x1e8423f87a890b70144026841108dd212605580a70c9214aa3f2c0b51c2a01343f28ca89087013c026884918f11e76421879c8fcb01443f284471c0d2146028804d172e2bac2238b848fcb02d442d8aa7009a0144238804f055a1f940f0885110752a9e026805108e2013c6d38b4118f204843d4485b816a376c406c0ab014e0144026852b0a5219243fec41908dd1f7e05580a7009a1f7c40681210ffa3232406c0ab014e377c3fec687185a14aa3efc0ab014e1a1c616852b16c91f265b1811f15bd02d63db87df016a216a352c3050d4a2b2402686bf82322b7a352c04d16160c16182811d02462fca182cc0f0236316a0b5c1e30d7e043209dce370f9102d605a82af1019034627b8792816b02ac0538529097a14ac251809900a2013400d800b03861a1c0a884f90d020abc5538c2b02d6059c2f0833516c2372c6448bdf19b6370c01680b501a2060c1b0813b0ffa3a2c18286a4954f01345b0811b1911216e1578dda90b30134575885916291f7e15787de90b30464569484983f232c23efc7b7014e02ac254852b1092216442d80a7015614ac02687ef0fbe20ea43cc04f055e360a42dc051009e386470385811b452166028804f10a3191c6ba484f80a2373a424c64b0d55211e08e812317f121161b68caa908707843d84833960a07dc5844827904a2c140f98b02904b07e41008cee904311347368426903f34ac0fc8b26902b03ec14448118bde1bc4141480f809e013413b82a4901b01346448b61023a33f2405c1f117292026028804f0aae16623c4c05116ba07c46a341878172061c0ac84c30f123b3406747f98026006c01080271c4210fa387c70f0e2d1fd61f283528fb733e40fa8cf68f8f0bbc1d140cf819e056409d44cf899e053a309c1cf03cd0bf617e86328c1f183c33d86128f8b0a2c14682c916d91b3e0c180d102a6046436741b7836e1c723dcc7770e9e15b23d2c63d0cad1e7e32886328e3b13fc2a4469b873a0f121d7c3af0e3a1d52312c27b01ea0a1a26bc5f1011208da111c03d0125082e036806b1d8d029612f860881471924355405d90b60002022c6470d55000600087f8803b1cbc22640018fea189402e87db058a1f5c00a868d0f3e088c1628c29014a12f4099800101461992000c06900ce2efc039801d001a12b425880ff0d3614fc29e8cdd001a01b4010806b00d201143e38001066a202c3d281070f89029600a820a81470294051806d00d6189c3238bbc84171a34105884f09e6088c036806909ae136442188330a12101465387b88ff713bc0748cba8fd713f434687928c4b189402ec05d10f11eb63d685768fd3076c2b947e381fe0a22312c0150d0e1894331864910851f1603380690fd220343fd84c315ae31541b98c528c4b18943f185090f8a01b403484f909ad1fa63f48bb3074e2eba3f4c3a9075632523f1c7f5088a005461480a501460284164852b00d601a466e8dbf05661ee40838c7c8c4b111400a80a5014201a431285250f8a337442781330fad1f7e0838c8c8f8b2164285884e8f3f028c00f81e68c4b111434380150c4a198a380c06d00ce17b41e146ab8d0e198a312c0a5014201b403486290a56136a287c6310509129e0e182dc85732c3c29a4223894e30b202ec7f5185200543ed850f0c4a01745f787d70d56088c3b98844844718d4051806700d6007c03484e5026609d415e866b19a22efc62782230cf21c0415c828d03ce332a355c7db0a1e005431287d704ea0af403380690ba21aac2728133154e2efc10f8cc08d570174105cbef109d017641987db0a1e005431287c50fae13bc32082bd0c6a19ac036806b008a1f1c3cf85d10bbe1c6c3bb805d102a1aac408405d80420034036806b008a1f1c19b801500ce00740348073177e04cc02e84d90c6203fc142405d80e613bc15e86350cd61c6c3bb878d0e3a01b403580451852019c02e80691092211c1858e2317b22ebc1d98be51786125423d820b01a20f2c1fb812f15591e7e13a8641057a18d4335806d00ce01ac03485cd0c5a153c26c879f00e62efc099884e8f8f01b403385e307851f1633f801500da01ac2e687ad8c5e0a0a3cfcc51101238cc204880c8c4b119c16288250fd609d432086350cd61eb424a879f0cfe137428284f9101e2114204806d00d601142e688510a9e0c2c31287a78e56109a3cfc2c5104a1eb43f5864100ce01a40ba80e51776196c422479b8bce1a02287c7db002a143c3cf87a717de0af431a866b00da01ac23387c50f36137c71c87770e36176c02287c68f4f00543cf863500da01a43eb87df09ba139c26f87a7104238e461e84d709b21dd440f8509080a1cbc73347df8a5e0af433587e3091a1f7a3f1c06d00d633642ed8045104d1f7e15e86350cd601b40338e230eee1c6c2e885dd18a21ef628283c28f3f14bc15e86350cd630ec3de846718721f8c273878d0e561d243cf84e700ce01a43ef81a502e605bc27c8b068fbf139c03680670a6e14d42848ba90a0a13e43ef87e908122c6c2134ba989ce01b4033806902ea135c583c0e5197e1fa2287c0150a1e2ea43f18bef0fd204cc0a8852f0142025c0348b070f3d2ea62758ba90c6a1f6c15e866b0bb61c6c3bb8e390f712ef62e685cf0bbe18025d4c06d00d60114431450f89d61f6c15e86350cd612345a4850f0c8239cc3bb871b0bb6))) (q (q (ReplayFast.packedGroup 6 0x2b1e028804d0c5a189c23947ff8a1621023c4c04f0f122d845638d7e8f131e241b387fe8f1301446e580510f122d7256fc6310c5611ca3d7c63f1ce50d8e028836315660da45c3436380a20fec1b483630f5d21e6224883d0b7220fa421c8431be20e046fa484386ee0de4706436b86c20db41b58dfc87f70dac1fd47af80a20da45cc43fb86ce0db470b41d586b621e41fd81d50f5e1a3456f836706c20dac4218b271bb20b4c2a64843908637da593c7af15be07541b58367009e36840fa8db495bf075456f87ae963707c46aa4adf80a22aca3d7c1d507f621e40288369170e1ebc1ad804f15be2cfc5c8835d16f2210c594868d0a9a0b4c0f78b5495bf01441b4836386c62e52421c01b001610e4409c4fd06611ebe0288b5d16c60d8c5b04539886e2c9a0eac1d507f621e41ad801b00161ebc29c8b9306ba2dec21b8331160e1a34421453990f20fec0ea87af10260d6c29c853b15be0d7458d4b27960e210a58dc68116fa2c1e21b8b0895bf1ebc0ea887907f6204c5ca4abf97120eac55f481386b6006c005836506be2ddc5c9843706622c2429d88428f5f07541fd887906b6014400d800b17022e1429d87af06e22c1c5b947af83aa01445c347a989c232622d9c1ef16a107561fd8051009a07541b983611c0e326c29e85b31a151e26028804f06ce1e246bd41d590f20fec56f853b0a72204c23a8b1b093e12b421b87a90d021ed402881d51bde0db46fd41d58ba218fc1b3837f0cae1ddc3ba874f0e5e07542b685e10f5d2c6e1ad8051009e1a045848b1506ce362c0f88d4e962b013c6c681f11aa12c2600d800b066a17b41984b07886e0cd419885ed10852b7e028804f15be36540f88d5695bf0d9c56f4af18036002c19a8edb06612b7e0278da303e23582409c35b00a2013400d80170016204c21b8335066203fc2f68e370a8214ec56f811d193e0d9c6544adf9a320d9c687481380a2013456f83671be6324c29e881295bf37e464a853d023a3412563c1f11a910fee1fd885695672acc1be837f1c192ace70283811c1121e6563887900a22b2c1fd8ab2958f21e40288acb18620df40288acb009a2fd461a8c330a7a16cc6084ab580a22b2c0278c2103e2307243cc7c507f621e4559c0590f5521e63e2836b06ce01346218c410a7a305442387b68fbb195c34a87748f8b1f7456743fb8a5e059c1fd8acf0a5e0fec0b380510f8a2e0242dc35f16ed1f161fd87c490a318b4313846e9087005c0058e3701fd1f160b380b50152029c027804d167a2b9c4218b91092e122c23f882d107e216c32887c50fe1210e0b3835b016a3b045bb835f17290fee0b3835b016a013c1fd88431d82214443c836103e2363243cc051009e07c46c9485182ce21441b080511aa921461fd884306b602d476081671aa1210e421836b02ce013c6af81f11b41210e05a887902ce014470247df86c237ea2d9c11d0f6d166e1b68c448b2f166c3138596888f140435943fb82ce013c61281f1183d059e1ad80b500a221440b38b5d06fa111c6e683fb1d82309a1fdc85100a2059c5ae804d190a046c3db416782ce16cc1be835b016a02ac05384b90a56210a0b3c5b306e60df442883eb07e20fec1fc835b016a014402684450f6e2acc0b387df1d82324c409c11d1a05059e053809900a2013c026801b0016070c0b3816d05ae0b3440986810bc60ccc6498d8b1bca1da467048138d0217b42f3881295671edc2d9837f10a201440268ab302363282559c8510b660dfc0288c36954f0e742e345b3816a16cc43cc49709321ed22d9c05110a22e0c0278b39009a2b8c1f583fb06b602d40538099097211142d98b0d03860b345b48189051a091c3b48afb02d2059c55d8acb00be033474c45b386b602d40288851170612ec0268ae307e22e1c1b88b731d822b2c08c87b50f4616cc19387ae90a717c404483c690a30fe4437836706ca0d8c1ad80b5173212ec345836506c60d9c5cc835d16fa10cc1ad8681109f006c00585e90bce0cca424c5031d7d060e0c18bb0904313d43404805900a2b1c5588155158920164028ab502b22bc2402c15b02a62aca3ffc05116ba0d945b347dd80a22b541b28aca8f6301440268aed06ca2b8a323c051162e0d94586433d80a216ac19e8b86816b0abc05a86870cc6191c42487b1109e013c3ee8d828fd3179c2ba46a58bb61fa2325c04d0d49040608181010d1d111e1b383731b8102d6343844700a20ab405a84a9095e0e1c18082af0c951fbe0918c628c97111c23a86630c76191c424884f10f2192c3eec5811bc5192e3f7882910a620ec2738407020e2082156c64b055a1aaa05ac7dd0d0e02d402882af0cc621245b283671b9d1f763438051009e01343ee87ff055e198c3238849100a31e464f858119611ffe08387ff0c920abc355480d83e207d455382d31a81111e4068851088e013c6d381f91c352146223880d172d210e0288b9706ce382a3efc051009a0d9c64e811d1a191e762038426888f014402782ab0d0e0abc3328c2d0fbe203432387a90f3a214442184471b290aae32582ab101d2b4e028804f16721ff669381fb1ae51f960f781f116a902d63f28849016a02ac0538051009a14ac3fe8528954f01346358b29023a33aa400c04f009a2cfc63b811d19e51e863d08801106e12643ff48018906121c40047a18f56) (ReplayFast.packedGroup 6 0xd2423442fd85f60bf2432c47b091a296242dc85b10ca2484274892c90cb13ac2788a1090b713b427384ef12451cae395842c90ab29ec23b8a6090a719342c9484f9c8e15ba422c64d0b3903e6280832901f1201e00488069027174c4094843883600a241dc12d037920e621588378e561d52414ce35037920960cb80dd0291208e2d68608902716b4404c71b0f471ddc32e4529891e1e8a20ec41d0c650da61b485288ffb1bac3bb47db971e2d8a3e2c0e90cb51ee634485488f6709ac11d47b19cb2197219ec26d06791eae3bb86568f47122c23b88a68f43120445e45818c7e160209dc5a102751e5e41287da82c30afc0b0478986da216a1b5c36b10851da62708cbe8d3713dc34d405b880e329a016c02d00b51d8627d8ab68543066c15041c9806207223acc50510a51d1e27387588273037409c44038bce100a3a1c6351c71163e2f0858e8997066c265471d84a638c238cc3e308b20612381c3f50a651b3e25585428d8706fc38e46bd894210ea349c301070d19862d181db0bb61e2a32fc5d30ad9191e2ac85e10aed16f659d85c88b73182c5a6865c854b18c41524581880e16022d9c931057e27222c0c58108f632922c0c47b080e113a2a0c4fb087914ee1b3816687f716ec2d38a0686d30fec1b4452987f62e543b08b9887f70fec55944cf8b7a16ec50044cb81c6133a1f5c05911d10f4e20984d486c7066c3a3416189ca05821b0c56300510d0e273848d18250cf63458610820b1ff40fa810485cf178c2b2839b0b8d075623e8483091229020e2c5d90ad904ee31e85510f721962086c10d1046120440e410d891a11ec41b40198a0a05da004c04d001200643d88ae680cb09dc14340198032002402683671089002600c806506c20d9c1b680091bf5042e280844080cb00640048b64806b13842048426801300241ad83630f1200640ea80350f6e046c5ca806502160434219835b009e2cf42c088670b7221944278544821b046c1ad806502162e5406680e50afe071409d884f067a2c445c483d305ce04341c1853d10f22e4a086c04f167a12e422282cd06862db43898189051a393408641c585ae2c4209dc11b06b60194219868080cb006c005833506622c2409d80650aae2024583865f096d04ee33084bb0a822c42032c04f172a019441480e90275042e32f84ad094602d4224810b107216dc5ca410b809e202441d8b9500cb160459e4035975e0752004c35b03aa0fac08c810b0f56019400487a307e61ecc4278692801307541f58119021602fc0be801906ca0d9c1d284cb15820ee45c68009006a2cb2004c01905ce0d9c1b2804f1686075408c8797079a03340218b2d038a002438c8392899700c45d843eb80321e241f582d306ca0d9c02783ed96862d5c0f78b2c87d70d9c323433d8036002c1db85e106650a9e5878536854313440a4424389861b3a0d7c631054d059e3e2837306f23822085c52f02cd006600c8051009e042c58d8d92821700641bf8051009e042c6cb416989ee0f0a085c01906fe01440f88d58820b07c469e401980a207545ae8019020a2e0c0b48b0d04862e042978051009a2b8c0be80cd0232042c35e86db0d861d0c0538099002e002c05f81af02a2056c0a98abb15f602340458149054217c425e86810a762e141e78510848701440268ae303aa2d7400c8169161a05f4066811902161af436d8b81017e059c0d7815102b6090c55d41678a62059a121c05104860cf45a54243817e01440268ae302fa033408c810b0d7a1b6c0278b39014e005c0318243155a0fac0d7814702a62bea19ec0990016022c0278051167208b411fc5b3164507260ad80b700ed05a602881051706013457180cd067a2e04028804d15c60b345b48189009e2ce41698b51047e0a340e480c107da3a643b4805f15f605a455d43ed80a202ac05383cf07d60f2c1f68b8516fe215429484cb0f990cf6028810517062ecc19e883f0b7e2e1a19ec051020a2e0c2a081c909fe0d6c24f8af08393013c0288b39009a2b8c0538099002e1c0c5c282d3059a2d445b48b8101820f3c3b4814715f504160288761170100660288b8100321d845c140658036002c27d8812803301445c087a103aa01345718b5d06b6006c00587b7020e04640828b0d0a7e150429e8b850d0200642f885ef06662dea00cc3cf009e014459c833d003208fc1238b6a803301940278051167202a402180190d5e1b7c0e4821716950196028806300ca2d2c2e08b7e867b014406082d316a107260e48243067a078a5d9c5410a7e0d6c2568af195e22dea0c3c037030d2ec60ad8eac975f04643db4ba98c5a11023d0c05116ba1114028835b0f422e0c15784b88a7312ec25c8501082211020eac1d50a722dee0288b6516e62e041b88b8696cb216c5be835d17292c561b88b80960f01440278ab58c9a166242dc36510b514e6028804f0a722ad41b98d93156a0dcc29c805116352ad629c81d500a21f166f7837f1be9166e3be865c8a730d9c1b08b1503ab0d8c1ad801b00162ad40ea8331086e14e41b3859a8a730d6c00d800b066210dc3e241d58f120d8c0ea850906b6006c0058b65086e2c1c19a8577086e2b1c29c8661096d2d9655a8b650b362b3a5b2cab506ce2c9e1b28ad4956b2ad43c48363086e002c00d835b066a2c1c0ea8509066214e433084b70aee)) (q (ReplayFast.packedGroup 6 0x2a84320863f055226aa550c5d10d1a13ec2a6847504492a7e0a381b3801e06ca54bca971542047406e8a9e954717440ad815d02be2a8c469863f04492a966038c0906ce2b12551caa515462a5c1b388ac839b073406e8c0484a7066c0a3419f833e04520e6c1a5060903b64bc8073134622ec0838a14819b033407641b3804a0cca076c17d0232056c01880ed036504460e6825303cd037606e811094ef29dc522848d150d0f7e1ef82f506b1324e1ee83d10a65323e1ce82b4991303540894c8784b607b2377c50b0ddd0ae627582b8990b13bc074842c930315841a6859892e703ec73c488f8c6218ac236488d92e6223c246888c92eb25d44c0848f112925ce24d849512e531f62f1878298c314041e34c5f857e1c6a60cc2a90f1d0a9e15f82a6831f063c0a343d389ea0f4a5fec11d18d51126028804d18be11246864859809a21646308c19023a2ff2630c11b02463182632cdcd0892322a207c0cd081e113262bc65110811c0e274870298ab04cc7594a6189ce12345304b4d969a1962629c11b02322c5a628c4ef07b51d363a68588895312a45924c4f880e1a6634c8656986718cc21782868c9f193c4074c2d8bbe30ca107c089041d24ce34686c2925724cc49546ad8bda1ab234dc5e30d351ade27986b68e0f17bc61643c189ea1c1a080c04702010efe1e0867f077d060e03081828f4f18dc3d34c4d84d6099c0594c4389c61daa620c03f1cae03fa61fc4ab0a8d30f613d82848f67139420480e9085239bc0b0471d84a2031a03ec07d0f650f162e4871d0b390dae033806d07890d7e1b58b7906be2e6203fc07f0785305627c8c149877048c08c8adc854706fc1514c15982a1364122819b016530b62ae85769593063c0a746bf9ace2e640f88da88bf317e461686108d6f14543ad4305860a2c2c35f8ac881db1adc0764c398cd219ac4e5427f865a09fa61ac31b082a1102619c5f70b911076326841c914b229452184ed143d305e0368c169863139c29b479f88321e7a616c24b04a217220cbc24b042d04460cb8110985706640a74c1785de00a2589c0b1042d2b465898c1715a204745fd489f891a227a589cb1315d2048c62f4b138232046c5894c298bce151217dc2fb074514b604d852c97830f8c1a948098c6a20225c1c2770f3d0d7e1af8b828283050426a427d8c9e09f43194b0985da2ce2578cb0915e128e651c8bc096bb0d941bf8b5c984f17342fc8216984b15dc317855b0aba0a1c0798028967309e413d802884ff0c6c59c427d84fa09fa610c0af06a5307e20c8c1484ff09fc0144c1d95da11245c34b3b84b607a259cc0fb140b189414382790051229627384e914251ffe42b87ff1099122e2458b3b1671122e5078a5709162a0a294c52911491ef604487bc8d0b13fc34240d981b2036c319420f8a0a083a1fdc3fb140a16a45054c1589f2134a609c5590bca15da608c8750b5221aa06fc0df08dd22f62ea8cc4914f1794366c4ff0681124624a88ac890b12143668491093a22f2366c48513da1254453448588f612144f644938c9a165223cc6cd08f2124c23e89f28d9b28cc463848713d511e6455847911a111a623786cd08d1303e176835497f326e432b4bf3880e39925f7c63710250c26185830897db12942a64be589fe15325efc2af05b914b604f852c86130c244ef4307860e16dc3524a5991ae122452c48cd890223325eec473069212ea466c49b11992f6e2408a3097b3193431983618ac20d825eac48911bd2f4e24a88de97a30c5c220459b8b3615ba00ec01d0ee91c2e25086b28d3f1c2c34f459b8ea6166a465c49508f6232a5e5c7570dce3872288c0950e7e14425e0ca6d09c2290a51cc4e709be28e219cc50506712efe26f84831796387a532ca731d66299219cc5e906712ef60f08da48b0f07842c34b89804e108a5c2c2f706b127be18580350ae720dc2b949e384b6184a452cb8513c6120c45248a9971227bc23e88a89767142422647338e66387a5d8c38d068b106c1a282fe975f126c5d74229841208a2304c2630c112ebe1fa8b938b76098c2dc4b8f871a0ef241dc38d10752e2623c849311952e1623f84991179199e33186670c9212ca5a5cb4b170300f40ba4b7f881a142c7334325864a15e25bdc67b05c11cee096873a96db0d241c44b6b8aae15e2429c34910a52da62f3857c96cb396c7394b5188121d7a5a5c17102ea030c04743318022009c1984b3b891a124424a88a89673290c24b89ec9647290c24d88c8844f098c1134395872a0ef258dcd8116c607d46d749b98c8218f44dc42258c6a0892588c0fb0a062c3e2208631050d2c3612580c504e12c2624d8481092e229a578caf1091212744f74af1915212144654abb8162027c13849a98c7e19044d44ab783760b7a559c5990b2a2ab61f2835094f704b4264473b834a05c2399c7330e7529ae20684c4811700ec062808a927324e453584e5127d24e626f84eb12710f6e31a83da94c33a947394a378c9a18ca496c92d143e13c44a0492d89d213ac494433d8bd60cf2495c92b09be1394496492b946e13ac49547a78bb61c6a3aac7a70ea924ce2778932948315742bd493389c2139c4994a1186161baa4bcc95112f2041c44b492389fa150a395c72b0ea924862a8863d1d3d160e2be85770656160a43cc1070e5a1b2409348678c9a) (q (ReplayFast.packedGroup 6 0x66c2694aff96ee0ea45ba4afb85ee0d4257cc011004603fa57bc023004e0cc42c1833495e700fc72140c381860242421c66b18bd036e06d884287572f341d58d06956300ec046435585ee0d52378c67f15621bc41434aef8d121c12573cb390c652a9e2f18aa6954b009c10b825705cd217633582bf0449207e25f857890170fd430343ed8bd21a2471341f983f236b46b581f1173907e65528b4503fe34ca0f9c80b03e621740fc8531103d07e669781f9165507ce1f681ff03e62b965a085311679202e4058ced1ad214c46b1480b90162b940f88cf70a6236aa572cb170a622e6a405c80b1b492b8e34585eb04da1852570c6450b6a11ec6274add96720a1a519c7810af10ca618581c482170ca408548cb8c3a38ba192c557064916f62af8013002216740f38111016216f2463c65d024e1b1c3bf48b9894a2db2440c641135e09dc1418641055226ba3d0c4ef01d2152a0eac1d50f42125424d8a2e8f931f2444048af8a162efa3d0c1d514ba07542478a3288ef1e8446e88c708ee23423d0c7a1119622fa3d0c48d0f41048645788b1091a22e2066c0cd02412ac618d832d08722812387c27b01e60a1a052c5e50e1e08d42f980a4912b101c18584ed084d1ef61ce86a68dbf17c43de45918cfa05da1cbc3970b1b178c15843e585da0d421c9c68911290d762f2823a86b31cfc28942e58b1a164431942e386ba0b8a003cba7000e2ac20f1c1a1059105ae1f28358800f07fc5d0400587960b941c940038312011c14680030d5e3a6436f800703c5000e001800502d52b66765847295af176c2ec8970959f125424d8a3a959708040fd8d66958b117c22a8632824333fc585812118b525d671189b6876b0ed4566488d911a25d20a0c4f9028120ce4198d4b1b0a07c45b34833906607e40f98b1e9067348c0ff8b348f2f1e5c4198b16954b07cc0fc8b2e95470fb442ecce703f22c0a1f6c1ff03e62c120fbc3ed154621740fb83ed1546217458e4aa387da07f40ff81f3166507de0fb8b188bf3177c2fc4aa18cd626fa54fcda503e2358a54bc36706ba2df2548c411146d2a161fa853694db101c23d842882632d2409843278bda0c9a527c40901d210a23bdc6890ef50c9e280832706d508762558540826308740984a4d855e0112436c5e5041521a62f88e368b2718ac317859282cf0db40b3413190d204c210dc21b180105665e28cb302b2302a434c2ad00b921760fc820103fe3482098c06b169221742d185b110d207a4436412f825e04c43474a4782b22f1a522cc1905911096212838689b7106426d45838bda160a51ec62b050515d62f6857492c314041938ba90d59094e012841f056a094c26948d9927613ac53642398472230e062808c912b19fc30648238ba6208a249c1110925151e0df8546910328f424d88c28f93123424a88d88e43123424a88da8e3b2924529859f149d1c662d285ad1489168652385a114990f9e1f3860c8e1f17942af85c88b0f190c2c340df81be11a236dc2590c250d8e15a836309a51b6637587aa8d7b004468446a98076024a350ceab0c0b09e414144518bde2d1a1f3c3e70e390bee20c82fa87db0fb422881f503e2350a228cd3103f635e2212c33709560cca200c63f0a1639721ffc4f309fe052214fc2e507261c3c188429d870613ec24f803f08750a663208b2083d3157c61641d38bda15f20e4c503088106d620886bc836317dc158417f82b6054c5dc417b82f605640a98bc882f72f0c0ad8cb8823f047c5d141559aea180208fcc0302aa3032078c11f01e105765a6860a823f16a42da85bb150903c60788a8b0b4e2a1a078c5a30b622a42077c5b71515033e0fa8c76819b1f24092811d1915032e0658125023a31fa065c0cb15b90326064812517f9032e08f8b5481932ca408f8ad880ef07b40f4829f039d012e010833280130694004868d09f610dc2a6403183a6085a004c1a50d1a13ec2a6845101e202dc0ae8031084a14bc06681b50706017c4408719001203740cf8e910196012c0bd81b10db61ae4077404b95f62bdc57f804b079a0a6414e8af915e605fc1238e82801302dc03781a50d1a14bc5738ae3060a0f3403b817f02f62b8456b82cb00d2032461d80cf15ca0ea40e486a90e420ffc20080090c0a097457740cf974a0f8426887c680ef00c405b81b10db23a243508077074a0ea457283e10f8e12f426880cf15ad22060d2868d09f61522078c0b702ba114401884250a5e03c20dac4250a5e02dc228803102ba048c078c1b50db61ae40784451834a0e0c0ae868d09f6153425584ad12c2225403782a300b22a7c0d2868d0a9a11d42a48509110222242df863f152e1dd4397845106ce311254fc68d034a15242a68719023a22242df8c4506ce30da54bc5bf0cad225627d815d034a1a342a684ab12c2152438c889492c301bc151891e839b074c731415f8bae174c4b0415d834a1a3427d854d095612b40ae8a0f09f60694346854d095610dc1a085490e32056c0aa8151154a066c0af85ef0be22a7a0afc1a50d1a13ec2a685490e3210dc24f84ad02ba0d040af85e30399057e0aa815b154a03740af889595962c9c56741cd917201cc44a415f823a211c1b38bf482bb1a3427d8681034a1a3427d854d086e127c25584750a921c640ad815d02be055455181cd152e1a3427d854d093e) (ReplayFast.packedGroup 6 0x40c171811b0e26196c1ac4427809e109c08e8ae4884f013c0268c790a6231d21f4cb0718210cfe71187750dee1df43ae877709ce190431a8ac700a2013c19f81e1156a21aa19fc72500a2013408c858710d6193423984050eda1fda08cc04f0c42188c21482930232046c58241058196215c2a080c908ea12d43db850910ea11141ad81050fe50b3e1678680820b190441784e716ca0cfc53081a703561e64711877f0e921dd437b87770e4a02a4053804305921fdc16186af0e220b8c1f48acd02090fa633585d10cf6089416f82bd0fb209b4434886f0e06205a19fc3e907de205c43782e98bd21512161c27503be0b0c14742e385c60cfc174842687ff2b443db40c9809a0ffc3db80cb10ae032424d848f1059032606483cd0fe51506065804d00ca0aa44078651170e0ffe06687b68197191c06584fd07fd032e065868d07da1e6c1ff44258a820a1a1ffc0510036002c21283888197032c1548bc4847f03fc03240cb81961fca10dc49501d21caa082c051009e041411f8ad28197032c3db41ef81fe0a1a065c21b0a120e2423a84a5095621d43208e230eea1cbc4208bf3105d0326027804d0f2e032c0f780c8879b013416982cb10022034574828d16dd086e5e2868d04362c941e686cf107d033e02680cf15d10f36592804f009a2104244810715d2203463b421b88ea129425583cd0c82388c3bb8725043620f42dd881d014e005c49987c109de03a41cc8699106a1014279814709a9086e23a8e230eee1c94083821b00a2013c0268c7b175e07c4636421b89561a342dd882b04361b0c3e543cd894a2f1441f8107095620b4027804d002e002c1ff83cd12661f3c07f8ac381d22fc21ffc4ab105a013400b800b12661f3c07f80e915850f360fa83cd09560b4c416868d014e02640268017001624cc2a487cf01fe0ffc27e80e9011a2e7a5e2c04f10652f0e23e879c8a8318c42a04b33809a005c005810701d203fc5fd46cf8a8e1f3c026801700161b3c41687b501fe03a45994bb789e62bba36ec4f50db9033e027804d019e31fa1e6c04f009a319c0f88c6e867f0f3419f4b8781f612d25c0c21b0f752a1e07d84ce83df013c0fd81ef167d29b63348c428a6702242f8823a8a1f1764299438980a20e22152c051009e013415286d0839303ec28781c88d9f13ec36749e389f6150a4a5c4e510850a7e14f81bc91fb07ec59f459f8aa2167c2b647df807e2e022dbc2bd057e23f22d5c5ab150e16dc50345ab8b56168c500436586ca2e543ef8e088b2718bc31586310b32278c2c942578b8e173412b80308a772b8c07743658a760d945c3490192960b0448044cf8a06110a10dc4ef01d229b20acc1590435054e6838ce302a630ba0acc15902b6054c5db40ef81de16d426785bf13fd03be5e180ef14152f0e2d884ce87af0f441ee83d71c212f062f68b4687570eac68a4a858c7e2a122f5c5eb1da511de710844083ab075423b441f8842107c01441958a9a06542a14bbf886239025dcc66b13a92ebe60e8b9a975317942b382130b912e9e31a8ea8974b142c4f944c3898638fa024c047009231ea5d1c5650742173a4a9c2c112a52e8652b848f15051e1e056809b033a06443c34b9382de05dc27c8c2a8e5713b4185872b0651261e315862f0b2925be4b78a230bba261a4b7c5db0bb225ba412c1a9091e1eca0a5c6370ba6210a071c14d029620940718025015e0d4c2394b7587ea182a5b6c48d0f51012e006804a96bf18f42d4865890a32504246892e8a2317542e98a2489872f0442843d580c2130c1ea8510969b0ea45a64b5588221dba5a6c3cb0d452d1649784eb14852d0660d8c5318c52c3652a84e71501117635b8515031e1522110c45d04421d6a54bc4d309b10386070814c950b19044d54a4f8a0234a2508c645137927be2ec8a1087331384527436586ca2a5a129c39904a500161d380048a8f1a342a342e3879a0b8a4c0c22d1619248e2808bd08ffb19344c042c789ea0b1a0d8c5df03610a76208829c8f63177c61346ef8bb227ba36cc5d7172512162eb8bae88f3121423c462989fa2fb2260c4e909810e5627b8394877300f417783b906650a9631482a486ab189c31783548d731a2449146658d0e1992299c4e90616123436c440f89361ec473d42058ffa19720d6c4e91509055e75981570ddd05f62d481e1040903ae203863f091a139c7398a610eee1dd43bf87250e5e1d24536879d089a103c299803702fa046407580bf0d7206b2405c5d51015152e31c854a96771a345f2401d803a195a59acb5f0cb128462768a108f4318e43d04b33820e11f45fd454789fe151a595c5510b0d2c9e16085d70ed52c7e27e8548844f175c11346f594e604cc4a34521982a0e7c05981418a420502115c2c100e613c437a822a945f18dc31c89e893cf0e741b1842101fe00fc01d869a917f28d424a88d2915317342e382570c010f9e1f386148a5314a445489e7117e121c517406380c63a72237c46f01aa11a2127c24f04e2026c54c4665855e0a0c3158664839f073c59d40d38bc2034a3b6c66b04ea1db22c2c4190b091d463b287510b0d1ebe24087ae963b283c4fd848113e52c660f881ff1b21037622e80dc8b5f16bc2d68a0e9617101c31f869896131a1c5ef495d85820afc4ae4b0380a22c22086c1d5021a1ed2269c147029a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4083811717fe1fbc57640a5814a057a0c3c68d1d45029606480fb0a0619d44df8a03141a149415e8967161e0c040e2813b0efa282434b85e50512029435882d5023704440fb40c9941e03bc064811b0a822a84501899d141a27b448f86410ba63142064c0ef0192061c064811b140628342e98aa1133a27b4320814907b6278427389fb01a31a34068411b8236283a0c3c48b08ea151c28a8478823703bc06485410cee19d4501899d141a27b40c3864113c2195c3bb86e90dd5032650780ef019215044ce8641145e046c50140c98192057e4df82bf123d03260778a0f0a621504064411b954228344f689f70cae174c2708ea6819306dc3208657019227b45178aa1141a046c4fb40c98eee1ce43928aa113d227d427084090f5200d440480c901ca0c0409e815e836f28bc5508999132e06dc4094545837e2cea298ca0f0a62150624889ec8a63280c4df89f713da07143bb82bd0e4a19dc33a86eb13de10243d4830101ca27843bb873912ce04f6282813c8a4b280c2d78a0c838b1964320899c836f264c270899481931de43bb8a2f1542032438d81b713ca29b44eb415f838a057c4ff42b18bfa17fc05941af835e0ac2290c4350509147e5e586608a1f076c49044d589d62e9a1d6c5a913f905ee20883cc819303240bd89da875705dc01e8aa8874f140c376843d082e01420bacaa30755005e00b8abf074e0eb455e405180a205d225fc5030dda10f42218417082a0ccc25f803d00a102a628180a8897f1f7c199440189be1002256cc210dc1063605080ad031912a657c828688ef07042a64449818a0242005c00b08ed107e005841e884f002c29043e780160f9a206c00b103d0ffe0058adc87d3002c57b40db8016036a1b0c00b06c10f360058bd8878b002c378438980162b9a13ec00b04f90d6600584be867f002c626430980163092171c00b182d0aae0058b3884ff002c13f42a580162812148c00b0b05031e00580c684bb002c12e423f801639aa059c00b016500a60058028841f002c71041f38b6a05220bdc5d90ba6277205aca0b13be02d40bd89f8838b176c2e98962836f138427689d8835f39142ce418d801602bc0db41878b5a19dc18581490c32186c3aa865e82fb13b4185850f0c32186c3aa81c482f70fd46fb414993de1eaa067c495019d04f6044820f02ea0e3453d41378abe0f1209ac50518f9049e3b6856b0069046e2708812823319045d34105826a04dc34740eb80462e22067c9ef0f45032e15e876a819317542ec89fe816b27ac1848a00815718cc053c00b027902664f78762811b0ca441b889480a32b240bb401b8d12183200bcaff1571002e00580a70036014415782ab051219942568ee1002e2a642c54051803602d428488070952014400582890cca0a0c25786311dc2023405d816d0231023600d80510d0e04141704051855e006a027c5ef0f5901362f68784802f005c00580ff00871a34749401b900e1edc02780c90196215c02887af0efe1d2436387770e4a1204222804301d6006c25a804d0fce1f8427c8b80809b01340838c8b079a033a00dc4dd10ae02ac0538099009a006c00b800b0a02140c27a808d0746070c0a487c30fce06a473d81070892049c5d58c5d189214dc219818702f503ae3d7877f0e921dd439784810a16103473d8e6701d61eec28187e0809f032422280510086032c42b80ab014e013c02687b50fe2120c083811b109614942858aeb195a323463c81f5096a10d464082d310b1046e42b87b50906111427a84f9105a12d459987ce819321d4028804309ba032c42b8099002e002c3db88410fe6126c32087430eee1dfc39287390e9205f42848b2501921284417818d109a13dc27c808d102e03fc08d87d2831b3a145b6417d893613745b28e7b0fa6141428184f9102e20bc4268409006a0e9c262411b835203a429b8b31000d0146154880f18ae21d4154864f00ca010c0658857090203944358c110f4a1ddc3928747105e10d421c8050821b17542dc404380862f12028c051070902a607d84570c6210f2021c0430196013c1c484a103ee0b4c42b80ab014e013c29581f28087032c05380990086070c06580a9096a032c054810d0086013400b800b01fe0ffa082c0a70f1e2a6416e40a98086005c00580a901fe0a1c064c051009a2b7a054c043002e002c11f80cb014e010c05482c90192041400b80430016032c07f8099014e070c566864b0f6d041628480a70086032c42b8099009e070c3e988750f6e06a4413840e819302a405380990cf6177c2f2827103860b7a021c7b7105e032c43a80c90086041208cc4d50ffd041642b84e7093606943f981050a6a147c0728064820b0144027804d0a12041415286510da20b340d7410580a2013425a884105523192021c0cb10ae139c43a849b019206943208e2314c21ddc3be87750efe1c9437286f70e9214dc3fb82750586046408181050085040e081818d0521046642b84e700a212d4420838506022f0a082c0510d2600d2021c4450f320f3c2848051009a010c426851308321cfc23980950c9a0154060817d10d503265e280cb0a82032425a844508ea215c1ad8051009e01343db8105158e21d43f9882f1c46190427387770efa1dd43bf87250eba1bdc3a483e9067e17cc649884510d6078408c8589084e316467a8537160a) (ReplayFast.packedGroup 6 0x34b206cc03f01b107be140803f03de0cd2417c351105e394a36bcb3f1b1e0dcc6d040b7816e1b5a432c025002603fa42cc6c30669215e5cc8dfd06e6385a426c09d015a070a425c59905ee392c57d436593ee2e944fd416782ce0d92422c03f051111ae235837306fe2fa2235cbeb06f22f9a1f2c46b05b50f8e35d836907c60f9200ac2a9002921061b98a9e86ab0aa43468aab06aa278c3298c3280132c5c0048ac0905f0f8c35d480f905e203c1bf837116b5203e5b383731b8d121e21b8317101d11fe243849908fe2342243c8dd090e297241fc2a9002a0a921b6cc1915310d9e1b68b671bba0d9c6e842ff8c5e0bfa2b0c62f0ac2158c142c1c5050920f654181a9129120de0588e9686430c845b5483599122bb2417cddd16c20de46e1424f85c2093c16e46638d0e0abc51e86628ea31d4440544e594c6122447144e389ca13c427188f289cb23b42728968905b20b427884e3122120b64e084e512191ba6374890309c62412415c9a709de242a413c247174d049e3928126823319ac08c481f8e9e1c942b6862108551ea62468c30827b1ea401a80e50279207661a8b0f065a0a9240bca6909ca24f2409c4d103363a3a407c10b05092036441849710f91d661a686ad897611a2349c62b0976037a0e4c1c908ce0c6c3aa45ab8292270a2abc31b055514ae3ac82e30dbd064631580de822b32bc08a8c890322311c5cc81231a390c9e35683270a562582085c6310215130e27986928803155c26140a58caa02920bec48d02f90eb61d685aa87d318fc50842478c2e0fa200fc01f048d0f0e240840085230f0c148427f84fe2c422cfc5d30b3d0bc61788bbe84a713dc12943c38ab60f0a097c061025d201e27b89e6884f106421343e98cda232a123c01107d1000e123800286c713dc1b1480190020afc4a94801921e0af447747ff991230f408947f7857e23aa13fc46704fd1fce5ee8e3e8fa718c414087d28fe307546f0433781060102179c2f3007e0cda3b0c64d069210442508468843b08743b047ef88ce1f9e588879708ad1f8652584e714f91f7e46c84df09ca25023ecc4df09d624d23e9c92302151f3e48384e51359042e13c81c502160aaa3e5c809174e18fc32089a90936226a10ec323062a0714107821c827b0c0409e47c38f86244c16089568f870af415f88f68f831f0448b82bd11f51f0615f82c112b51eee4668a588e17140c38547b7944a13c44a147af894a1eba3dac32116211b8625585448da31b8427886d08f5f106428a886682ff06a429b411f823e05fc5238cb487cf21941f3470b81f61c2a3d6ca4b092a238a3d5ca51092a23923d2c7a511f20afc4ac47a585820af448a47a3936212344d2465f959e197a3ccc2c112bd07be012801303dd1e5e191831505551e2651284ed14951d9e3c382dd034211ca06fc63101bd1d6e4d9848d134d1d56141828901ee0aaa0cec1a1033a11c23a3c747125e13b4494474789de13c4509469383721a4a390c2c1057a246a1a3c593068e0712254c27909510c26195830882bf14540af471395660d44388c0b103cd1c0e196831b00511bd637a892709c624da37ac4f109ca286a378c6f513a5059e0b38789162a2dca1b6cb5d16c20db46e546e989e213944cf46e1926a138c49246d189ca285a367cb030b250ad627784e71281051620f814505691b0e17683688bf717ec1a78596801710fc005857589f612e21e1c3190ae9036606c80fe810302041e146b98e4228fc24d88c48d5f17bc11d452b8ab614aa349c5190a911a3e4a284e509e228622aec32101a514ae2ae81c4872b0e5429544c38ab6130a344c885116601cc448465f91ae1234460465193160af44e8464f8b6a193a1f0c3d307c2192a327c5a91511050620c8140875b16d42df83ac8c97104c27a84d9952e035c26c45af928626240398a248b3b177c2fb860c8b130c745874525882618ca1f3cbdb1475071607e852482631a2409885e90d720f9c0e2447b917e11ec24488c88b07160c52f849b11a5160e2408bd488ef11dc059454781ae05322a0c5b5099d045e33581168a6314c452d848911b514c624d8481119d08ae2ee822a8a4b03d401444e9880e1e82267c5bb1519036e06d8a368837106c1e644bf97321afc5658eab1b7112460528a0e88d7064c3b381c282bf13ec0af43db893e2d520afc49f0a8503e62798340814b267432080a501f22a844df8a03123e057c235849113f613ac1ed868b0bb2293c4f0449189f62bba235c91f14061904345863513da13bc235848b1ce621743bb85d10bb21c944f08e7113ee049e204812688d727b45018491123e27b432084bf09de1c9445680e9085a0c2c23544bf8eee16d432b446b87da27821edc5b5174d0e9e2788842838b1a240dbc4fd0a9903e605280f902731a2c281870481f3029407c899d0c822a844df8a0313da122c4fd84e71ce61ddc08b89670d1616d40be886913c1045e15e87a681f30294068c4ff0f99032620c875b183e12ec09c847108d60d3434140a5941e03bc4ce8641019202945508a03141a247c2e98ba709d613c427289fb13c203444fb40c981de267406480fb0a06029407c8475099e12fc35983a707760d0458e40f9941a19045018aa10ba60f6c23380fb022e27ec26f84e913ee278420980f912460a9208bc8ad01f6140c40181bf13e6)) (q (ReplayFast.packedGroup 6 0x12dc07d89731d7205c2025c009003e12dc00a804b0fa6115a025c009003e12dc07d8503002a2074004801f096e03ec25c81bf05461a3415486cd162200f435e8aa907f1007e332800904961414025828901e6007c3808290809700240f8824b002a007c2f68308803f0024054847903e2007c60c804b10f9092e0f880090c8e08be054832e83e3034c0f840b5814a02d20f8c009150e11e409c8c19092104e61bf813906e20dcc5cc413997220de470b40ed9416277c1fa89f88097002434580ed02720abc02585e703921a14333404b80960024076813903e20ce419741f1855e205209cc009027212da092c5030a0a0cba076c00901da02a4201804b0d1634a419740ed80960024281850508060cba025c7cd0012140c27f84b308061994004850309fe14a427c804b024a0d7c72281b080970eb4127400b822207d2004c0090d1621fc00584fb0e0900460f581f6801721fc02582a9001600243458015055e12e400883f101da10f43cd81af838a0bb443a41858fca21340f340ed90fe012c00a800900160abc25c868b055219fc21c83c509220da41768866801700240258015055e0aa443f800b030a11d41e084fb0ede105424883c108ea03b20c2c1850f9a00220c2c87f00960054004800b0d160abc33f84fb09ea12e418b812506be219c0c284150ff20a0414b41858cfe1a2c30641258a4612e41b285211aca07fc5cb4023855e0aa4248400b8046002a008c68b149e004401386bd107e10e43cd41158bee04da011c5e71481002e2f3857b0c5e156c0d7400983e2002c43f804b055200240118113004e0044157883f086e191c0778885014a266c4f8810718da20d408a81fb024a06120f8c00b0012012c154802300220054157840d092105666dc80b195962e62005c87f009600240138011107e002c21b8439086209e415783e306d20f0460782e5016203bc35f40b1801209e4005887f0096009c008883f086e0da4607843105ca0d4404f80b10e0e09c40fb400b8012009c011801100960054157887f081a03bc0058857078213ec076c68d105e0da2005c04b055e12e41aa804b0012004443f8027107e10bc13c80ed10fe002413c804b0022158c013883f050a075c0fb822f049609c404f835102cd0026005800902b1061663182d31905056643f804b002a0abc15486250e061242004c00b00121b3c43f804b0552056400980fd050e18ac31787130b250566004887f00960054312800b0d8600a2004c87f00960aa400582af063603bc00a8475097210dc21983410d1a0a1c3e98159002600f40c281eb03ee097c169800900b2043408f813f098603820c2c62f0c56164c55987110309056600a82870fa60aa431283f1055e0b8c58184d30b2607ac0fb825f05a62aa40048059021a047e0ac81f1023d0c6e43f804b0016005418d434180960abc43f84b908660d0218dc32d0636071441f400b8096005415782a910fe18941f5849100960abc43f80150c4a0fac00583f106ae12e41aac04b10fe13ec5878281055e0d540b343eb946603f420640ed85ca059a005c87f0096005415482af16d6124400583f10df61fac25c400b80960abc5b5887f002a0fc4154862502260d5c23a84b9001613ec75582cb159a2c3c07e828106c22aa4425863b0bca03b2183c8411632354a076cb6b01de097c07689bd08fe0fac146422b83b608aa076c6570eee0fcc183847f051a11ac02c80ed0aeb32ac1b98c96860f1d3c4a88307134511fe6a68d8903e22dc21f9c47f07e60a3423580590d110a36576828d16850fce4d089b5129a0fcc36c447f8b5e2f8a1abc87f087e10ec33f83568017012c43f801507e2002a1fcc7e503ed0fc63188415035f0714143400b80960abc43f800b01fa06bc587400b80960abc43f801500160a040b382e503ed0d5e02582af10fe0a143b783c108fd0a1602582af10fe12e421a834081db03b4086424f90ae1482005c20f001506be2ba843e809f0fc446d83f31161012e43f8c1905060a24318862b0c5e012c2ef868b0e0a1dec44a84350872034c18b85df0bee06ba025c87f051203f414182790c5e18ac3188c190c4a191c12782e30096095c33d88aa80970a2421b843901fa0a0c13c85e50ee6013c142804a849f30643318647092203bc141863110fe093c3b78886849f30641fc80010cc6191c248828304f218bc315863109721a3444a81671c8a093c5c583571626173a127c68d0b2a093c0dc81c105610fe660c86630c8e1244077887f0bca1dcc1fc888691671a34455c8951065226e3cd880e912b1a8436d82da905f20bc2a643e587ca0b8223fc0ef10ad0f0623f8b1c809f30641e08665009e0c5c24886cf981e0da2025c631183210ec02586ce8783198c25c43178cca0eb41e042858a020c5c66f828487830f044438521963a0d942918e1a87f312e435587830c561482142c2ab05090fc61f883f9116d203e4078490910f215c23fcaf108fd221605288aa9107220c59e83771b19220e1be836f166d21fe43f866308f212dc254864718321a2c2ce83ad097d21fe60c84a90cc612dc23c864710fb03bc25f410d910e222443f83f3021921d61b4849090df17242e5806d014d21ae0b384908d0f0abc34382e090cf2ab4306437f9bfa37dc1bf8b788fcb3aac55782de83eb219c3f28b2903ea3502433cd7711fa) (q (ReplayFast.packedGroup 6 0x1a042f282a9055e048c001832f086e1244008801f093e0b5416986bd0fca11d4165825f0446065c0118461007203bc003802a8073004416a812300060cbc21987048047048c001832f086e1af4008819704460aa41578491050e18bc315801f093e10cc16a82d30fca06cc23a82cb04be164c1d68023157600ac0038221021e1f1c05681550b9d00ae086804f17d6346c0ad8c44804710cc16a8704800f001c08e8b2d00ea087c5a74003803e0044165812308ea0b4c12f82af05521114011826d04ce09ac29d849102ce117c22a846108b2184c0e080030d0600ac4618ab100260a1c0c683530fea043405783c903f211fc09f824900ee054c02b837303063392015c2a9055e004416982cb004609b429d849102ce000c3418123003e11840e0826708aa117c309821908ea097c00a802b050e01040c680750c5e09ec155810d0696047c71e84d30cfe171a015c1670d06118402481c108be086414082f70fea11fc0fc818904920c1c5968b17172a2b045be8b8d007202fc5a64003855200440118267003e048c15782d3059609b4135849102ce115422f861308b2118400a834f067e068c00188c304622604558800f159a0a1c0a68987099a3b7a001c01f02ce118422c82cb05a600541a7833f034605e41a682af0a760aa4133845508be184c02481c104320b5412d84bb0a5e130c293847f049a15fc0b384450502035c14b83cd005607e412483d7000611ac02c805700be1a8c05b817480072d0c58b8b95017e000a011c01f00220b5409182d304be0abc154802301c2059c22c817b0d06038c25d85490cfe2aec1a982f91151038e15482af0022097c00f8123004603840b3817b0d06112422f8455045603bc23081c108b211d41698625058e0a140c680e3026a0432142c015050203f40538ac482f7004422482a9055e097c00f80e102ce00541a6817b049b0a1c02082aa82f70aa4157801104be007c09180e102ce117c22a822b050205ea115c24d0c25038655080a5140224744ef89650c6e08aa011c01f00220b5409182d3055209a413780910046059c22f845508c2116430980e10d060a1424f854909520e4c3fa85650f610a160118167024600441378091003e117c22a846108b20aa4134861301c21a0c15784bb050a0a1c3178279032e2d4a142c2d5086a1c12070c01105960b541698015055e007c2fd823f0346096c25d84c30a8e0384143425b8c4a0a1407e80408247191c09141858aee2d1c0c241af8af22dac0c2412380220b541698015055e0aa400f81af050e18c4315862f04f2037c24887e504860cbc58183830d661bb401e867f01c2149c091887d04b309b412b4123826a048a0d7c015055e0aa4127832f0d7a06ba127c2af04970aa4121c1d1092107c628e851b047d04d608f8804824704d424c849d127d047608e8b4080eb2dc45768ad515822c5c1468074823b048c08e8bfe80ef2e6c56a8077162d079e1b48d3f03a307c409c838106ea0dec5bb41c18aea2bb2003c00718a62ed2084c55f021106360e8824b18a60dcc56a417b8c9a157c5628598826b203444440b5865e02d2084c41d083600a2076c6830fea163a05dc3ad02ce02944cd80ed177a281a03bcb01171a090c57640118c8e01dc3f58010808f0b8c2a44011855e063407780770d1a14bc154801f088a05ec24f84a9065e004414386310c5609ec24883f9059a14f43a0853f031e2b64084845d0a4e07dc3098135047a07b41b98b5716022e345768b9b0182011c1ea4011803e01dc0bd849f065e12a4157868d002a0aa41fc81c10372124405d81670d6e149c0f3801082f70abc0c680ef00ee0aa400f817b0706093a0bdc2af031a03bc154817b049f0cbc24881f1827207c41bb836f172907c65be837d1bf5079e2af82b10926173a0bdc28100ee0054154801f0c4a0a741ed817b03e1063603b868d0bbe185209acb7d1aa607ec6d94077802a0abc00f8077026a0c9c25d84a90bda074c18c832b055600a414380d5080215da0c2c62d0c5e189c2ad8401050e12b4237413580ee005415782a9030a0a1c13c87d30976122c09a868b10f904d61548185050e0abc03b80150fa612ec24582790269061615782a9030a1a2c077818d0976122c25484be831b007c0c2862501fa0a0400a817b0cf60aa40fb8111190e21ba0c2c2af0552093c25d818c80ef0aa403b828704f218bc0c2867b03ee04440f3825b0b9107b65ca8d6303f636da0c2c077050e0aa413c818503ed07465ca88471a3501de00a82af0552007c14081d100ee213412c84bb01fa18940f642e388b2059a142c64d0ffa0d841c4425983a20aa4157818d03a2093e03b884d01fa189400f8281002a0aa40f6c17b03da07da0e8c281002a0abc154801f0cf619f4345824f09763b04208862501fa0f3420681f703d60744562886a849f093c2458c410afa02d609c80b4849f104431280fd08760f340f883590aed07c635e801080ef0abc0f880770975092e6838b7d023a325a0f8c2af055201dc0c6c48b095204d60c281f480ef03f4312801f08220b7c1408015079a07dc12c8076809716445c982de803f00240258135003d02a60d0818c803f012c15782891832002407b804b003e0abc2c58043037e1a145548eb91921007e004804b055e007c40a84b28097007c004804b097206fc27f80430b16) (ReplayFast.packedGroup 6 0x8d203bc5a114a501d626e879310b5017e5428c390449016e2ea85d314450166107821c80930aac552804880af18dc427404f8bbe1ec42e3404d8742192a024c62f00820aaa023ceb114dd01165338a5700b62522021c2bd0a9501061cd86a680732e844744031873e0912011c67d05b205ca010c66b139d007e00f85d70baa174c4b5401f803e26142ee8a20803f17642ed896c80331df43b88bf90055005e003889280232a0c53a850b14cd003647f898d1312052c4af40078bae176c47040039832001c00680030b161a34054804306da162a006c0070006007c00b800d03921c3c2f7881115b638ec14482830eaa0bb431586ad0f0605b4011400d803e00c4003801f00320034010846709220cd400840198922001c001801f00221d541768366802f00e420180190002001c00180390eaa009471d82910026001c00181c9003e122c25d804103ce005a020c0250c9a1d6201cc003000e0a0c315828901e6000440a801f0d5600e2011cb090f2a11cc0d08022807318ac3188491091612ec35680390271001e60c8003050618ac31888b3000d008e0118686800f0064003403d835224ea003cc19000d00ce1058108805716dc4ae8918800f001c019803d00560034033806d00020efc56d81c6805700f4019800700060a0c01c81d3005500f60018033003e1a4c1414033800e000c00f8501007a00cc02086830a0200cc14180390bc60ef2020c34d008100ce0198000808315840858a90807b001c00f800305060c9c02e84910c56037c2438166806717c466f40079832001a018c0030145008e54c8b08800f001c00cc0030146007a00bc3fb1bc1001e00380030d4220ca003c0030512007c00b80070976122c62081af0169005e00182890006006400b80008033006413c862b01ea001c001801f038a008c0f5803105da0fac407403181ea1044234843707d602ea011c34d0b2500660018282802f01ac04b80a1046a070c5bd400780061e3c0038003003e1924022868b1cfa00641368283000218c413d8023002e004c3f14023906e394c584401784d209b4345823f06a6005a00cc0070d0e2134001868b05b6064c16440079832008c137868b0006001c05784a70046001c05782691489001e011800304da09a4137800101661e1c003868b003e00c416e84bb018e0062018c03d004609a4137826d000202cc003868b003e06840cc803109b6141c3cd8491065e00ca018c2fb05ea00c472781cc807b008c1368001000e000c00f803d04da09a413780b30f0e1a2c16e84bb018e11c201ec01f04da09a4000826f016612ec0ce4007804609a43458003000e02bc7298a4505b9001e0018007051100e64228b02806307a434140178f0e1d9c0638472800f008c001826d04d209bc00080b30f0e007c345801705ba031c0038019911e0a0a00bc0f501fa008c001826d04d209bc00080b30f0e1a8400f841108921a2c16881a1007200f400b8007800e10d444d4017911e033423683cd115a393c17680310fb6010400c8016808322640f088b4807b0b44001826d003e10443458a3d0ecd00e60cc81a107a6149c3828435033900c644186d680473064345800307c900661bb837d1b85000e00182af0552007c0118031037e200c3c2804d092200e4499845908b6059c1dd801905022bca01cc68d037e14142a640318046005401881d306320cac1558287002a00c4011800301e60a42018c0230006141415782a9003e00c41698acd092200441dd801901f603dc760885880230044019c4bb03a100c60118015055e00c402382af0046000c28282e901de007c73b848b02b100c615780230006141417480ef003e004425d848b1b7203bc05840238c8e00c41698003004604941978acd01f60eaa011c2af003e000c018803305a60b5427f854d0552008a019c01f0006004415784bb049500c60018031006617843664033803e0abc001803104fe12ec15480150066122c01c82870c56037c581803d0d5e18c431782ed0bc203b412b834f074613e406484d1169500e613f83311cae03dc140835901b607ac0fa4033806228cc0018031002a03cc07b840c80630aa40018039024a0cbc0d980fb002a00c42f286b105ae05dc04183b9014e046c2e6403185520abc248804101de000c01c8125065e06cc00f822f093e03ec0a8801516960a1c018817700a206ec0fb8427022208f40f6804f00b22d5c5968b4f1582030401940318c560cbc20881b3089600f404e809b013e2c0c1998031029e164c3008ba28083000c01c81250f9900e600182af0552007c1278011097606fc27f868d030e1524229845b0db607da011c68d037e13fc2a4845910d5004620888488007004415782a9003e000c0118041007239842f6804d0976061201cc0390006008c00a82af0fd6011e76084bb0fa60a1a01cc01105a60b540018023036e00e40118287003e0aa4318862b055e09e43178003088e0044020848b097e03bc2f4825880830edc1da403983de178c36540238006074c001801105aa0abc15480231c5217c4365802b8976090a011c24f0006004416a82d3055e0aa400f80230a72124427e80468047007c00882d5049e000c1698015055e0aa4140808b10d60efc22f845508c211643418ac50456096c58f87f28007191c0014007886e3102001c0110246000c197843305aa)))) (q (q (ReplayFast.packedGroup 6 0xaf415f88fe801b2e9c11285a90f5500260068bb90056002413d827313aa2524516898f027e01cc00d801f022602b4354809b04461b740d9401b801a2524516898f00e604fc4ea8bb900560024139801b003f299c52b84070c7226f43228873129223a405a804501d21fec23e87230e5a1bdc39786950d921b541618293089e0bac094816303960f640298055025d006e05480088033177c2fb801a801b0024323800d00322a1400f866b08f6273c4e381f31385007e00f847b0e8e2a1401f80ae803f007c01fc68b0299006613c81eb04f6044c01f80e50502037c00c866b0cde03aa00cc6a900322a242d78167136d00fe542805f0cd6193c23d803f0b56271a02fc0df007e00663a38a850c6a193c23d8ba7003220043d28753029201663308970807f292c54488e314c6250c0aa89b6801b00340048647000601643188279043a1e5c13d81130c560d1c5428b0f087e1b7433f84dd08ea037c01f81790f86017c069811480bf39cc3ba872f0eee04940a3403f89ba00fa006c0090c8e000c02c863104f208743cb827b022609cc0f5800d0502037c02f81790f861e9449081e103b625e4638405f950a24b401f4059817630e201fcba7044a16d43dd400d950a2c3c21f86dd09ba11d406f805f02f21f0c3d28e73124207843ba81db0dee25e41494009801200340078093050e035432380ac801b00fc143864701ca0034345805909ba1c1202cca8501be036423d80b6809f29440d08a4a801b00fc143864701ca003201fc6250013013c1438059007e1aa408980ff015a0c94004403f80b20a1c02786a901ca044c07f803f00060c941c3833b01d905362af81e90bf205da076ca850e8e11ec0a680ed134607cc4db40ed81da16d45708149142903b647180ed14c50536464892f142628d44d38a4b12ee01cc08385b5176903b6083858081d7273c4e3899115c2272205bce73044a1ddc39280b681b320040bc87c315c216ca006c01f150a1d1c23d86351ce61ddc392800d0e3602de335861f0852271a057c0ed02d5016614386a90226191c02c80ad929228b44c780b501d606da02cc059015e13d43e64059809e0a1c05780d90c8e18ec0898003022a19ac05b800309ea104c3468059031e02b461f40b7803e24b42c180b701db068c739405987c20f4c00184f501fa1a3402c84ab0a3203b40f28476822b228c4e989c312be12140d740af8226053408a80af036506de0398bac836727544a48a75016a03ac0998c4a815f013c1438113029a045407e8361033a02ba0d7c9cf114626444e4895f139a041c24481db095631aa0cec5f703d206c408885270b2d02be5428003033a06bc00f8a85032e1ba4368882d0dea09d42d686590eee1dd437f86f7056e0a3c10481dd03ae02bc496419d950a06740d7c7c11642068e3bb800d8cee1c84006419d803e2a140cb86e909c61b4441686f50b5a19643bb877d0de61b940ed8263044e080c1598c72832f2a1461c816b974e08942da84e4822b013c190800281d72a3c0ed898e81a7045429381b0809f0a1c329804f01b2034c1798865095207ac00180eb0bbe2edc25a81d503ea065c0b5838481d712a40f580eb0005034e329804f050e034c06cc0fd014e1492027c287009e03642838003095203fc0f5803f0f9a03aa06cc003050e03f432980a7015630cc178838a809f0a1c00180d9095203fc43281eb007e03ac00184a90d1a194c2ef804f033a05ac1c341a18cc225da0cec5df0b86065c30840eb8ca607dc55d8b85070d03661438653000612ac07e838b086202aa027c633084603ac17e804e803b18fc00e40338bca00ca069c55901b2034a0ccc5e5014e01ac045409b81260244007809a82d70f7c0b5415b8bae056a0b5c16b0b95002e0058234812f0d2413c827b0502025c19b802883271f24287888c831b126c44f41898dc2000a07ac66b057a03d20c2c5a30ddd03d607a88088307190c0f085a30e9a198207ac0f5174d05fe24a88a082f70fd424d817e82f3240415e87f682ef12a410b417583b6015a092c64110ba045c43d812511e5051e08b814682e718140f5416d90aa292205dc27909ea013405d40a9969202a4069416783c22f5a092cb7f11e103b631280fd01da208402680a70249056e1318b3482b313dc174415583c2041c56141538fb2205a0a3c95510ba23d2077c6250ec102c605880ee80930a1c2f185050c6218ac317827b0092095c042839d00a104fe51684f1129104e631b8790826b084c04541238226075409141258b82075a04dc09b028d048e25a8ad0823f0e6c1898344823b12d43f840df95ae037a020c0a7008200a2026c04d0389046e30c8056821b0ad45a2410b898a29ac2048a30821304cc26440f58c7a19043d140ef94f2175c4be40ed882613d407d84d8802f19040a44007800e005a05bc0b70449038e31a849508121f72070c5f70abe214a03fc505073a01fc21340df944a17744c440db863a318206bc30b10720ca2064c8bb119205f446f40c78cb21ddc5d387a70ba62632060c797087d02fe315834901bd02ee3cb8b0e816f14c43dd85ad0f9502d653388e9020e26f2059c5050f2502c62ed85d312fd02be07e8058815b0a842694007800e174c44840a9865a155a051ca651501025e31882fe80b7016c04b8a8a80832a9402040978ba61764514408b8472) (ReplayFast.packedGroup 6 0x1f41ce805f13a6173413a820904260aec20f812d191d003632c8087001600243458159067a005403a85f3187200343be875d0eee006c04580830eb6012c3d5408b934e012c52840838efa1d743bb87250c6e020c2b5808b0122161c4e8812714e1024644e8991104a26ba045c9b30b0e29fa041c42d006a03a446a401b90a2020a005c0870016186430b864112a226cc48581790bb613ac0ba400b810e000c004808b012e006c03080910cb21ddc3ef800b015d025e0458009012b1a2c527408b8036021c00486590eee1d3c04580910126187433782470ada0c0472f81db015d024e5d382b5125e135452140918cda19cc063408b810e00240ac892b0cb21ddc32a863718722e9c3d38977111a25444af812712f5021e3f58008810718dc48d892f1216049c49d407d810e0c7c34d4061873a178c2098ec5063a0b1c647819b0729017e1ce862d0c5e0d8c143405981220a1a02ac30b085501362af827c8097168c595404584ee0642018c00f006100fe0308104807b11f427440318142051200fc4a50d75002e0ed801e80130024323800b0c9e150400ac5f70679002e02c80031832002400a87ef114a026c01e80c9008a268c40d8a130c82002c0728ae10cb628540188a1c8017195400a8c19050e18bc004828900061fbc02c803d0192191c452809b008a268c50f87430eee1ce45158511142600fc10283010c82206c2f2800b04be2b3416582d305aa2cd427c85f3143a17242e3883b00f9002e2f28289050e1fbc04982350b8a017c0058097096901163f785d9019e290c52a89a70e86126c1fa877d0b721a5c12f880b0be6024a01ec0590caa026c00180150fde229460c80090c8e26dc4318a2510be21845468a7d1496238c32f89cf0c82144414c83f504ea1ddc3be877f0b722d9438a86970e92097c13082650206202c0d683dd034a025439f803d01ca2c2c32d8512807b000c3f78c19050e18bc13d804b00de020c1d983b102460ffc1808bb0802b01640018c190c8e18d4496809b00aa02ec32c8777002a28ac49489c30a22210a00ac64700b2026c02a8c19000602ec32c877f0e9202f43be86970eee189449680090c6a1764060801501fa1c542f28199011601ac109804d014a202c5ba85f304be171c022835c802b18d460c8003017619643bb80c1016e1dfc3a48739050e0a243188015015a1e5c23a84a10dba028c0cb85b307ea06b41e1803c8183250442189cc817b24b45128943151a29f40bd88e280ab026c60c864700aa016460c8647136e28944a18a8d14fa292c1fa82990efe1d243d481a911c5026e571800880b300243238059114e026a02cc0590a81026e00487ed013502ee4dc80ef150902de44583a71145029653989471296274a04dc009016e016460c864700ab01540528641134d01563a38055134628ac45d892913861904288849510b901563a385d900aa0c2c1028641013502de60c86470c6a26dc4a187b70c8202dc546851116421ddc42189ce816f016400440ad81820a1a049cba90bca0d7411980830126029c01485c705de0bd41c34093804a03cc1ff40918c5e171a02fcbf703ed016613685ea808b01bc1c684c080631794018401f848e046c5d340099832002200bc22301861aa404886dd0159002600485b5003e002432384cf0d161672004c6550012005a00ec68b0bbe20840ce4017802e191c06f88a5008a007406481db048e0164521849b0126202202cc247092a016440482bd138501660be81490c8226ca022c8a50c8e037c31a89890cbe19743bc89cf0cd6032a01fc655092a048200ec98312e205f44bb40178caa011432380df007e000c00e801703b6034402c87770efa1dd43a786e50e5e1a942b786190c42154c2aa80b71192284c4d3883114aa0c34131815b02ba080c1e883f703be017c499810108f62ecc51a40b783b60c2c18788bb13462064515849504c6056c2dc8203040e0f440ef80bd00be24cc0808bb31429016602c865d092a269c14c8a5480b3227414c88e6803b26dc52588e30f5a007201fc655007d005e44b895112e225dc24a8016803f007c32a8009800600043f38008808b062401fc0010011007e323864f0c8e037c01f8655003e064c32f401f807e229432380df1372007c4c480f5139d00fe02c84750a8a016400184a903d61eac32387ad08ea011424a892f142600fc4d340458c8e227402288ba80b3191c00080031372195c3bb874f009e02dc00f89b711c6007602f893314c6142408384070039007e32b87770e9e007c02c8a26816f195400440af8c6a1c6c334897a81471bc405140ad8d1a13ec2a4854d093e14b203ec16f045a0b7a018c14100fa13e40188427067e084411a40a9891a2f4a04dc747014a125445d888b1146026c47340a58e8e271c509892f14aa026e33582bf1179024e15e89c680bf12942a240559216269c44e821b092a18640a440458c8207ac00f87ab007e24bc24a888a807f154401f8897043625da01fc1e10aa2076c0398183179e0cec1118384803f052432b8e2d009d00260048647003e006c06f803f00aa011200dc01b0f32246a02ac00309ba1d1c49681b50d1a0c04077815f02761a3a022c0450cd62e9c30c864100ae076c4a840459322257c32081db104d00fe06f87c30f6e273c08c89b6803f193c2df85b50b7602940708a8c8037)) (q (ReplayFast.packedGroup 6 0x31544a1409390da024a04dc647010a000c0048ebb10da011c049c0930015020e4c480831519014e471848d0cba1dfc3a486c70eee1c942758085081e06a41cc80e9190a1fec045812b118e10a41e780530316102c18885130e7a1c3204ac5090b0a02e2048c7af017101de26f848d01410146001800500110136018822500ee2e9a01dc4b10cc900ae1458090802303a43fd847d10f100360ac80b8800f024c05c4005819600ec3f58011000a014400680b9063a14047628a85012a0c9c3dd8153019a39cc3bb8739000e17c41de838d14d6298a003ca850f7639cc3ba872f0ef21ddc54681530c6a02e433487c301761c6c531800716fe02c2008c7eb00a2003405c803b063a1404762893911d215740088a8314ce120c533809b0ba217c4015804d0c6e2a3a04dcb8f013622bc0d4890880a31b843da8501063a03ec2208417080a110c23a803b1d8a003405c80cd005a014404480cf1506137c05f8a67152a2a3c05a898f13aa113431b87350145033e00289750eee1dfc39c874914fa137c3af873b0a6903360088005008d0136334871b0e8a2a0c73d8948807701942f180db00760c7428083bd07360dac762838707be0e2c217804c81970c74257838a815b1a3405640c987ce05b2036c0df0e3501ae035806d0d4d01de32a8a7700ee16942468a78815b065405640bb920e02ec3e78b26818f021432f40c3810a29f203cc0790d6903060ed8a8e8173030453a82ad017226ba060c647010a29ba05cc28b018202e453a40c1851600143238a6e81730abc526809080cf0af4033401b8582006a03ccc1900f200143238860814b029433240798cc621da019c0b9075200cc03c405d81860c8c18a80c100ba0a94060805d0e16030c19183151d8a07142f28134818712841c540c180ca10445c185650ace179457a81c4803715442d1801a817f0fa453340bd861615cc02a407780ee1c6438e40a3857a19ac05140bb929a00144a740b78956109202ac4ed00a902be2fe8396815b1a3423b40a98b4e1d42053c4ed01ad0296258800281431c9439c80a08147175c3c6409b8e662dfa042cc190009013e1c681088083026c1ce85e302d21b7c0278085014e010410a87bc8143102409e409182e620ca037c1f7039e01bc0488b9d03f635aa048c20103fa2cba037cdbb16b207fc6a2404b8c7a0242019c69f072100c64528c19009600140188bc10fc100c6050806f009619540788a39006219cc3f0803303b600142cd82a904ee153c3cf811c814300b4086406f89ba30a45868a3900de012c01885bb01061d943bc865d16be1f22025c6630095025e13181db0a3d00c604b80308137050c2108c8e812f28e408688a501270e7436f40918c8626f2045c1a909d614da041c5d70c1100e60198038808f011c531408186921934237407f8b260a1a03ec19f0a8501d61048e2a80df17cc2ac8aa680cf175c611860880c30c0409c405f8b462a4a027c5e300fd012e54184e714ad0126516830b14ad00c64c184e712ed00a60358067046d00162da8029000a0024016c50505d100a60048003000a195428280290112012475d8793009600c40ea802c809701a40118232805b3aec0018049005900c6001804f0a0a1e4c02580310ea9013e1cd83130aca0d12025c00301e603dc02580a7023e1d52024c50501f61622019c0a9164500b62f8850500060d6c25a8681005a31a416b84d702222c6a016c0890432054454d804b19122d8c5f080cd005900c616b8a9a80531fac00280030fde1954024888d009e19540ea847500521ddc001855f017e19343198419006600c2027c655111a00a43bb874f0cc21f22024c04900521ddc0278a551502017c4e9404f80521ddc027855f0bb6178c3be86970de61d3c002850504c61a940ed882306020f1c2f9806f04521722027c5db0e9e15a44dc804f0cc2076c328834314fd01260008005131a225c4c1895112ee174c2738205060219044af80610c421a64072804880c309d4335864101c6397c4bd405f89ce045a014c65d0cb21904014404b8be214145668532807f19ec16f40339472045a018c18d02fe2712014c9b30eb6125c240899d1d8a26aa00dc5db02e9003638f84ab00c100162da80048017157c2f184f700fa0e74129858d0f7a084c014803101020ac2002c0090006002c2f880050c361904542890b1d8a20ac4d3800d0eb619743bb8725085203a444e400d8c822a1476289a70d1a03e4314889d132222040d284950f65001632c877f0e921dd43978777010e0014004850100063b142c187390c6e01843e687df1872028c5f785d30b660304006814b02ae272a006c90b11162dfc49d40058012002c043800d0cea19dc32c87770efa1d7400d805f0ce2000c31b80a50c6e19643bb80c1000a210c4e589c70f8a228a002c7750e5e1bdc3be86970eee1ce439280091216246c3eb87d10faa24bc428888b127609d416186eb01c62dfc5b68409061e0c0c2aa85511262039c34889450e2e00cc2f9860707fa0fbc002803f099100ce326834905ce2ea42de82ab0065006e31b8159067a00542f980c10116006c42180910096274200dc90b00962512006c6590eee021c0058009001a006c0498c3900bf000c27b8bbb00fa094c40383fe80371c9437f80030012174c52a86b91376251c00d8a730732239a00dc8710be2) (q (ReplayFast.packedGroup 6 0x1d143b181ad1926182c0d581a7048201e438485f480270044006860300fe01dc01d85a70062304c0038551001600840208049005a00e403d80a90e56015c2f980e5071a179402c4011802218e40104011802201fc01b8015004201ac15f801301021fac0168037002a0afc035802100fe021401c81a9007a0ae404a8034802700dc0088015057e01ac01080a3043201fc75d802d108619e43b586c50e8a1b543938013010a00e40d480e90f423214045812b02ca102c01780328027008401b8825010900462f888690112141401f80110eaa009c01280130a55004603480230051003600680110032075460c80190ffe12d40368c8a80333064001828300a600ac0054011801a011c571801100061294141827b04ee0114032820d111e06e40874011808e0064010400d8042011c0068011005a006600c80850c8e001c03b8551006a017c23e808d07da0102008c6390552000c571807f00d6002c01b802d04ea191c25288b9000e01bc00f80770aa20284204804b0dc500360428047091e00340748011002a000c3458ae30bbe0384059864700ba01dc020800700de0612008c085008e0034074848f09ce0aa40418015001600d401b80110e622dfc0284011880e18e434587250eda1e742a783010fd2001c0598048801b0034042848f09ce2b8c03f80150012014403580370812010a006c003001a021415481a901c2002c0088034801b01dc006808515c6005400480510ed21ca43a9866100c1014605e87cc801b2b8c03b8085091e139c02881a9001200dc412800d008201cc0b286d30e961c9c330842d000e0c045b4403f859e0b5c16a803e810304cc043407f80fe2b8c32380070bb6002203fc0470ba60186323800680bb02f43404057875e167a01fc03f0475014e1a485928037006c0034001800615740008081000230641a4807e8003023c02e8007094201dc73b80010ce2006a000c08f00ba01bc04780010136128473b80a3000e01dc2a8800500ba014c030805681371a2c33480bb0e09015e04784a11cee028c00380770aa2001402e8053082210ec05d86690b46015a040c4a11832104404040018002128460c841101020004047805d000a128403b855d000e03c473b86a90136006e05180090036005204dc0c71539000625086c100ba3064191831500020a92047c4a30cc9021e270882880f7011c1fa802c8077191c3f5803a80df021c004403b808200ec3f6800701e200ec346806f016a1efa037c0770aa2003c0108409014d00ee003803b00ee03c4003805b0f161d5c37380470012098c10181e11832002a032c00103e2000c1a4846308ca183c2f9806e803f02d400f403b83b6002200fc0bf003d003e05b800300760084001803b001e02140748014801f1a3427f81bf0a921a3407282a3001e031455b809d03c603940df84ff02e21a34151800f018a2adc170854500f6027c0cd82c505360a5426580ab01361a742528002801f03942a281bf09fe05c4453800f014a021406e830500ca132c12a829b0399019607281bf09fe05c42a2800f0006129440982c504ba0192007c00f114e06fc34682df04e2039427f82510546151400184a501ca05c40cd82df15761a74060898100cb1e042e7400f81ca0a8c064800f030e0b14032807b04ba183a032c0e50192003c0c382a3114e0fb404780651d01003e0df84ff02e2066c162823f017209bc45382a307da023c00780c2819306fc27f87b8816f039405b8002818f010400a80730011030e25e814e8173145c05c40c189a202e205fc515017102f627c80b8817713d405c40b589e602e2058c5d9017900ce1e58032812f169c04b40af8fde000a056c0f90171028e05680a3000a000a056c01509e20102051c01509de0082050c5510f1615c4098830107b6012204dc1430171001e0038a8e8127001c41e4087800e0302042c00711d1020e00380be80ef001c549405f800e017a024c0070091016e003805a80db001c05a406b800e2ee2029c00712dd0146003895c809b001c4394047800e2a52020c007145900de00389d4806b001c533402d800e2a0a010c00714ad005600389488017001c4de4009931e001e323802d002a0084005808515122d7c3bb80511496002403b8006805b021400a8021114e29f2010c041006e02143238021002a002c5448a8d139e177c15e8b5f0d1600b43bb86b10069010601b80850c8e008460c8003001626e400a860316421ddc2eb87ef139e0af402687eb006900de3238085131100d604286350f1201b200ac6470006002400283a5010a021c1ad800b0186250c32780531495002e004800b0c8e021460c80030caa001401a87eb019225d43bb877d0e721a5c01b858d0be606c400a403780620e341ce80b9008e042a01ac003015e178c2af806b001619341a481370bfe00d427e84a5015900d63238003000a031c2f1800b0c9a191c0428c1900060d2409b85f301c225d43be8697002b1504041400b8c8e021460c800306b600240028ebb012600544e789b714fa292c14c87770e7200d400580b900ee2d440998942801721b4020800a806b1ce4392848d074a021428485850172143403b803516da250c01b8133053d00563238085002a2a32049c647010a30640018009000a3aec32a80c912ea026c0188a7d0eee1ce404980b902160e3436f89cf14c6) (ReplayFast.packedGroup 4 0x6631832000c002800700122b8c01d80008013002c001855d000a001c035801b00ed001e3f7800a800b003c005800d0012000c000c085001600142ae80070c6e016c0358000801f02bc005400d8006001400e40018146002c000803500820054049802d006e01ec24182a68013002c000868d000612ac27d807d00da1fb40058189002a000c00280410aba005c004806f036d002e006800b0b620182005c00b004218e400780090022004c006400b8c8e3064005800f001200340038019012e01da00cc00f00de008431c800d0012098c008807f00d600dc15e855f00ea003c03780070be6004403f8afd00923922009c06b00ce00da008c0310fd600842768040801f3064005800d0026114400385b1002200840208019001e00b440580390131003e010804109da11440038049009a00342d88003043201fc00788a7103e007c00a86f9004a02c402a80a703b21c8c39686230e6e1bf436a85e5006e02b415f82c302c204cc0de84c702c60aec1c7818100e2018a00cc02108a2001c00880030be6006401180258812101c04880348047229c00a800f008213b402a80a70e46153c39b85e50b8e00dc02780ac803f186430d80a6803300440208451000e15fc006860300f600b401084ed009a01fc042803913de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20319 : (runProg 6 (evenMask 217) (s20319,get4 s20319 0) p20319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h96 h104 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20319 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4486,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z989 20),Z5696,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2054,(R Z7054 u82 82),Z2054,Z2054⟩,⟨(R Z2876 u127 127),Z7819,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z289,(R Z4742 u76 76),Z289,Z289⟩,⟨(R u90 Z1317 90),(R (R Z5851 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2248,Z7245,Z2248,Z2248⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z496,(R Z4952 u93 93),Z496,Z496⟩,⟨Z1712,(R (R Z6777 u68 68) u116 116),Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z7455,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),Z5296,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,(R (R Z6864 u68 68) u104 104),Z1838,Z1838⟩,⟨Z2623,(R Z7593 u28 28),Z2623,Z2623⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,Z5740,Z1084,Z1084⟩,⟨(R u121 Z2128 121),Z7100,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4819 u76 76) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,Z6107,Z1379,Z1379⟩,⟨Z2270,(R Z7276 u116 116),Z2270,Z2270⟩,Z3373⟩,⟨⟨Z555,Z5002,Z555,Z555⟩,⟨Z1752,(R (R Z6797 u68 68) u82 82),Z1752,Z1752⟩,⟨Z2440,(R Z7490 u82 82),Z2440,Z2440⟩,Z3696⟩,⟨⟨(R u71 Z751 71),Z5458,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1914 117),(R Z6887 u82 82),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,(R Z7623 u104 104),Z2668,Z2668⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4618 u63 63) u127 127),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u7 Z1139 7),Z5772,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),(R Z7163 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),(R Z4862 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1520 62),(R (R Z6729 u68 68) u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2308,(R (R Z7310 u28 28) u82 82),Z2308,Z2308⟩,Z3428⟩,⟨⟨Z629,(R (R Z5041 u63 63) u127 127),Z629,Z629⟩,⟨Z1790,(R Z6815 u68 68),Z1790,Z1790⟩,⟨Z2499,(R Z7518 u82 82),Z2499,Z2499⟩,Z3756⟩,⟨⟨(R u96 Z804 96),(R Z5534 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1973 u104 104),Z6923,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2755 117),(R Z7741 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1189 20),Z5805,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2224,Z7199,Z2224,Z2224⟩,Z3116⟩,⟨⟨(R u65 Z430 65),(R Z4891 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6755 u68 68),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2354 62),Z7370,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3503⟩,⟨⟨Z675,Z5252,Z675,Z675⟩,⟨Z1822,(R (R (R Z6843 u28 28) u68 68) u104 104),Z1822,Z1822⟩,⟨(R u121 Z2547 121),(R (R Z7558 u82 82) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨(R u20 Z926 20),(R (R Z5662 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2018 71),(R Z6997 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4516,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5701 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z7063 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2900 u64 64),(R (R Z7825 u104 104) u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z293,(R Z4749 u76 76),Z293,Z293⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5856 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2252,(R (R Z7252 u28 28) u104 104),Z2252,Z2252⟩,(R u126 Z3304 126)⟩,⟨⟨Z514,Z4964,Z514,Z514⟩,⟨Z1726,(R Z6782 u68 68),Z1726,Z1726⟩,⟨Z2401,Z7468,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R (R Z5302 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z6869 u68 68) u104 104),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2637,(R Z7603 u116 116),Z2637,Z2637⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,Z5750,Z1099,Z1099⟩,⟨Z2159,(R Z7131 u28 28),Z2159,Z2159⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z328 71),(R Z4842 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z6545 u28 28),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2276,(R Z7284 u104 104),Z2276,Z2276⟩,Z3380⟩,⟨⟨(R Z570 u28 28),(R (R Z5011 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1756,(R (R Z6802 u68 68) u82 82),Z1756,Z1756⟩,⟨(R Z2451 u127 127),(R Z7495 u82 82),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3712⟩,⟨⟨Z771,Z5474,Z771,Z771⟩,⟨Z1928,Z6901,Z1928,Z1928⟩,⟨(R u20 Z2675 20),(R Z7628 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4640,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5777,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z7173,Z2207,Z2207⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6738 u28 28) u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2320,Z7320,Z2320,Z2320⟩,Z3439⟩,⟨⟨Z647,(R (R Z5056 u63 63) u127 127),Z647,Z647⟩,⟨Z1799,(R Z6820 u68 68),Z1799,Z1799⟩,⟨(R Z2504 u104 104),(R (R (R Z7526 u28 28) u82 82) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6938,Z1977,Z1977⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7748 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4704,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1217 96),Z5817,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2236,(R Z7209 u82 82),Z2236,Z2236⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z453,(R (R (R Z4903 u63 63) u76 76) u127 127),Z453,Z453⟩,⟨(R u1 Z1674 1),(R Z6760 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2362 62),(R Z7399 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3517⟩,⟨⟨Z680,Z5260,Z680,Z680⟩,⟨Z1826,(R Z6849 u68 68),Z1826,Z1826⟩,⟨Z2560,(R (R Z7564 u82 82) u116 116),Z2560,Z2560⟩,Z3830⟩,⟨⟨(R Z966 u84 84),Z5666,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2032,(R Z7014 u116 116),Z2032,Z2032⟩,⟨(R u126 Z2812 126),(R Z7782 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4532,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),Z5710,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2112 121),Z7075,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2928 u104 104),(R Z7834 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z297,(R Z4778 u76 76),Z297,Z297⟩,⟨(R Z1364 u28 28),Z5866,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,Z7262,Z2256,Z2256⟩,Z3321⟩,⟨⟨(R Z541 u76 76),(R Z4971 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1735,(R (R Z6788 u68 68) u104 104),Z1735,Z1735⟩,⟨Z2423,(R Z7474 u104 104),Z2423,Z2423⟩,Z3645⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,(R (R Z6874 u68 68) u104 104),Z1893,Z1893⟩,⟨Z2659,(R Z7610 u116 116),Z2659,Z2659⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4587 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z5755,Z1118,Z1118⟩,⟨Z2171,(R Z7153 u104 104),Z2171,Z2171⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z332 71),(R Z4852 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1455,(R Z6713 u68 68),Z1455,Z1455⟩,⟨Z2285,(R Z7290 u116 116),Z2285,Z2285⟩,Z3386⟩,⟨⟨Z605,(R (R Z5028 u63 63) u127 127),Z605,Z605⟩,⟨Z1760,(R Z6806 u68 68),Z1760,Z1760⟩,⟨Z2463,(R (R Z7499 u82 82) u116 116),Z2463,Z2463⟩,Z3718⟩,⟨⟨(R Z782 u32 32),Z5489,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1948,Z6911,Z1948,Z1948⟩,⟨(R u20 Z2679 20),Z7698,(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5782 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2214,Z7179,Z2214,Z2214⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z398 1),(R Z4874 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1640 96),(R Z6744 u68 68),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2336,(R Z7333 u28 28),Z2336,Z2336⟩,Z3446⟩,⟨⟨Z652,(R (R Z5221 u63 63) u127 127),Z652,Z652⟩,⟨Z1813,(R Z6832 u68 68),Z1813,Z1813⟩,⟨(R u57 Z2509 57),(R (R Z7541 u82 82) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z6947 u82 82),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,(R (R Z7752 u28 28) u116 116),Z2772,Z2772⟩,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨Z262,(R (R Z4728 u63 63) u127 127),Z262,Z262⟩,⟨(R Z1231 u84 84),(R (R Z5831 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2240,(R Z7217 u28 28),Z2240,Z2240⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z466 u26 26),Z4928,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u65 Z1694 65),(R Z6764 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),Z7417,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3524⟩,⟨⟨(R Z701 u94 94),(R (R Z5267 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1830,(R (R Z6854 u68 68) u116 116),Z1830,Z1830⟩,⟨Z2585,(R Z7576 u116 116),Z2585,Z2585⟩,Z3840⟩,⟨⟨(R u20 Z973 20),Z5678,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2041,Z7040,Z2041,Z2041⟩,⟨(R u126 Z2818 126),Z7799,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4551 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5727,Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z7079,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R (R Z7846 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4802 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z6005 u68 68),Z1373,Z1373⟩,⟨Z2260,Z7272,Z2260,Z2260⟩,Z3337⟩,⟨⟨Z547,(R Z4977 u93 93),Z547,Z547⟩,⟨Z1744,(R (R Z6793 u68 68) u82 82),Z1744,Z1744⟩,⟨Z2431,(R Z7480 u104 104),Z2431,Z2431⟩,Z3670⟩,⟨⟨(R u71 Z745 71),Z5451,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R (R Z6879 u68 68) u116 116),Z1902,Z1902⟩,⟨(R Z2663 u116 116),(R Z7618 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4598,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5767 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2180,(R Z7158 u104 104),Z2180,Z2180⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z338 7),(R Z4857 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1470,(R Z6723 u68 68),Z1470,Z1470⟩,⟨(R Z2293 u76 76),Z7299,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3415⟩,⟨⟨Z620,Z5034,Z620,Z620⟩,⟨Z1764,(R Z6811 u68 68),Z1764,Z1764⟩,⟨Z2481,(R Z7506 u82 82),Z2481,Z2481⟩,Z3735⟩,⟨⟨(R u96 Z794 96),(R (R Z5502 u63 63) u127 127),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1957,Z6919,Z1957,Z1957⟩,⟨Z2683,(R Z7728 u116 116),Z2683,Z2683⟩,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4672 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1172 71),Z5796,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,Z7189,Z2220,Z2220⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4884 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1652 96),(R (R Z6750 u68 68) u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2346 u125 125),(R Z7356 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3470⟩,⟨⟨Z657,(R Z5230 u93 93),Z657,Z657⟩,⟨Z1817,(R Z6838 u68 68),Z1817,Z1817⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7550 u82 82) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3784⟩,⟨⟨(R u20 Z868 20),Z5655,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1995 7),Z6974,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),(R (R Z7759 u28 28) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z4732 u63 63) u127 127),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5840,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2244,Z7224,Z2244,Z2244⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z484,Z4932,Z484,Z484⟩,⟨(R u65 Z1701 65),(R Z6770 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),(R Z7442 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨Z705,(R (R Z5284 u63 63) u127 127),Z705,Z705⟩,⟨Z1834,(R Z6859 u68 68),Z1834,Z1834⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z7586 u116 116),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3860⟩,⟨⟨(R u20 Z980 20),Z5691,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2047,(R Z7048 u104 104),Z2047,Z2047⟩,⟨(R u117 Z2855 117),(R Z7809 u104 104),(R u117 Z2855 117),(R u117 Z2855 117)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4490,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5697 u63 63) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2055,Z7055,Z2055,Z2055⟩,⟨Z2878,Z7820,Z2878,Z2878⟩⟩,⟨⟨Z290,(R Z4744 u76 76),Z290,Z290⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5852 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2249,(R Z7246 u116 116),Z2249,Z2249⟩,(R u126 Z3301 126)⟩,⟨⟨Z499,Z4955,Z499,Z499⟩,⟨Z1720,(R (R Z6779 u68 68) u82 82),Z1720,Z1720⟩,⟨(R u126 Z2393 126),Z7461,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3608⟩,⟨⟨(R u7 Z716 7),(R (R Z5297 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,(R Z6865 u68 68),Z1846,Z1846⟩,⟨Z2632,(R Z7594 u28 28),Z2632,Z2632⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z5741,Z1086,Z1086⟩,⟨Z2131,Z7101,Z2131,Z2131⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1386,Z6143,Z1386,Z1386⟩,⟨Z2271,(R Z7278 u104 104),Z2271,Z2271⟩,Z3375⟩,⟨⟨Z557,Z5005,Z557,Z557⟩,⟨Z1753,(R (R Z6799 u68 68) u82 82),Z1753,Z1753⟩,⟨(R Z2448 u127 127),(R (R Z7491 u28 28) u82 82),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3707⟩,⟨⟨Z754,(R (R Z5463 u63 63) u127 127),Z754,Z754⟩,⟨Z1919,Z6888,Z1919,Z1919⟩,⟨(R u20 Z2670 20),(R Z7624 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4620 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1141 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),(R Z7164 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z362 71),(R Z4863 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1564,(R Z6731 u68 68),Z1564,Z1564⟩,⟨Z2310,(R Z7311 u82 82),Z2310,Z2310⟩,Z3430⟩,⟨⟨Z632,(R (R Z5046 u63 63) u127 127),Z632,Z632⟩,⟨Z1791,(R (R Z6816 u68 68) u116 116),Z1791,Z1791⟩,⟨(R Z2501 u104 104),(R (R Z7520 u82 82) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3757⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1974 u104 104),Z6924,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2758 117),(R (R Z7743 u28 28) u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4090⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4692 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1195 20),(R (R Z5806 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2226,(R Z7200 u116 116),Z2226,Z2226⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R Z6757 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2356 62),(R Z7375 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3505⟩,⟨⟨Z677,Z5255,Z677,Z677⟩,⟨Z1823,(R (R Z6844 u28 28) u68 68),Z1823,Z1823⟩,⟨(R u121 Z2548 121),(R (R (R Z7559 u82 82) u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨Z943,Z5663,Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z7007 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4520,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,Z5705,Z1025,Z1025⟩,⟨(R u57 Z2091 57),(R Z7068 u82 82),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2904 u64 64),Z7827,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z294,(R (R (R Z4750 u63 63) u76 76) u127 127),Z294,Z294⟩,⟨Z1341,Z5860,Z1341,Z1341⟩,⟨Z2253,(R Z7253 u28 28),Z2253,Z2253⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z515,(R (R Z4965 u63 63) u127 127),Z515,Z515⟩,⟨Z1729,(R (R Z6783 u28 28) u68 68),Z1729,Z1729⟩,⟨Z2402,(R Z7469 u104 104),Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5306 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6871 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2651,Z7605,Z2651,Z2651⟩,Z3875⟩⟩,⟨⟨⟨Z35,Z4578,Z35,Z35⟩,⟨Z1102,(R (R Z5751 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2161,(R (R Z7132 u28 28) u104 104),Z2161,Z2161⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z329 71),(R Z4847 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1424 90),(R Z6547 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2279,(R (R Z7285 u104 104) u116 116),Z2279,Z2279⟩,Z3382⟩,⟨⟨(R Z572 u28 28),Z5013,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1757,(R (R Z6803 u68 68) u82 82),Z1757,Z1757⟩,⟨(R Z2452 u127 127),(R (R Z7496 u82 82) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3713⟩,⟨⟨Z776,(R (R Z5480 u63 63) u127 127),Z776,Z776⟩,⟨Z1931,Z6902,Z1931,Z1931⟩,⟨(R u20 Z2676 20),(R Z7630 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5778 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,(R Z7174 u82 82),Z2210,Z2210⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,(R Z4869 u76 76),Z387,Z387⟩,⟨(R u96 Z1637 96),(R Z6741 u68 68),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2323,(R Z7322 u28 28),Z2323,Z2323⟩,Z3441⟩,⟨⟨(R Z649 u93 93),(R Z5208 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1802,(R Z6822 u68 68),Z1802,Z1802⟩,⟨(R Z2505 u104 104),(R (R (R Z7529 u28 28) u82 82) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3763⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z6940,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7749 u28 28) u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4110⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1222 96),Z5821,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,(R Z7211 u82 82),Z2237,Z2237⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z461 u26 26),Z4922,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u1 Z1675 1),(R Z6761 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2364 62),(R Z7407 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3519⟩,⟨⟨Z689,Z5262,Z689,Z689⟩,⟨Z1827,(R Z6850 u68 68),Z1827,Z1827⟩,⟨Z2566,(R (R Z7566 u82 82) u116 116),Z2566,Z2566⟩,Z3833⟩,⟨⟨(R Z967 u84 84),Z5670,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2035,(R (R Z7029 u104 104) u116 116),Z2035,Z2035⟩,⟨(R u126 Z2813 126),Z7783,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R (R Z5716 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2115 121),Z7076,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7837,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z298,(R Z4781 u76 76),Z298,Z298⟩,⟨(R Z1365 u28 28),(R (R Z5868 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,Z7265,Z2257,Z2257⟩,Z3326⟩,⟨⟨(R Z543 u76 76),(R Z4973 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1739,(R Z6789 u68 68),Z1739,Z1739⟩,⟨(R Z2427 u63 63),Z7476,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3647⟩,⟨⟨(R u71 Z739 71),Z5444,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1894 u53 53),(R (R Z6875 u68 68) u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2660 u116 116),(R Z7613 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4588 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5759,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2173,Z7154,Z2173,Z2173⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z333 71),(R Z4853 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z6715 u68 68),Z1461,Z1461⟩,⟨(R Z2290 u76 76),(R Z7293 u82 82),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3388⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨Z1761,(R Z6807 u68 68),Z1761,Z1761⟩,⟨(R Z2475 u64 64),(R Z7500 u82 82),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3719⟩,⟨⟨(R Z783 u32 32),(R (R Z5493 u63 63) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1950,(R Z6912 u104 104),Z1950,Z1950⟩,⟨Z2680,(R Z7710 u116 116),Z2680,Z2680⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4654,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1167 71),Z5786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,Z7180,Z2216,Z2216⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1649 96),(R Z6745 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2342 u125 125),Z7334,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3454⟩,⟨⟨Z653,(R Z5225 u93 93),Z653,Z653⟩,⟨Z1814,(R Z6833 u68 68),Z1814,Z1814⟩,⟨(R u57 Z2515 57),(R (R Z7544 u82 82) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3780⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z6948 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2783 62),(R (R Z7754 u28 28) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z4729 u63 63) u127 127),Z267,Z267⟩,⟨Z1235,(R (R Z5836 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2241,Z7221,Z2241,Z2241⟩,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z472 90),Z4929,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1695 65),(R Z6766 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z7419,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3528⟩,⟨⟨(R Z702 u94 94),Z5270,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1831,(R Z6856 u68 68),Z1831,Z1831⟩,⟨Z2586,Z7581,Z2586,Z2586⟩,Z3854⟩,⟨⟨(R u20 Z974 20),(R (R Z5679 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2042,(R Z7043 u28 28),Z2042,Z2042⟩,⟨Z2825,Z7800,Z2825,Z2825⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4552 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5729,Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z7080 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),(R Z7849 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4804 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R Z6007 u68 68),Z1374,Z1374⟩,⟨Z2261,(R Z7273 u104 104),Z2261,Z2261⟩,Z3339⟩,⟨⟨Z548,(R (R (R Z4978 u63 63) u93 93) u127 127),Z548,Z548⟩,⟨Z1746,(R (R Z6794 u68 68) u82 82),Z1746,Z1746⟩,⟨Z2432,(R (R Z7481 u104 104) u116 116),Z2432,Z2432⟩,Z3672⟩,⟨⟨(R u71 Z746 71),Z5452,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u117 Z1903 117),(R (R Z6881 u68 68) u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2664 u116 116),Z7619,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4602,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5768,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R Z2183 u122 122),Z7159,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3018⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1472,(R Z6724 u68 68),Z1472,Z1472⟩,⟨(R Z2294 u76 76),(R Z7307 u82 82),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3422⟩,⟨⟨Z621,(R (R Z5035 u63 63) u127 127),Z621,Z621⟩,⟨Z1765,(R Z6812 u68 68),Z1765,Z1765⟩,⟨Z2486,(R Z7513 u82 82),Z2486,Z2486⟩,Z3737⟩,⟨⟨(R u96 Z798 96),(R (R Z5507 u63 63) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1969,Z6920,Z1969,Z1969⟩,⟨(R u20 Z2684 20),(R Z7732 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4062⟩⟩,⟨⟨⟨Z163,Z4676,Z163,Z163⟩,⟨(R u71 Z1174 71),Z5799,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,(R Z7192 u28 28),Z2221,Z2221⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4886 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6752 u68 68),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2347 u125 125),(R (R Z7357 u28 28) u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3471⟩,⟨⟨Z663,(R Z5232 u93 93),Z663,Z663⟩,⟨Z1818,(R (R Z6840 u28 28) u68 68),Z1818,Z1818⟩,⟨(R u121 Z2541 121),(R (R Z7552 u82 82) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R u20 Z877 20),Z5657,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1996 7),Z6983,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),(R (R Z7760 u28 28) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨Z284,(R Z4734 u76 76),Z284,Z284⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5841,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2245,(R Z7225 u116 116),Z2245,Z2245⟩,(R u126 Z3201 126)⟩,⟨⟨(R u90 Z485 90),Z4934,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1703 65),(R Z6772 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),(R Z7447 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579⟩,⟨⟨(R u7 Z707 7),(R (R Z5291 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1835,(R Z6860 u68 68),Z1835,Z1835⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7590 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3861⟩,⟨⟨(R u20 Z982 20),(R (R Z5692 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2048,Z7049,Z2048,Z2048⟩,⟨Z2857,(R (R Z7810 u104 104) u116 116),Z2857,Z2857⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4494,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5699,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2083,(R Z7058 u28 28),Z2083,Z2083⟩,⟨Z2888,(R Z7823 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z291,(R Z4745 u76 76),Z291,Z291⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5854,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2250,(R Z7250 u28 28),Z2250,Z2250⟩,(R u126 Z3302 126)⟩,⟨⟨Z500,Z4958,Z500,Z500⟩,⟨Z1723,(R Z6780 u68 68),Z1723,Z1723⟩,⟨(R u126 Z2394 126),(R Z7463 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3610⟩,⟨⟨(R u7 Z719 7),Z5300,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6866 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2633,(R (R Z7595 u28 28) u116 116),Z2633,Z2633⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5742 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2136,(R Z7102 u104 104),Z2136,Z2136⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z326 71),(R Z4839 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R Z6151 u104 104),Z1391,Z1391⟩,⟨Z2273,Z7279,Z2273,Z2273⟩,Z3376⟩,⟨⟨Z564,Z5006,Z564,Z564⟩,⟨Z1754,(R (R Z6800 u68 68) u82 82),Z1754,Z1754⟩,⟨Z2449,(R Z7492 u82 82),Z2449,Z2449⟩,Z3708⟩,⟨⟨Z758,Z5468,Z758,Z758⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,⟨Z2671,(R (R Z7625 u104 104) u116 116),Z2671,Z2671⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4624,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z5774,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R (R Z7165 u104 104) u116 116),Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z363 71),(R Z4865 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u32 32),(R Z6732 u68 68),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2316,(R Z7314 u82 82),Z2316,Z2316⟩,Z3433⟩,⟨⟨Z638,(R (R Z5050 u63 63) u127 127),Z638,Z638⟩,⟨Z1793,(R Z6817 u68 68),Z1793,Z1793⟩,⟨(R Z2502 u104 104),(R Z7521 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),(R Z5544 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,(R Z6932 u82 82),Z1975,Z1975⟩,⟨(R u117 Z2761 117),(R Z7744 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4698,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1201 20),(R (R Z5815 u63 63) u127 127),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2232,(R Z7203 u82 82),Z2232,Z2232⟩,(R Z3120 u122 122)⟩,⟨⟨Z440,(R (R (R Z4897 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R u1 Z1666 1),(R Z6758 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2358 62),(R (R Z7390 u104 104) u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3512⟩,⟨⟨Z678,Z5256,Z678,Z678⟩,⟨Z1824,(R (R Z6845 u28 28) u68 68),Z1824,Z1824⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7561 u82 82),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3828⟩,⟨⟨Z956,Z5664,Z956,Z956⟩,⟨(R u71 Z2022 71),Z7010,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7769,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u53 53),(R (R Z5706 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2095 57),Z7069,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7828 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z295,(R Z4774 u76 76),Z295,Z295⟩,⟨Z1358,(R (R Z5861 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2254,(R Z7254 u28 28),Z2254,Z2254⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z519,(R Z4968 u93 93),Z519,Z519⟩,⟨Z1731,(R Z6786 u68 68),Z1731,Z1731⟩,⟨Z2403,Z7470,Z2403,Z2403⟩,Z3632⟩,⟨⟨(R u7 Z725 7),(R (R Z5311 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R (R Z6872 u68 68) u116 116),Z1871,Z1871⟩,⟨Z2655,(R Z7607 u104 104),Z2655,Z2655⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R Z5752 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2162,Z7139,Z2162,Z2162⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1427 96),Z6577,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2280,Z7287,Z2280,Z2280⟩,Z3384⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1758,(R (R (R Z6804 u68 68) u82 82) u116 116),Z1758,Z1758⟩,⟨(R Z2453 u127 127),(R Z7497 u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3715⟩,⟨⟨(R Z779 u32 32),Z5482,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1937,(R Z6903 u82 82),Z1937,Z1937⟩,⟨Z2677,(R Z7632 u116 116),Z2677,Z2677⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4646 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5780,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z7176,Z2212,Z2212⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z389 1),(R Z4870 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1638 96),(R Z6742 u68 68),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2330,Z7326,Z2330,Z2330⟩,Z3443⟩,⟨⟨(R Z650 u93 93),Z5216,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1805,(R Z6823 u68 68),Z1805,Z1805⟩,⟨(R Z2506 u104 104),(R (R Z7537 u82 82) u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z6944 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7750 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4112⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4724,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1223 96),(R (R Z5822 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,(R (R Z7213 u82 82) u116 116),Z2238,Z2238⟩,(R u62 Z3181 62)⟩,⟨⟨Z462,Z4926,Z462,Z462⟩,⟨(R u65 Z1689 65),(R (R Z6762 u68 68) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2365 62),(R (R Z7409 u82 82) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3521⟩,⟨⟨Z691,Z5265,Z691,Z691⟩,⟨Z1828,(R (R Z6851 u68 68) u104 104),Z1828,Z1828⟩,⟨Z2581,Z7567,Z2581,Z2581⟩,Z3835⟩,⟨⟨(R Z968 u84 84),(R (R Z5671 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2036,Z7037,Z2036,Z2036⟩,⟨(R u126 Z2815 126),Z7784,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4544,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R (R Z5724 u63 63) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2117 121),(R Z7077 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7843 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4782 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1368,(R (R Z5872 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2258,(R Z7267 u104 104),Z2258,Z2258⟩,Z3327⟩,⟨⟨(R Z544 u76 76),(R Z4974 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1740,(R Z6790 u68 68),Z1740,Z1740⟩,⟨Z2428,(R Z7477 u116 116),Z2428,Z2428⟩,Z3661⟩,⟨⟨(R u71 Z740 71),Z5446,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,(R (R (R Z6876 u68 68) u104 104) u116 116),Z1899,Z1899⟩,⟨(R Z2661 u116 116),Z7615,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4590,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5760 u63 63) u127 127),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2175,Z7155,Z2175,Z2175⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z335 7),(R Z4854 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,(R Z6716 u68 68),Z1464,Z1464⟩,⟨(R Z2291 u76 76),Z7294,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3390⟩,⟨⟨Z615,Z5030,Z615,Z615⟩,⟨Z1762,(R (R Z6808 u28 28) u68 68),Z1762,Z1762⟩,⟨(R Z2477 u64 64),(R Z7501 u82 82),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3722⟩,⟨⟨(R Z784 u32 32),Z5496,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1955,(R Z6915 u116 116),Z1955,Z1955⟩,⟨(R u20 Z2681 20),(R Z7723 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4662,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1169 71),(R (R Z5787 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,(R Z7183 u104 104),Z2217,Z2217⟩,Z3071⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1650 96),(R (R Z6746 u68 68) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2344 u125 125),Z7337,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3458⟩,⟨⟨Z654,(R Z5228 u93 93),Z654,Z654⟩,⟨Z1815,(R Z6835 u68 68),Z1815,Z1815⟩,⟨(R u57 Z2516 57),(R (R Z7547 u82 82) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3782⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z6950 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2786 62),(R Z7755 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z4730 u63 63) u127 127),Z268,Z268⟩,⟨(R u57 Z1248 57),(R (R Z5837 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7222 u104 104),Z2242,Z2242⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 Z476 90),Z4930,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1698 65),(R Z6767 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),Z7420,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩,⟨⟨(R Z703 u94 94),Z5275,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1832,(R Z6857 u68 68),Z1832,Z1832⟩,⟨(R (R Z2607 u116 116) u122 122),Z7582,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3858⟩,⟨⟨(R u20 Z976 20),Z5681,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2044,Z7046,Z2044,Z2044⟩,⟨(R (R Z2851 u53 53) u63 63),(R Z7801 u116 116),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4554,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5731 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z7088 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R Z6095 u116 116),Z1375,Z1375⟩,⟨Z2262,Z7274,Z2262,Z2262⟩,Z3353⟩,⟨⟨Z551,Z5000,Z551,Z551⟩,⟨Z1749,(R (R Z6795 u68 68) u82 82),Z1749,Z1749⟩,⟨Z2434,(R Z7484 u116 116),Z2434,Z2434⟩,Z3677⟩,⟨⟨(R u71 Z748 71),(R (R Z5453 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u117 Z1905 117),(R (R Z6883 u68 68) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,Z7620,Z2665,Z2665⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5769,Z1129,Z1129⟩,⟨(R Z2185 u122 122),Z7160,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z341 7),(R Z4859 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1509 62),(R Z6725 u68 68),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,(R Z7308 u82 82),Z2295,Z2295⟩,Z3425⟩,⟨⟨Z623,Z5036,Z623,Z623⟩,⟨Z1773,(R (R Z6813 u68 68) u104 104),Z1773,Z1773⟩,⟨Z2487,(R Z7515 u82 82),Z2487,Z2487⟩,Z3750⟩,⟨⟨Z799,(R (R Z5508 u63 63) u127 127),Z799,Z799⟩,⟨(R Z1971 u104 104),Z6921,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u20 Z2685 20),(R Z7735 u28 28),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4064⟩⟩,⟨⟨⟨Z194,Z4688,Z194,Z194⟩,⟨(R u71 Z1175 71),Z5800,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,Z7196,Z2222,Z2222⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4887 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6753 u68 68),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2348,(R Z7359 u28 28),Z2348,Z2348⟩,Z3472⟩,⟨⟨Z666,(R Z5233 u93 93),Z666,Z666⟩,⟨Z1819,(R (R Z6841 u28 28) u68 68),Z1819,Z1819⟩,⟨(R u121 Z2542 121),(R (R Z7555 u82 82) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨Z917,Z5660,Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6995 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2792 62),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4322⟩⟩,⟨⟨⟨Z287,(R Z4739 u76 76),Z287,Z287⟩,⟨(R u121 Z1276 121),(R (R Z5842 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z7235,Z2246,Z2246⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 Z486 90),Z4935,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1704 65),(R Z6773 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),(R (R Z7448 u28 28) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨(R u7 Z710 7),Z5292,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,(R (R Z6861 u68 68) u116 116),Z1836,Z1836⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),(R Z7591 u28 28),(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,Z3862⟩,⟨⟨(R u20 Z983 20),Z5693,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2050,Z7050,Z2050,Z2050⟩,⟨(R u117 Z2863 117),(R Z7813 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4510 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5700,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u57 Z2086 57),Z7061,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2899 u64 64),(R Z7824 u104 104),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z292,(R Z4748 u76 76),Z292,Z292⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5855,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2251,(R Z7251 u28 28),Z2251,Z2251⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z503,Z4960,Z503,Z503⟩,⟨Z1724,(R Z6781 u68 68),Z1724,Z1724⟩,⟨Z2396,(R Z7466 u116 116),Z2396,Z2396⟩,Z3611⟩,⟨⟨(R u7 Z720 7),Z5301,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6867 u68 68) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2635,Z7599,Z2635,Z2635⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R (R Z5746 u63 63) u127 127),Z1098,Z1098⟩,⟨Z2157,(R Z7130 u28 28),Z2157,Z2157⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z327 71),(R Z4840 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,Z6245,Z1393,Z1393⟩,⟨Z2274,Z7280,Z2274,Z2274⟩,Z3378⟩,⟨⟨(R Z569 u28 28),Z5009,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1755,(R (R (R Z6801 u68 68) u82 82) u104 104),Z1755,Z1755⟩,⟨(R Z2450 u127 127),(R Z7494 u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3710⟩,⟨⟨Z765,(R (R Z5472 u63 63) u127 127),Z765,Z765⟩,⟨Z1925,(R Z6899 u116 116),Z1925,Z1925⟩,⟨(R u20 Z2673 20),Z7627,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4628,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5776,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z7168 u116 116),Z2198,Z2198⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),(R Z4866 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1579 u63 63),(R Z6733 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2318,(R (R Z7318 u82 82) u116 116),Z2318,Z2318⟩,Z3437⟩,⟨⟨(R Z646 u93 93),(R (R Z5055 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1794,(R Z6818 u68 68),Z1794,Z1794⟩,⟨Z2503,(R (R Z7524 u28 28) u82 82),Z2503,Z2503⟩,Z3760⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u104 104),Z6933,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7746 u28 28) u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4702,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1210 96),(R (R Z5816 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2233,(R Z7204 u82 82),Z2233,Z2233⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z444,(R (R (R Z4902 u63 63) u76 76) u127 127),Z444,Z444⟩,⟨(R u1 Z1672 1),(R (R Z6759 u68 68) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2360 62),(R Z7398 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3515⟩,⟨⟨Z679,(R (R Z5257 u63 63) u127 127),Z679,Z679⟩,⟨Z1825,(R (R (R Z6846 u28 28) u68 68) u116 116),Z1825,Z1825⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7562 u82 82) u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3829⟩,⟨⟨(R Z964 u84 84),Z5665,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),(R Z7011 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2809 126),Z7776,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R (R Z5707 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2099 57),(R Z7072 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7833 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z296,(R Z4777 u76 76),Z296,Z296⟩,⟨(R Z1363 u28 28),(R (R Z5862 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,Z7259,Z2255,Z2255⟩,Z3319⟩,⟨⟨(R Z540 u76 76),(R Z4969 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1732,(R Z6787 u68 68),Z1732,Z1732⟩,⟨Z2412,Z7471,Z2412,Z2412⟩,Z3635⟩,⟨⟨(R u71 Z733 71),(R (R Z5312 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1873,(R Z6873 u68 68),Z1873,Z1873⟩,⟨Z2656,Z7608,Z2656,Z2656⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4586 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,Z5754,Z1106,Z1106⟩,⟨Z2166,(R Z7150 u116 116),Z2166,Z2166⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z331 71),(R Z4849 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6579,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2282,(R Z7288 u116 116),Z2282,Z2282⟩,Z3385⟩,⟨⟨Z602,(R (R Z5020 u63 63) u127 127),Z602,Z602⟩,⟨Z1759,(R (R Z6805 u68 68) u82 82),Z1759,Z1759⟩,⟨Z2454,(R Z7498 u82 82),Z2454,Z2454⟩,Z3716⟩,⟨⟨Z780,(R (R Z5487 u63 63) u127 127),Z780,Z780⟩,⟨Z1945,Z6909,Z1945,Z1945⟩,⟨Z2678,(R Z7693 u28 28),Z2678,Z2678⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4648 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5781,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,(R Z7178 u28 28),Z2213,Z2213⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),(R Z4873 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1639 96),(R (R Z6743 u68 68) u104 104),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2334,Z7332,Z2334,Z2334⟩,Z3445⟩,⟨⟨(R Z651 u93 93),Z5220,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1808,(R (R Z6827 u68 68) u116 116),Z1808,Z1808⟩,⟨Z2507,(R Z7539 u82 82),Z2507,Z2507⟩,Z3776⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R Z6946 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7751 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4114⟩⟩,⟨⟨⟨Z247,(R (R Z4726 u63 63) u127 127),Z247,Z247⟩,⟨(R u96 Z1228 96),(R (R Z5827 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2239,Z7216,Z2239,Z2239⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z465 u26 26),Z4927,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1692 65),(R Z6763 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),Z7412,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3522⟩,⟨⟨(R Z699 u94 94),Z5266,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1829,(R Z6852 u68 68),Z1829,Z1829⟩,⟨Z2582,Z7572,Z2582,Z2582⟩,Z3837⟩,⟨⟨(R u20 Z971 20),Z5673,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2038,Z7038,Z2038,Z2038⟩,⟨(R u126 Z2816 126),(R Z7798 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4550 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),Z5726,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2119 121),Z7078,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2938 57),(R (R Z7844 u104 104) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,(R Z5959 u68 68),Z1370,Z1370⟩,⟨Z2259,(R Z7270 u116 116),Z2259,Z2259⟩,Z3335⟩,⟨⟨Z545,(R Z4976 u93 93),Z545,Z545⟩,⟨Z1743,(R (R Z6791 u68 68) u116 116),Z1743,Z1743⟩,⟨Z2429,Z7478,Z2429,Z2429⟩,Z3665⟩,⟨⟨(R u71 Z742 71),Z5448,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u117 Z1900 117),(R Z6878 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2662 u116 116),(R Z7616 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),Z5761,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,(R Z7156 u116 116),Z2177,Z2177⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z336 7),(R Z4856 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1469,(R Z6719 u68 68),Z1469,Z1469⟩,⟨(R Z2292 u76 76),(R Z7297 u28 28),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3413⟩,⟨⟨Z618,Z5033,Z618,Z618⟩,⟨Z1763,(R Z6810 u68 68),Z1763,Z1763⟩,⟨(R Z2480 u64 64),(R Z7503 u82 82),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3733⟩,⟨⟨Z788,(R (R Z5498 u63 63) u127 127),Z788,Z788⟩,⟨Z1956,(R Z6918 u82 82),Z1956,Z1956⟩,⟨(R u20 Z2682 20),(R (R Z7725 u104 104) u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4670 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1171 71),(R (R Z5788 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z7185,Z2219,Z2219⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4883 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1651 96),(R Z6748 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2345 u125 125),(R Z7338 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3469⟩,⟨⟨Z655,(R Z5229 u93 93),Z655,Z655⟩,⟨Z1816,(R (R Z6837 u68 68) u116 116),Z1816,Z1816⟩,⟨(R u121 Z2535 121),(R Z7549 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3783⟩,⟨⟨(R Z859 u82 82),Z5653,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u7 Z1993 7),(R Z6961 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2787 62),(R Z7756 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z4731 u63 63) u127 127),Z269,Z269⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5838,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2243,Z7223,Z2243,Z2243⟩,(R u62 Z3193 62)⟩,⟨⟨(R u90 Z483 90),Z4931,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1700 65),(R (R Z6769 u28 28) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),(R Z7421 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨(R Z704 u94 94),(R (R Z5276 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1833,(R (R Z6858 u68 68) u104 104),Z1833,Z1833⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z7584,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,Z3859⟩,⟨⟨(R u20 Z977 20),(R (R Z5686 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2046,Z7047,Z2046,Z2046⟩,⟨(R u117 Z2852 117),(R Z7808 u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5737 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R (R Z7090 u82 82) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4816 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,Z6103,Z1376,Z1376⟩,⟨Z2269,Z7275,Z2269,Z2269⟩,Z3372⟩,⟨⟨Z553,(R (R Z5001 u63 63) u127 127),Z553,Z553⟩,⟨Z1751,(R (R (R Z6796 u28 28) u68 68) u82 82),Z1751,Z1751⟩,⟨Z2438,(R Z7489 u82 82),Z2438,Z2438⟩,Z3689⟩,⟨⟨(R u71 Z749 71),Z5456,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1911 117),Z6884,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2667,(R Z7621 u116 116),Z2667,Z2667⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5771,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),Z7162,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z343 7),(R Z4861 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1510 62),(R (R Z6726 u68 68) u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2299,(R Z7309 u82 82),Z2299,Z2299⟩,Z3427⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨Z1787,(R Z6814 u68 68),Z1787,Z1787⟩,⟨Z2493,(R Z7516 u82 82),Z2493,Z2493⟩,Z3754⟩,⟨⟨(R u96 Z800 96),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1972 u104 104),(R Z6922 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u20 Z2686 20),(R Z7738 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4689 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R (R Z5801 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2223,Z7198,Z2223,Z2223⟩,Z3107⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z6754 u28 28) u68 68),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2351 62),Z7367,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3501⟩,⟨⟨Z667,(R (R (R Z5234 u63 63) u93 93) u127 127),Z667,Z667⟩,⟨Z1821,(R (R Z6842 u28 28) u68 68),Z1821,Z1821⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7557 u82 82) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3823⟩,⟨⟨(R u20 Z922 20),Z5661,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2016 71),(R (R Z6996 u28 28) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7763 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4328⟩⟩,⟨⟨⟨Z288,(R Z4740 u76 76),Z288,Z288⟩,⟨(R u121 Z1277 121),(R (R Z5846 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z7244,Z2247,Z2247⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4936 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,(R (R Z6774 u68 68) u104 104),Z1706,Z1706⟩,⟨(R u126 Z2390 126),(R Z7449 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨(R u7 Z713 7),Z5295,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1837,(R Z6863 u68 68),Z1837,Z1837⟩,⟨Z2613,(R (R Z7592 u28 28) u104 104),Z2613,Z2613⟩,Z3863⟩,⟨⟨(R u20 Z986 20),Z5695,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2052,(R Z7051 u116 116),Z2052,Z2052⟩,⟨(R u117 Z2864 117),(R Z7818 u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4478⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20319 ok20319)
