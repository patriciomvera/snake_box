import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32996 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 7896125307828606435400) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 1130534361105285182) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404873) (lf 118758396592166) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 7527172387765978988572) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8634040113371674230868) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7969849198544423469064) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 15570763880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416360585) (lf 117661166649416) (lf 12416360585) (lf 12416360585)) (node (lf 106115691405471) (lf 136355146301546) (lf 106115691405471) (lf 106115691405471)) (node (lf 6375956507) (lf 8781442893991406600212) (lf 6375956507) (lf 6375956507)) (lf 1153058409375531192)) (node (node (lf 14966595743) (lf 8412670160794827784246) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 1130496975293464602) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930162520133) (lf 96767358402586) (lf 59930162520133) (lf 59930162520133)) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 9150548940839411433544) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 16846143582) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 8781541985277836836906) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 8486457122796149047324) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9150621005030519259220) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653084887) (lf 7969660049559096819724) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 8781541996272953114686) (lf 974947) (lf 974947))) (node (node (lf 3959676955) (lf 117661971955796) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047702560) (lf 1130514566271811592) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305037) (lf 7010483406417541988374) (lf 15101305037) (lf 15101305037)) (lf 17249018049)) (node (node (lf 12953329823) (lf 136351656640566) (lf 12953329823) (lf 12953329823)) (node (lf 56629748359235) (lf 1130512368859136032) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 130852219371546) (lf 61029808136231) (lf 61029808136231)) (lf 3359035))) (node (node (node (lf 13490004101) (lf 109961632350236) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 128656283091016) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 82472499068936) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 8560172052492199690288) (lf 7315742797) (lf 7315742797))) (node (node (lf 14295474325) (lf 9150638988642703196188) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 126458199326806) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 7231871351402665394188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 8560262135479863541828) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521691) (lf 1835104) (lf 51129505521691) (lf 51129505521691)) (node (lf 1597507) (lf 1130514566540247052) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 855785094336987158) (lf 122609909481630) (lf 122609909481630)) (lf 3547567)) (node (node (lf 1400995) (lf 123157785346106) (lf 1400995) (lf 1400995)) (node (lf 127008023044291) (lf 1130525563401519142) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 12349341728) (lf 131407143297191) (lf 131407143297191)) (lf 3162439))) (node (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 9150593979034708475980) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 7969759126551875895304) (lf 5704933395) (lf 5704933395)) (node (lf 110620845065368920025317422) (lf 891820490707484740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14429905047) (lf 126456320278586) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078618) (lf 136354475212896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136904298930391) (lf 130851279847436) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781943) (lf 130856782774366) (lf 16577781943) (lf 16577781943))) (node (node (lf 990878240020267148) (lf 7527109351664846848054) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692867) (lf 1130488178931875862) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214430691488) (lf 118757322850326) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3178773)) (node (node (lf 10847144912193109418018) (lf 9150539929242110165056) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 1130522265537675312) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 855785095410728998) (lf 8121032807) (lf 8121032807)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 10994736881380318601250) (lf 9150503904843137646664) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7181295691) (lf 1130525565414785092) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 8781650069469870669862) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 792721505079361672) (lf 109961632350236) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638307581975) (lf 8412724220483030745172) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 7969885227341442498568) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107185) (lf 1071975470918910040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14563942537) (lf 131954818023496) (lf 14563942537) (lf 14563942537)) (node (lf 105015911309471) (lf 138002266234954) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 118757188632596) (lf 1810525) (lf 1810525)) (lf 892989)) (node (node (lf 12819095703) (lf 8855401025763917086774) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 1130511268944838682) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604257418382426180) (lf 12349292570) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 123158724870216) (lf 7449468971) (lf 7449468971)) (node (lf 12249052438445024641036) (lf 1130531064717836382) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407411962059) (lf 855785096081817648) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 9150666041026793046100) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 828747003226963980) (lf 122609976631495) (lf 122609976631495)) (node (lf 811059) (lf 127556100358206) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691323553) (lf 1130531058946473992) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832738461) (lf 8560009908611962896406) (lf 14832738461) (lf 14832738461)) (lf 1157561459784024256)) (node (node (lf 12953329821) (lf 9150449853951027707962) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512367419458) (lf 1130525562998865952) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608643271) (lf 91270202834976) (lf 128108608643271) (lf 128108608643271)) (lf 3244351))) (node (node (node (lf 1206980094371930116) (lf 123155772080156) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7583703087) (lf 8265096220299510841420) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 6125039683181291503624) (lf 7449731143) (lf 7449731143)) (node (lf 16175177963) (lf 122057602613296) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312389) (lf 109963377180726) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882133) (lf 828759097855049740) (lf 66526426882133) (lf 66526426882133)) (node (lf 958549) (lf 127556637229126) (lf 958549) (lf 958549))) (node (node (lf 33537319477269) (lf 1867876) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 1130485979774369812) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517664) (lf 12349259798) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260681)) (node (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575462789314) (lf 1130507971483648042) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8781695141208057757862) (lf 1071957877122252832) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293511))) (node (node (node (lf 1695903) (lf 7896044218846057807900) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 9150611993433217990732) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 96766150443016) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 999906881764573252) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805764245) (lf 109964048269376) (lf 10805764245) (lf 10805764245)) (node (lf 4094124061) (lf 8855491123045232099428) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 7305604288900155785236) (lf 16711885015) (lf 16711885015)) (lf 13872496543863466164312)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692805) (lf 1130500273559961622) (lf 46734143692805) (lf 46734143692805)) (node (lf 7181492323) (lf 8560262110191096102934) (lf 7181492323) (lf 7181492323)) (lf 3162391)) (node (node (lf 100067236438178) (lf 9150548936441364922432) (lf 100067236438178) (lf 100067236438178)) (node (lf 110514274869385) (lf 138001461477438) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161893) (lf 12349390886) (lf 7584161893) (lf 7584161893)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 102266259726498) (lf 8486457146985404858440) (lf 102266259726498) (lf 102266259726498)) (node (lf 129206509478091) (lf 1130525565549002822) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020816129425608) (lf 7969786166841337839658) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812127763) (lf 8412634117704157593628) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 9150593983432754987092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 122054918258696) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856689) (lf 7305793463174249873470) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972865490509791368) (lf 117661435084876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 864796144299262110) (lf 1130488177992351752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 761885) (lf 6125012669280108625942) (lf 761885) (lf 761885)) (lf 2056429)) (node (node (lf 1318945) (lf 8855446061760190873654) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 1130525562596212762) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 1071957876719599642) (lf 15906709733) (lf 15906709733)) (lf 3522857))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 11879702699) (lf 9150611991234194735176) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 828739306377019400) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234498250) (lf 12349472816) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1243039678521843716) (lf 8486511165991677591580) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 9076653869361651925158) (lf 8634085150467459645526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 7969687071156861091852) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 8781695118660283990078) (lf 2023651) (lf 2023651))) (node (node (lf 86871888846994) (lf 128657222615126) (lf 86871888846994) (lf 86871888846994)) (node (lf 141300197695665) (lf 1130488178260787212) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338079) (lf 6494019608349008805910) (lf 6510338079) (lf 6510338079)) (lf 3227907)) (node (node (lf 123708011454621) (lf 9150485882748046737466) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854511682) (lf 1130500274633703462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407277777063) (lf 6494019613846566944800) (lf 131407277777063) (lf 131407277777063)) (lf 3375425))) (node (node (node (lf 85771571798148) (lf 131951865233436) (lf 85771571798148) (lf 85771571798148)) (node (lf 132504104607919) (lf 8855392030659290234956) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714443) (lf 6272640657369000624136) (lf 16040714443) (lf 16040714443)) (node (lf 16175177933) (lf 882809992917844030) (lf 16175177933) (lf 16175177933))) (node (node (lf 1252047977422446610) (lf 1490998) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 34638710399019) (lf 125359358771296) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287332425) (lf 882806691430170636) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147447) (lf 8560289158177139441734) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 131957099724906) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1130496974890811412) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 1071957876451164182) (lf 123710025179297) (lf 123710025179297)) (lf 3260685)) (node (node (lf 1876131) (lf 8265042170506912530496) (lf 1876131) (lf 1876131)) (node (lf 48933166964805) (lf 16845717546) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 8560172043696106668064) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 1140957193) (lf 9150422815860589019164) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 51132995625029) (lf 12349145096) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407411994799) (lf 999907981276201030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805764233) (lf 125357211287616) (lf 10805764233) (lf 10805764233)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 7010483405318030360596) (lf 16711885013) (lf 16711885013)) (lf 141303956300009)) (node (node (lf 4228112411) (lf 105565330604086) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 1130512368188047382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635)) (lf 3326231)) (node (node (lf 1035927981531652258) (lf 125357211287616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906181) (lf 138003608961118) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 7231979452087373643814) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)))) (node (node (node (node (lf 106663500726404) (lf 3375481) (lf 106663500726404) (lf 106663500726404)) (node (lf 1053944579064422562) (lf 116561655005256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053955576194228418) (lf 1130525565817438282) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030211084331) (lf 1044936280029069354) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8855464092651374805076) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 828743704692031500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 108864402407486) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 972878685320413320) (lf 128656551526476) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356260897) (lf 1130500272620437512) (lf 35738356260897) (lf 35738356260897)) (node (lf 6241820749) (lf 8191048005539336503318) (lf 6241820749) (lf 6241820749)) (lf 1941725)) (node (node (lf 10625756967207516225552) (lf 8855473083357955145782) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670170696942895236) (lf 1130496975696117792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8560145018799807512602) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 9150620998433449492552) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464460) (lf 5903633718300100444168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444022773874507946) (lf 7453340386469849055280) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10537312403) (lf 125354795368476) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 8634103164865969160278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 7305631306099873546252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 118760409858116) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 1130500272888872972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926440472734) (lf 828759098526138390) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935)) (node (node (lf 123708011454609) (lf 8265096210403906191418) (lf 123708011454609) (lf 123708011454609)) (node (lf 118211393167559) (lf 1130512369261789222) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526567) (lf 8781442900588476366880) (lf 131407143526567) (lf 131407143526567)) (lf 3547567))) (node (node (node (lf 112160656171140) (lf 7084369465202851627036) (lf 112160656171140) (lf 112160656171140)) (node (lf 131953275027600) (lf 8412679180088710447180) (lf 131953275027600) (lf 131953275027600)) (node (lf 1071978770998051014) (lf 7969741112153366380552) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856929871) (lf 972881985465417790) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159251) (lf 116560715481146) (lf 12282159251) (lf 12282159251)) (node (lf 11584825526706189451290) (lf 9150639026026098540640) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509781) (lf 104463000387596) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130791) (lf 122060286967896) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 1966192) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 1130514567077117972) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 8191210135125922136086) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244303)) (node (node (lf 3691307043) (lf 8265060184905422045248) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964745) (lf 1130511270421233712) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 127554087092256) (lf 66528037642343) (lf 66528037642343)) (lf 3473749))) (node (node (node (lf 3288473609) (lf 8265006121918684200988) (lf 3288473609) (lf 3288473609)) (node (lf 1515699) (lf 131955086458956) (lf 1515699) (lf 1515699)) (node (lf 102762974726248130400632852) (lf 1071957875511640072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913600174) (lf 999910180299456586) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14563860617) (lf 136352327729216) (lf 14563860617) (lf 14563860617)) (node (lf 11732417495893667069982) (lf 131956831289446) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16711885001) (lf 8560036929110215540756) (lf 16711885001) (lf 16711885001)) (lf 1153058410315186392)) (node (node (lf 6375858207) (lf 9150485880549023481910) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 1130525562327777302) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 7010510430214329516058) (lf 15504007331) (lf 15504007331)) (lf 3277083)) (node (node (lf 7046832137) (lf 9150666030031676768320) (lf 7046832137) (lf 7046832137)) (node (lf 1044953874296258756) (lf 1130514569895690302) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404901) (lf 107763280150566) (lf 132506789404901) (lf 132506789404901)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 286725) (lf 286725)) (node (lf 1342104577880973346) (lf 8265060189303468556360) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1663051) (lf 1130514570298343492) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 127554489745446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715081) (lf 7822320292945868685340) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 8855401042256591503444) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 107761266884616) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171752) (lf 15973417070) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14563844233) (lf 123158724870216) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372719) (lf 136355548954736) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558297154291384394) (lf 12349243412) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 2056427)) (node (node (lf 10671579287) (lf 8486457137089800208438) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 1130500273828397082) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 855785094605422618) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 117661166649416) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 16846225512) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 111062083518506) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 8634031075386093895708) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 126458065109076) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881943) (lf 5682272791614206427148) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 111063425695806) (lf 974931) (lf 974931))) (node (node (lf 3959644179) (lf 123159530176596) (lf 3959644179) (lf 3959644179)) (node (lf 1441187618913386528) (lf 16845438984) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 7305631311597431685142) (lf 15101304989) (lf 15101304989)) (lf 17248952545)) (node (node (lf 15100813471) (lf 7379562422871689527354) (lf 15100813471) (lf 15100813471)) (node (lf 56630687899719) (lf 1130514567882424352) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 6272640670563140157472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391803))) (node (node (node (lf 13490069641) (lf 112160655638556) (lf 13490069641) (lf 13490069641)) (node (lf 16040583343) (lf 9150666034429723279432) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 5903651732698609958920) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 108863462883376) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220741) (lf 128653330300956) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 128657222615126) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 91268860657676) (lf 1777753) (lf 1777753)) (node (lf 1126035161941164210) (lf 111063962566726) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 15944730714125) (lf 128658162139236) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 16845471756) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 882806692101259286) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 1466531) (lf 125356808634426) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 1130534359494672422) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 972878685319921696) (lf 135805189808295) (lf 135805189808295)) (lf 3211591))) (node (node (node (lf 1433745) (lf 7379535384781250838556) (lf 1433745) (lf 1433745)) (node (lf 3691405347) (lf 123158993305676) (lf 3691405347) (lf 3691405347)) (node (lf 712787) (lf 8781415865796572561416) (lf 712787) (lf 712787)) (node (lf 13503521126143666798638) (lf 909834889216999492) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118209782145171) (lf 128655343566906) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372998013082) (lf 8855473108646722584676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272279) (lf 82473304375316) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 8781695132953935151192) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489035404) (lf 8486340043499488362550) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412161093) (lf 1130491477466808342) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 122055857782806) (lf 1859683) (lf 1859683)) (lf 3195157)) (node (node (lf 100617059360931) (lf 116561118134336) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 1130525564072607792) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274569) (lf 882806693175001126) (lf 7047274569) (lf 7047274569)) (lf 3440987)))) (node (node (node (node (lf 1161964990027153412) (lf 3408241) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129204361715875) (lf 112163608428616) (lf 129204361715875) (lf 129204361715875)) (node (lf 7181262915) (lf 1130534361507938372) (lf 7181262915) (lf 7181262915)) (node (lf 136905372803273) (lf 828759099868315690) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 7822338307344378200092) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 8486511196778003169364) (lf 65425170161703) (lf 65425170161703)) (node (lf 990909030104334484) (lf 111059801817096) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419363561) (lf 1044957171689521246) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139169) (lf 136352864600136) (lf 14564139169) (lf 14564139169)) (node (lf 7084410014100092207262) (lf 138004682154094) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 794717) (lf 130851816718356) (lf 794717) (lf 794717)) (lf 761917)) (node (node (lf 14966579351) (lf 117659958689846) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1130512368456482842) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418583777348) (lf 972878684917268506) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3309863))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 8486529204579442917448) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939107644646129676) (lf 1130534363252768862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411962027) (lf 882806693846089776) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1243008891726479364) (lf 8412679153700431380508) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 131955623329876) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 7010456379322219577356) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 130854635290686) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 1736788) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 1130534357481406472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008927826794610844) (lf 828753600967917590) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162371)) (node (node (lf 15100813469) (lf 105565599039546) (lf 15100813469) (lf 15100813469)) (node (lf 12027736546106405347394) (lf 1130531060557086752) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108608643239) (lf 8191102054232423186464) (lf 128108608643239) (lf 128108608643239)) (lf 3277119))) (node (node (node (lf 9887797112474236461060) (lf 125354795368476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4362477585) (lf 8412670172889455689804) (lf 4362477585) (lf 4362477585)) (node (lf 7449862223) (lf 828750301493461000) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 127555160834096) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295474325) (lf 117659958689846) (lf 14295474325) (lf 14295474325)) (node (lf 2039993) (lf 8486529217773582450784) (lf 2039993) (lf 2039993)) (node (lf 53332287348809) (lf 96766418878476) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 130855172161606) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 128658296356966) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1130488178797658132) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323098144) (lf 972878684648833046) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3178765)) (node (node (lf 15235080355) (lf 131953878499386) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575865450695) (lf 1130511270018580522) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9076843046387410583718) (lf 7305766425083811184672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663))) (node (node (node (lf 1695919) (lf 8264979100320919928860) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 125358016593996) (lf 1466531) (lf 1466531)) (node (lf 14430134467) (lf 855785093397463048) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058063) (lf 1071964475802632260) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659209) (lf 112163071557696) (lf 10134659209) (lf 10134659209)) (node (lf 4362575901) (lf 9150639028225121796196) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 84672327663636) (lf 123709622493385) (lf 123709622493385)) (lf 1693419988264583272)) (node (node (lf 4228128799) (lf 7379562420672666271798) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 138001058545686) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 6125039693076896153626) (lf 6913024035) (lf 6913024035)) (lf 3211543)) (node (node (lf 126455515504802) (lf 117660629778496) (lf 126455515504802) (lf 126455515504802)) (node (lf 128107668906183) (lf 138001998348358) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738633) (lf 972878685722574886) (lf 66527500738633) (lf 66527500738633)) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 128654538793122) (lf 8634031099575349706824) (lf 128654538793122) (lf 128654538793122)) (node (lf 129206375243971) (lf 1130534361642156102) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117024664621465800) (lf 12349423658) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10134659219) (lf 8486421093999130017820) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 123159530176596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 127552476479496) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314353) (lf 107764890763326) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878685320429716) (lf 123158993305676) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864796144030826654) (lf 1130491476527284232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321749) (lf 828747003898052630) (lf 6510321749) (lf 6510321749)) (lf 2056413)) (node (node (lf 53330676293661) (lf 123157516910646) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 1130531060154433562) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 7305766421785276301338) (lf 15638241477) (lf 15638241477)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464516) (lf 76974940848136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234498218) (lf 972878686393663536) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10537312403) (lf 8634085118581622439964) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 6125039685380314759180) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 108864805060676) (lf 2023635) (lf 2023635))) (node (node (lf 102265185861787) (lf 131955757547606) (lf 102265185861787) (lf 102265185861787)) (node (lf 141300197695649) (lf 1130491476795719692) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025162959) (lf 93468555034646) (lf 123710025162959) (lf 123710025162959)) (lf 3252619)) (node (node (lf 12953329809) (lf 109963645616186) (lf 12953329809) (lf 12953329809)) (node (lf 113812943986883) (lf 138001058676774) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288199) (lf 828755800662294560) (lf 135805324288199) (lf 135805324288199)) (lf 3408193))) (node (node (node (lf 918820095555379332) (lf 136349911810076) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132504104607889) (lf 9150539935839179931724) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 828753600028393480) (lf 14966972615) (lf 14966972615)) (node (lf 15906676941) (lf 891817192172601406) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252047979033059346) (lf 105565599039546) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 34638576050203) (lf 8634112177562782056544) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 891813890684928012) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 8781650087062056714310) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506572230805) (lf 136355146301546) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 1130500273425743892) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 7305766419586253045782) (lf 123709890961569) (lf 123709890961569)) (lf 3293453)) (node (node (lf 1876101) (lf 9150485886046581620800) (lf 1876101) (lf 1876101)) (node (lf 57729259987013) (lf 1130525563669954602) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 108862389141536) (lf 62129454243941) (lf 62129454243941)) (lf 3375445))) (node (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 8855491109851092566092) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076869) (lf 972878683709308936) (lf 51133264076869) (lf 51133264076869)) (node (lf 1080995317913796814) (lf 1044943977549987910) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416458903) (lf 126456722931776) (lf 12416458903) (lf 12416458903)) (node (lf 35738356211743) (lf 9150639029324633423974) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904298930377) (lf 7305631310497920057364) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456473)) (node (node (lf 6375596059) (lf 7822320307239519846454) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 1130514567211335702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789603) (lf 87971265249306) (lf 15369789603) (lf 15369789603)) (lf 3162395)) (node (node (lf 3288653833) (lf 8855473088855513284672) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 138004682702958) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098345) (lf 7305766428382346068006) (lf 8121098345) (lf 8121098345)) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8265105225299742343240) (lf 1433647) (lf 1433647)) (node (lf 128656686547147) (lf 1130531063375659082) (lf 128656686547147) (lf 128656686547147)) (node (lf 59930565173291) (lf 1071957877793341482) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10403111059) (lf 112160655638556) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 125358553464916) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511405016791359471638) (lf 7010429357724455305228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153054011731837104) (lf 7969885257028256448574) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269787) (lf 131955086458956) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 138001058430984) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241820701) (lf 8559982887014198624278) (lf 6241820701) (lf 6241820701)) (lf 140754267504860)) (node (node (lf 10805829789) (lf 126456051843126) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172895966150788) (lf 1130500274231050272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 108861986488346) (lf 61029942616135) (lf 61029942616135)) (lf 3408183))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 126457259802696) (lf 12819226795) (lf 12819226795)) (node (lf 8707854107422429315212) (lf 6124994647185017716744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 104465416306736) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 8634112140179386712092) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 8855464093750886432854) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 87970325725196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 122058944790596) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 126458870415456) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119008) (lf 138001058463756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123160269340830) (lf 96767089967126) (lf 123160269340830) (lf 123160269340830)) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 116560715481146) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 1130514568285077542) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 855785095008075808) (lf 127008828350631) (lf 127008828350631)) (lf 3178821))) (node (node (node (lf 385055) (lf 8264961085922410414108) (lf 385055) (lf 385055)) (node (lf 1080969475564880016) (lf 8412724216084984234060) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (node (lf 62129856929839) (lf 999903583229689918) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429642899) (lf 117660227125306) (lf 14429642899) (lf 14429642899)) (node (lf 105015911276699) (lf 128657893703776) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 108861046964236) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712130775) (lf 127557845188696) (lf 16712130775) (lf 16712130775))) (node (node (lf 720662262378037388) (lf 2031736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 16845537300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191840) (lf 8560145016600784257046) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260687)) (node (node (lf 3691372583) (lf 9150503900445091135552) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 1130512369932877872) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 130852622024736) (lf 62129454243913) (lf 62129454243913)) (lf 3490133))) (node (node (node (lf 3288604689) (lf 8633941003393546321948) (lf 3288604689) (lf 3288604689)) (node (lf 1466517) (lf 136353133035596) (lf 1466517) (lf 1466517)) (node (lf 102762974726246480931749908) (lf 7231979435594699227144) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317645164718) (lf 1044946176573243466) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14564139159) (lf 1572928) (lf 14564139159) (lf 14564139159)) (node (lf 11732412989545260630046) (lf 136354877866086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9150593986187843240136) (lf 6494019607249497178132) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 1153058410315186360)) (node (node (lf 10805829787) (lf 109963377180726) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 1130534358420930582) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 91269800181786) (lf 15772442819) (lf 15772442819)) (lf 3293467)) (node (node (lf 162734700625958) (lf 131954281152576) (lf 162734700625958) (lf 162734700625958)) (node (lf 972888033719779464) (lf 16845881406) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835916005) (lf 108862791794726) (lf 136904835916005) (lf 136904835916005)) (lf 3506533))))) (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 1342130966160039970) (lf 8633995070778330677320) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 58829040083011) (lf 16845930564) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905372803301) (lf 8560262118987189125158) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456905) (lf 8633977032190565351452) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680279) (lf 9150548947436481200212) (lf 34638307680279) (lf 34638307680279)) (node (lf 990910679573217476) (lf 7969876220142187741192) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312605488510992432) (lf 999917876880851032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14564139157) (lf 125357748158536) (lf 14564139157) (lf 14564139157)) (node (lf 106115691372703) (lf 137999045009434) (lf 106115691372703) (lf 106115691372703)) (node (lf 1558297154291384346) (lf 104463537258516) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 2056379)) (node (node (lf 12819095707) (lf 8855392018564662329398) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 138001058578458) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604257418583777378) (lf 882806692369694746) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 8634085142770878251080) (lf 3154468903) (lf 3154468903)) (node (lf 59928551710733) (lf 16846274670) (lf 59928551710733) (lf 59928551710733)) (node (lf 13355938164705535475786) (lf 118758665027626) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7748434236364146507923) (lf 8855392004271011168284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9150639019429028773972) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 828744804203675660) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 118760007204926) (lf 974899) (lf 974899))) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691389105) (lf 1130522262853320712) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 87970996813846) (lf 14832804045) (lf 14832804045)) (lf 17248952513)) (node (node (lf 123708011454623) (lf 7896071256936496496698) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687883331) (lf 16845635616) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214755541699262988326) (lf 828753601639006240) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440955))) (node (node (node (lf 109960827576452) (lf 116558702215196) (lf 109960827576452) (lf 109960827576452)) (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 6125012661583527231496) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 8781541988576371720240) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295408773) (lf 131951865233436) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 9150666042126304673878) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 6494019602851450667020) (lf 53332287348821) (lf 53332287348821)) (node (lf 991349) (lf 118760544075846) (lf 991349) (lf 991349))) (node (node (lf 33537051025429) (lf 131956697071716) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033730115) (lf 1130525561656688652) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 891813891356016662) (lf 53332690018337) (lf 53332690018337)) (lf 3211529)) (node (node (lf 1859747) (lf 8634112156672061128762) (lf 1859747) (lf 1859747)) (node (lf 963883583378350274) (lf 1130500274902138922) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 9076870068535266394310) (lf 999900283084193824) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975))) (node (node (node (lf 1695889) (lf 7527109337371195686940) (lf 1695889) (lf 1695889)) (node (lf 3691405331) (lf 8634103159368411021388) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 828759097586614280) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 13154844740) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 118209782210711) (lf 131953878499386) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126002723126591642) (lf 9150621013826612281444) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043081) (lf 828747003763834900) (lf 136903762043081) (lf 136903762043081)) (node (lf 1117028512710705334) (lf 8781695136252470034526) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302559) (lf 8633913996089433210934) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1130494776001740822) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 127553416003606) (lf 6913040483) (lf 6913040483)) (lf 3227925)) (node (node (lf 127005875298467) (lf 8265105220901695832128) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502125765) (lf 1130531061630828592) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 891813892429758502) (lf 66528037642341) (lf 66528037642341)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 7896161336625625464904) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328513094859710530) (lf 1130514570432561222) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1117024664621465828) (lf 7010555475006696325162) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1543675923) (lf 7896125283639350624284) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161687) (lf 8634085149367948017748) (lf 65425170161687) (lf 65425170161687)) (node (lf 990910679573102740) (lf 7969903241739952013320) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192074417) (lf 1071978769453793374) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139145) (lf 1638472) (lf 14564139145) (lf 14564139145)) (node (lf 864796144299327662) (lf 1130484879457419272) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 761941) (lf 8560262109091584475156) (lf 761941) (lf 761941)) (lf 1711431637323710524)) (node (node (lf 14966841503) (lf 8412724203990356328502) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 1130514567479771162) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241507) (lf 999900282681540634) (lf 15638241507) (lf 15638241507)) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 8634103157169387765832) (lf 7449468967) (lf 7449468967)) (node (lf 12249124504285601103884) (lf 1130534363923857512) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407411765419) (lf 891813893100847152) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182981046450943836164) (lf 9150548916650155622428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 136353669906516) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 7305604284502109274124) (lf 118211661586583) (lf 118211661586583)) (node (lf 13651122103079349665842) (lf 8191327250706466537534) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (node (lf 141300197744801) (lf 1130484879725854732) (lf 141300197744801) (lf 141300197744801)) (node (lf 1826911) (lf 91269531746326) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 106113677893777) (lf 8486403096093294919738) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736550504451858498) (lf 1130534359092019232) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 135805726957799) (lf 8560036935707285307424) (lf 135805726957799) (lf 135805726957799)) (lf 3309887))) (node (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583834161) (lf 8486457149184428113996) (lf 7583834161) (lf 7583834161)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (node (lf 15906726093) (lf 8560262124484747264048) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8634103170363527299168) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 8781442889593360089100) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 8191327255104513048646) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1130491477332590612) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 999900282413105174) (lf 123710025212121) (lf 123710025212121)) (lf 3195149)) (node (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442498) (lf 1130512369530224682) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 104464342564896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244363))) (node (node (node (lf 113261375897744) (lf 8412553052910864777244) (lf 113261375897744) (lf 113261375897744)) (node (lf 1466515) (lf 8855473095452583051340) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 891813890416492552) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 13289062470) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416376981) (lf 116561118134336) (lf 12416376981) (lf 12416376981)) (node (lf 1423172670715281436) (lf 9150666049822886068324) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 15101272277) (lf 7969687075554907602964) (lf 15101272277) (lf 15101272277)) (lf 1693419988264583256)) (node (node (lf 6375612447) (lf 7527136373262611120182) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1130507970141470742) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 828750302701420570) (lf 15504023779) (lf 15504023779)) (lf 3227927)) (node (node (lf 126456052375714) (lf 9150593972437638709312) (lf 126456052375714) (lf 126456052375714)) (node (lf 119310502125705) (lf 138002266783818) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032805) (lf 999900283486847014) (lf 8121032805) (lf 8121032805)) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 128655344124075) (lf 8855392028460266979400) (lf 128655344124075) (lf 128655344124075)) (node (lf 129206509461699) (lf 16845979722) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621449416) (lf 972878685991010346) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10403094675) (lf 8633995046589074866204) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 8486529211176512684116) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 8560262102494514708488) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 7969876249829001691198) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 972878684649324680) (lf 125358016593996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 860289795624386718) (lf 1130494775062216712) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321741) (lf 7010456384819777716246) (lf 6510321741) (lf 6510321741)) (lf 2105581)) (node (node (lf 10625612834976808796176) (lf 8855464076158700388406) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7822338331541218279556) (lf 1130534358689366042) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 104463939911706) (lf 15906676933) (lf 15906676933)) (lf 3260715))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 12819243183) (lf 8634112164368642523208) (lf 12819243183) (lf 12819243183)) (node (lf 990904631520952460) (lf 7305577260705321746440) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 1044936280431722544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220755) (lf 8855446047466539712540) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 9150593984532266614870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 828750301761896460) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 7969885260326791331908) (lf 2023603) (lf 2023603))) (node (node (lf 102265051635858) (lf 136353804124246) (lf 102265051635858) (lf 102265051635858)) (node (lf 141300197630113) (lf 1130494775330652172) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162911) (lf 8560054944608236683286) (lf 123710025162911) (lf 123710025162911)) (lf 3260675)) (node (node (lf 15100813457) (lf 8265060181606887161914) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 1130507971215212582) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805324288167) (lf 8781415878990712094752) (lf 135805324288167) (lf 135805324288167)) (lf 3440961))) (node (node (node (lf 112159850864772) (lf 1277980) (lf 112159850864772) (lf 112159850864772)) (node (lf 105564995960976) (lf 116561923440716) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040714439) (lf 7453232278088559411208) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 909831590682116158) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 109963645616186) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11584834534455804051498) (lf 8855473106447699329120) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865737) (lf 12349177868) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 122059347443786) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 1917034) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 1130507970007253012) (lf 15235342531) (lf 15235342531)) (node (lf 141302345441441) (lf 104463671476246) (lf 141302345441441) (lf 141302345441441)) (lf 3162383)) (node (node (lf 15302148228) (lf 109964048269376) (lf 15302148228) (lf 15302148228)) (node (lf 40136939708425) (lf 1130534359763107882) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 118757993938976) (lf 66527500755045) (lf 66527500755045)) (lf 3391829))) (node (node (node (lf 3288473613) (lf 7527136358968959959068) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9150639015030982262860) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 999900281473581064) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1071965575314260038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563942551) (lf 128655746220096) (lf 14563942551) (lf 14563942551)) (node (lf 96111964126363120197550110) (lf 128658296356966) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101272265) (lf 87970862596116) (lf 15101272265) (lf 15101272265)) (lf 136905775325369)) (node (node (lf 4228112407) (lf 7896107283534492270646) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 16845553686) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 7969714100451206758426) (lf 15772475619) (lf 15772475619)) (lf 3195163)) (node (node (lf 7046832167) (lf 126456722931776) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 1130511271360757822) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 8560145025396877279270) (lf 7584161865) (lf 7584161865)) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 8412679177889687191624) (lf 3288719403) (lf 3288719403)) (node (lf 128656552321218) (lf 1130534361910591562) (lf 128656552321218) (lf 128656552321218)) (node (lf 59930564976683) (lf 8781505956480817807402) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 12013723795) (lf 8265096193911231774748) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8634112170965712289876) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 7305577262904345001996) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153054011731804336) (lf 8191246185913173721150) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1946378259) (lf 136353133035596) (lf 1946378259) (lf 1946378259)) (node (lf 35738221944865) (lf 1130507969201946632) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241755165) (lf 6125039690877872898070) (lf 6241755165) (lf 6241755165)) (lf 17249018097)) (node (node (lf 106113677910173) (lf 128655075131446) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167501956) (lf 138001058627616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 118757591285786) (lf 61029942616103) (lf 61029942616103)) (lf 3424567))) (node (node (node (lf 4899086345) (lf 102265050841116) (lf 4899086345) (lf 4899086345)) (node (lf 16040452267) (lf 8855491107652069310536) (lf 16040452267) (lf 16040452267)) (node (lf 1062970472097415308) (lf 828744803935240200) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194667) (lf 8191210149419573297200) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295408787) (lf 8855473069064303984668) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 125358687682646) (lf 1515703) (lf 1515703)) (node (lf 9076770979996205891734) (lf 7969714092754625363980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 127556503011396) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 128657893703776) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231053472) (lf 1130507969470382092) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123160269275294) (lf 8560081966206000955414) (lf 123160269275294) (lf 123160269275294)) (lf 3482023)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 16845684774) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 882806692772347936) (lf 135805726941383) (lf 135805726941383)) (lf 3195205))) (node (node (node (lf 647215) (lf 8486322014807327686684) (lf 647215) (lf 647215)) (node (lf 1080969475564880016) (lf 8634085144969901506636) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5839167571) (lf 8781397851398063046664) (lf 5839167571) (lf 5839167571)) (node (lf 61030076833871) (lf 1044939579503476798) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12282224791) (lf 123157785346106) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 9150666047623862812768) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 118756651761676) (lf 14564384981) (lf 14564384981)) (node (lf 16712130743) (lf 130856380121176) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489084564) (lf 7084387493895012302902) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 1130525562193559572) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 107762206408726) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293455)) (node (node (lf 6912663591) (lf 112163071557696) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745221) (lf 1130514568956166192) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 828755801064947750) (lf 7584161895) (lf 7584161895)) (lf 3359063))) (node (node (node (lf 9731940489) (lf 9150449837458353291292) (lf 9731940489) (lf 9731940489)) (node (lf 1515669) (lf 8265105231896812109908) (lf 1515669) (lf 1515669)) (node (lf 102762974726248130400518164) (lf 7305766411889671651336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1076488969238724782) (lf 14497022040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805747849) (lf 112163608428616) (lf 10805747849) (lf 10805747849)) (node (lf 106115691405495) (lf 9150666053121420951658) (lf 106115691405495) (lf 106115691405495)) (node (lf 6376103963) (lf 8781415872393642328084) (lf 6376103963) (lf 6376103963)) (lf 1153058410315055288)) (node (node (lf 10805829783) (lf 8855355989767643299894) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 1130491477735243802) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 93468823470106) (lf 15772442787) (lf 15772442787)) (lf 3178785)) (node (node (lf 162734700544008) (lf 136352327729216) (lf 162734700544008) (lf 162734700544008)) (node (lf 1044945627757707400) (lf 1130525565012131902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608659657) (lf 8191246172719034187814) (lf 128108608659657) (lf 128108608659657)) (lf 3359079))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 1342130966965370923) (lf 8855355999663247949896) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7181279307) (lf 1130522266879852612) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 8560289140584953397286) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879587985) (lf 9150485866255372320796) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 117661971955796) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217428) (lf 108860778528776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1657386792527921200) (lf 1044953873154637912) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12416458889) (lf 128656283091016) (lf 12416458889) (lf 12416458889)) (node (lf 105015911309487) (lf 138001460928574) (lf 105015911309487) (lf 105015911309487)) (node (lf 1558296054108602394) (lf 108861583835156) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 893021)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 1130507970409906202) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604255219359170628) (lf 891813891624452122) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 9150593976835685220424) (lf 4228243499) (lf 4228243499)) (node (lf 12249124504285601153092) (lf 1130534362850115672) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13355929156955920744490) (lf 8781623050071129653290) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 128657088397396) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 6125012663782550487052) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 122058542137406) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 128657088397396) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389089) (lf 1130525561388253192) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832803997) (lf 8191075027137100775446) (lf 14832803997) (lf 14832803997)) (lf 17248821441)) (node (node (lf 10805813393) (lf 8633941019886220738618) (lf 10805813393) (lf 10805813393)) (node (lf 56630687948871) (lf 1130522264463933472) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777123) (lf 7305658338692754096160) (lf 131407277777123) (lf 131407277777123)) (lf 3309885))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 118759067680816) (lf 7315693645) (lf 7315693645))) (node (node (lf 1745045) (lf 102266795671606) (lf 1745045) (lf 1745045)) (node (lf 1581241) (lf 131955757547606) (lf 1581241) (lf 1581241)) (node (lf 48934106603593) (lf 8781415867995595816972) (lf 48934106603593) (lf 48934106603593)) (node (lf 958565) (lf 122059079008326) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 136354743648356) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1130534357749841932) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348696) (lf 909828289865531414) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278210) (lf 138001058709546) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266394278) (lf 1044936279357980704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743))) (node (node (node (lf 1433759) (lf 7822257242551085383708) (lf 1433759) (lf 1433759)) (node (lf 1499315) (lf 8855464088253328293964) (lf 1499315) (lf 1499315)) (node (lf 14295916739) (lf 7305703361494888349704) (lf 14295916739) (lf 14295916739)) (node (lf 132507192090831) (lf 972885284000301124) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 963870386419851410) (lf 1523770) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575931) (lf 126459138850916) (lf 4362575931) (lf 4362575931)) (node (lf 14564384969) (lf 7010456383720266088468) (lf 14564384969) (lf 14564384969)) (lf 2039929)) (node (node (lf 2214846491) (lf 8855274924974350483510) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1130496975025029142) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 130851950936086) (lf 7181475939) (lf 7181475939)) (lf 3277077)) (node (node (lf 127005875364007) (lf 8855401031261475225664) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 1130534360165761072) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227529) (lf 909828290939273254) (lf 62129454227529) (lf 62129454227529)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 8265096218100487585864) (lf 129205167022243) (lf 129205167022243)) (node (lf 113813212455107) (lf 16845946950) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080992019110461640) (lf 7305703380186586021930) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812111379) (lf 8265060165114212745244) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8855446078252865290324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 118756383326216) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1071984267011932264) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 828750302433935496) (lf 116561923440716) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864796144299327646) (lf 1130485978969063432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 761933) (lf 5903651740395191353366) (lf 761933) (lf 761933)) (lf 2105595)) (node (node (lf 8191210140627843104918) (lf 8486511180285328752694) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 16845586458) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 1044936278955327514) (lf 15369789637) (lf 15369789637)) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 8855464086054305038408) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 6124949611188743929864) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 909828291610361904) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1243039678052057092) (lf 8412724189696705167388) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 8412724221582542372950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 84671790792716) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 8560262132181328658494) (lf 2056439) (lf 2056439))) (node (node (lf 837756402579759250) (lf 125358687682646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288670369) (lf 1130485979237498892) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510338135) (lf 8560036930209727168534) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 123705863938193) (lf 8633977048683239768122) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854519879) (lf 1130496976098770982) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407277777095) (lf 8781397864592202580000) (lf 131407277777095) (lf 131407277777095)) (lf 3350935))) (node (node (node (lf 112710479093893) (lf 128653330300956) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703057) (lf 8634031101774372962380) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 87970057289736) (lf 14966972619) (lf 14966972619)) (node (lf 16175177957) (lf 8781623053369664536624) (lf 16175177957) (lf 16175177957))) (node (node (lf 1252030385236402194) (lf 128655075131446) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1531963) (lf 8855464099248444571744) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 855785093665898508) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 8560262136579375169606) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682651) (lf 1884262) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 1130494775867523092) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 1044936278686892054) (lf 123710025212065) (lf 123710025212065)) (lf 3244301)) (node (node (lf 15235113123) (lf 7822320312737077985344) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1130514568553513002) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 107762877497376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391821))) (node (node (node (lf 1187857) (lf 8633913981795782049820) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 9150621000632472748108) (lf 12550856883) (lf 12550856883)) (node (lf 963886882651390098) (lf 909828288926007304) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 131407411994831) (lf 972886383511928902) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563860629) (lf 123158187999296) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 828750302298767380) (lf 14564368585) (lf 14564368585)) (lf 1693419988130267224)) (node (node (lf 2080595991) (lf 7896071254737473241142) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 1130511268676403222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 7010483408616565243930) (lf 15772459235) (lf 15772459235)) (lf 3277079)) (node (node (lf 126456052433063) (lf 123158187999296) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147913) (lf 2056376) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258185) (lf 1044936279760633894) (lf 7047258185) (lf 7047258185)) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 128655344099490) (lf 9150539933640156676168) (lf 128655344099490) (lf 128655344099490)) (node (lf 113263389532354) (lf 1130522267282505802) (lf 113263389532354) (lf 113263389532354)) (node (lf 1925227) (lf 999900283755282474) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 8855355975473992138780) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 8634103163766457532500) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 8781623031379431981064) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 8781532989073698357310) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878685320429704) (lf 126457528238156) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1581121) (lf 1130496974085505032) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 84672461881366) (lf 6510321693) (lf 6510321693)) (lf 2105565)) (node (node (lf 10625756950164884652048) (lf 125356540198966) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412634141899923931268) (lf 1130494776672829472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070778040516) (lf 8191210137324945391642) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 8855473093253559795784) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 5682272789415183171592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224435015574619766954) (lf 1071957878195994672) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14295408787) (lf 123155772080156) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 7010483400919983849484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 8560181070686570725444) (lf 2056419) (lf 2056419))) (node (node (lf 102265185853586) (lf 1753174) (lf 102265185853586) (lf 102265185853586)) (node (lf 869299194036617376) (lf 1130496974353940492) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123160269340878) (lf 8781415873493153955862) (lf 123160269340878) (lf 123160269340878)) (lf 3285391)) (node (node (lf 15101075617) (lf 112162668904506) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 1130511269750145062) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 7305703374689027883040) (lf 128108608413863) (lf 128108608413863)) (lf 3522881))) (node (node (node (lf 112160656195725) (lf 6863008536317934354460) (lf 112160656195725) (lf 112160656195725)) (node (lf 131954281685166) (lf 8265105227498765598796) (lf 131954281685166) (lf 131954281685166)) (node (lf 16040845519) (lf 91268592222216) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 12752191550) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10256777044239291965458) (lf 112162668904506) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11584834534455804051482) (lf 126458870415456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769417) (lf 1071957875780075532) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986667575) (lf 130855440597066) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223348365) (lf 136355548954736) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1130512368053829652) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942040) (lf 7969849206241004863510) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211535)) (node (node (lf 1368103) (lf 7822338327135587500096) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1130507971886301232) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 122056528871456) (lf 7047274597) (lf 7047274597)) (lf 3424597))) (node (node (node (lf 2214731785) (lf 7896071240443822080028) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 128656551526476) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 1044936277747367944) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8855513644349823500462) (lf 13557497930) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416376969) (lf 131954281152576) (lf 12416376969) (lf 12416376969)) (node (lf 11732417495893935505438) (lf 9150666050922397696102) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16711950553) (lf 7969714097152671875092) (lf 16711950553) (lf 16711950553)) (lf 136904835801273)) (node (node (lf 6375596055) (lf 8633977046484216512566) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 1130522263792844822) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 8191075029336124031002) (lf 15504007363) (lf 15504007363)) (lf 3244315)) (node (node (lf 7046750217) (lf 128655746220096) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906121) (lf 1130512370872401982) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 8781505954281794551846) (lf 8121032777) (lf 8121032777)) (lf 3424613)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 8634040106774604464200) (lf 3288719399) (lf 3288719399)) (node (lf 128656686538946) (lf 16846094424) (lf 128656686538946) (lf 128656686538946)) (node (lf 61030076801067) (lf 108863060230186) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8855473099850629562452) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 81373255860236) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011597586608) (lf 8560181067388035842110) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3959660571) (lf 1671244) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047702576) (lf 1130512367248523272) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 828750302432985110) (lf 15101305045) (lf 15101305045)) (lf 17249018081)) (node (node (lf 123705863954589) (lf 131953610063926) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1130507970812559392) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 127553684439066) (lf 57731273252903) (lf 57731273252903)) (lf 3522871))) (node (node (node (lf 1188989885118226436) (lf 105563585773596) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12819226791) (lf 9150639012831959007304) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 107763951239216) (lf 7315742821) (lf 7315742821))) (node (node (lf 1286293) (lf 126454307012636) (lf 1286293) (lf 1286293)) (node (lf 16711622839) (lf 8855473100950141190230) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 828753600296828940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 130855037943876) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 131956428636256) (lf 33537319477275) (lf 33537319477275)) (node (lf 1153027619828400288) (lf 1130512367516958732) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1008928926440472734) (lf 8781442895090918227990) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3514795)) (node (node (lf 1368227) (lf 8412724206189379584058) (lf 1368227) (lf 1368227)) (node (lf 118211393151171) (lf 1130522264866586662) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941351) (lf 891813892027105312) (lf 135805726941351) (lf 135805726941351)) (lf 3227973))) (node (node (node (lf 1216014783430770704) (lf 8855256896282189807644) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 131954281685136) (lf 8855446073854818779212) (lf 131954281685136) (lf 131954281685136)) (node (lf 696403) (lf 828755799051681800) (lf 696403) (lf 696403)) (node (lf 61030076833839) (lf 1071961177267748926) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429708439) (lf 125356808634426) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078634) (lf 131956428636256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622509769) (lf 127552744914956) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 127558247841886) (lf 16577781975) (lf 16577781975))) (node (node (lf 990879889489084556) (lf 7379535399074901999670) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336097181763) (lf 1130534358286712852) (lf 42336097181763) (lf 42336097181763)) (node (lf 1153045214564909216) (lf 108861718052886) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326223)) (node (node (lf 30239724199971) (lf 8265096213702441074752) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 16845766704) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 828759099599880230) (lf 66527500755017) (lf 66527500755017)) (lf 3359067))) (node (node (node (lf 10805715085) (lf 105563585773596) (lf 10805715085) (lf 10805715085)) (node (lf 12349489300) (lf 8412679184486756958292) (lf 12349489300) (lf 12349489300)) (node (lf 119311307530437) (lf 104462731952136) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 14899675230) (lf 1974385) (lf 1974385))) (node (node (lf 14563942549) (lf 116561655005256) (lf 14563942549) (lf 14563942549)) (node (lf 106115691405487) (lf 131957099724906) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376022043) (lf 96766955749396) (lf 6376022043) (lf 6376022043)) (lf 1121531562716496056)) (node (node (lf 12819112095) (lf 112162400469046) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 1130494776270176282) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 7010555466210603302938) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 162734700625928) (lf 7822338331533634011208) (lf 162734700625928) (lf 162734700625928)) (node (lf 1044953874296258696) (lf 1130531062570352702) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803303) (lf 8560181054193896308774) (lf 136905372803303) (lf 136905372803303)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p32996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421e36886eb051e07d418f508582f606a4099481d903e20723aec75d00bd420e053827e8fab20bc3ea5081817e09fa83fc27f16962e1283ec2c7067541e618b90791e4141ee3818705134e41e6381903705e227da83bd03f17f141d65fc8445180141c6381870520e141ce0c28314a0e3085c10a801300ce3eb2837c095026d41b62ea8f06a0d7055c19f4fc783063f1a0a8c70502a12d56382801d003e2cf45aa8151812a054409a415780fe055a3b1c76310521d12834cb810c422e327d7c06101063eba29dc53b1621419e7e88beea0cb1c3c388870308ae1a7c33c506388ae14f2830c07d204d2d2e04a8fd2966301847df4b2da0c22d2c596813b16612d2e0a3813d169541865a68b7d02862cca82fc705059a0b141864b0d84fa2c3282ecba302d22dca81cd03916c2059c5b1505b819e02440468b4a9fa31c1415e8fd0a0b31124222903f1829415e3818bcf1eae2f3282ac70520a71c0c10a5051837a16840f0504f819e2d9a3a3c8170e8d411e03d9047172d41368028bbca09706ac29e504980be402c06b504780f2041c58a5045891e125c2a08bc0a0870d2c21e504180d20c5281fc703207b3d5c607503b80f601e4589503982d205bc5be50378e0626727ecc7050d761abc0bf8fd9056a0c5281acbbb0b423032819c70316fe2e342d08f5717153c36356870d1e1a2042818cc0f202e30827e4c5850d5a3f243f9502f80620142816d025204d1e163c288290f2540ae0d8833ea02f114c80b502980660152813c02700a1409638980f101d60572811c713004e00a40b0475f888a112460647398f96017c39c875e8e671ccc810c75900bd407e02f83ab0eb2205c3e2501d889e150280dc347092e0ec280ccff51735405e2588540a02b1c0c222844917ba3d5c5ed50139eae3042808c0910e6d0a5e11f82971f65401611f81bf200a2fba807d00b00bd1cde39b805ea01b205c3b6500b8eda205c3ac47378e6e1d6a804c62116e5055e0ab8fbea00f209c3b44fc180be3f043a15005852e07a2801c8070ef140062cc83b09fff0c5c0ca4ffd8e0a0c9414b830c8e6f1cdc3b780ce9ff70c5c140830c9ff305bc0674ff7847e0ad27fac14d1fbd3fce07e827e9fe320a43ba4fef838208627f6c8270f813fae0bf8705046a3fa619483109fcf1df40cb472d81221cb27f2c07b1fc53ebe38787051f5d3f8e0ca805f1fc33f043be4fdf8e0a04ca7eec70f0e0a0c3418a8235067d3f6e03082549fb31c140bf832706213f5e048805f0e5b1d543ac872d0e661df43b68fd5832e14bc0684fd3830a3eb27e8c2c706193f3e0ca80ab0efe3f3641487629f973f2c1638bf29f971c1418682bd17e53f2641c8810900720bc4014fc78e0a3f0a7e2c74f0e661d940554fc3813604da7e0c8270ea93efe01780509f7b1c0c22384431f77304c7ab8c1c9f731c147dbc06100c60c527dac23f1f6706fc0f44fb1847e20360df81ea8e7b1cf44064faf80c6021419f83109f5b1c1409b430f88a61502186c30f00ce0c323cfc7050e06090c33e874180d20c420e5c7410f3d07260e481cb0d851cfe39f88229f57038415a4fa9809a10f27d3c6cd0bbe1ba27bfcf7f0f411cee40e873b0f6a0c7a24cc6d3074612627d2c26704fd3e8e36e82bf0df93e8636e872105861bf27bec71d1ef93e7e7a180188fdb1524364845d0fda1f5c23c4f9d849a25127cdc1c1006207527ccc0bf1f251e6641c87989f2f01ac29f4f95831a0c4a7c9c2691f230b2c13f4f8f88ca13747c6c5271f1703042434f8984d2031c13f46ed8d8a1bb27c3c6db09d23e163908f8385921bf23ebc81f0fad3e063e987df90721f7a7bfc83910313df62ff86f89ef7021c12a4f798c161be23eec8390fb93dde38282e105c609d41094f7584a609440364f73839e08f41094f718d6e3c3a7b7c23b04213db638688310e761fdc2c24f6b8472084a7b4c5471ecf207440f87ec9ecb165c38c84849ec71b24263845d08ed3d86006801507293d7e0e181c105c93d7617082e51eb707047acc23b042512fe1a884be9eaf11341a8841e9ea73d4c6474f558e3e1c027a9cc9307ae321a172c70505c93d46032853c9e9f1f1c7a6c8070edd3d2e2268f49878e3d1e2d485b30d853d16363858b0e1a1fdc40f88309e87070c0e286c29e8311341e24f3f889e107a79ec6db0a6d3cee37c86d90db60f3279cc6950d3e08dc79bc45700d93cd604c846e9e67148421c4f318d621af425d4f2f830214e2796c7210e013cae36c86fe9e530d341a7827b0d853c9e290843c9e4b13cc3804f2380ce06ea790c7030e0a272278fc6150c1e1b6437e870f0d853c7604280449e370fd40224f19846e19ea25fc44d082d12e625f86b309713c5e38787130ac114ee5908501164d14de29d80690a6d3c56235846d1e213c4e386831f105a20bc3d94f1183a6074400c4f0f8a521c6a786c83910553c2e11e82149e13071c1084f078d8a1bac2c28f0590361fd641787f49e07148438d4f018d821acc0c1818505653bfe28784070a0d3bf636080c904fd3bee28585049df31c7c1628ef789ee1bf277ac0a302613bce12081e895673bcc54784c915653bce26684d315053bc636285f709ae1bba777c6c50da21bb2776c2eb11ed3bae233846900310b5613082f105ce0b52774c50b0a5e118c2814ee783ba07ea374c6c50dd1) (ReplayFast.packedGroup 6 0x410e0688197091e150c29b4c29862e1c145c98281061a01dc0c8840502ca1c4c5bf8bb501220bc45d98c290272057409280c1020a1ddc3ba89bb177e205c414876d0efe03442628196985310145bf81910e261c3c38288730276064c5a789c1020a15825c9c317177a1d36202806900c2019c38987110e061d340f98c2917062d2c85f81f704ba2e4c3468b95208641a2614c16503e601dc85c876f100e1d6c3c487b116a91d3603b816500ce1d3485c876f100e1d6c3c481f321362d560b2806900ce1c0c86981bd044a017c0f090150b3219f45f34b3380ce426a3a6c40500ce07cc84d8b82880b101403480670e0643fc87a874d21262f423a6d0bb21f230a40c281650e9a00045aa80cf044e403a3a6d0bb21fe43e4614818502ca01a403387030e0a1d3409a8013002a022c20f80cf0ede201c3ad87c700be089c11481eb17f230042cc85c120362fda3a6c17b007642a486b81852152439c09c90ff02ca017c3a68b32a1cf089c10e8bd6a15343fc0c28165215242ec599805f044e2fea599d0f9185205ec0b287590eb6205c403876d019e02348738b32a2030af41594b33966605445a650bb82f643a2854c17b030a1c4c387804702c642a413e833a8e9b01c487f90f9185206140b28069009242ec3a7874d079e205c414876d0eae035402f848f092e089c1148bf7180217041e550ff830e308287ec06900ce1c0c2208445182230ac87dc5c10cf943e68788404a1ef3fbc5d74405880a2ef287ac44b088e3ef433e85c1181d40061178bd483e301a4033870317f23d5c20f8bf7002e0d0424b900103e143ce24b89bca1e30a04871c0671f65437e1ea83aa9fff16640f54c299f8e2dd25d5c06900ce1c0c2d8867c880b046c5a5817b030e06147e381650e0a2eac5b18b6d16f201dc11590df18523ffc02f8b2f0eaa1d5c00e882710521d2c39790bf16ce06f4202813502720122614cfc7175607cc5b44bab82f600ec5d58c2921af01dc81d8b9a98532eac86b811b169605ec0c3816500d2019c0f98be31736434c614865ca1bb112c7de4c29900e439a5d5c11b169606140fb90dd1756438c5ff4bab80ce018486e825d02f607dc87490d702362d2c0c3816500d243b432e88071756426c8784bab82f6061c5d590e718561a346144bab97561a345d650f182f643a408d8b4b00ce01a40b2818721ae43b432e8807037a1c4c38887030c4243c48218c18a1e308ac86b817b02ca1c0c225805f0eb2205c3c381e10b42439c877cba31eae2e82873c7830ede059438280cf01aa022c29781350272065a86ec17b21d20c5c86e90e721db42fc5e850eba17e2e62874c0771749439e11590d702362d2c0c3816500d2019c32e88070f560be286ed0d702362d2c0bd8187030a059403480670e0a2e7c03b90bf17921974403876f0f06033c0ca808b21b9435e0c290d721cb0a245fd4fe180be3f840cc50e3a17e2f24034806100ce1c4c388870304ba426c3468c010c422fe4821c41b2086107a86bc1851f8e438c0f990d6a1c73f1c7ff8b2f003a061c5bc90df030a2db4115817b16c601dc0b2806700be1d5c414872f0eaa209c3be874b02362d2c030870503b2101409a8139032a438618b8254880b3f1c0bd8b6300d21c0c00a808b012a107c0058b4916e610140a3804a9fff3f1c0c38b7921be06145b6822b02f62d8c03b816500be1d54413877d1ffe425a86fc7030886111c5b98f5716e1437609c8134a1b7110c02f50d98886111c83b50d797ae0a245b44fff827205ec7e3816516c63ffc3d8465d844a06f4381875b0f12017c0f085990cba19f47de8c2aa0e71c1411a9072a1ab41e44d347978fd21e5a869c7030e0a3fbc5e2429985321e92868c2370cf9433e8678b94a17f070485f50cf85a62f523e5c41f17b91efe40b87be8f5f1ebc3e550cd8d1a19e2865c2370d29416e382905b019e022c09a50c982ca3f7c81c50c7978a0b4c5eb50c58f6a0c8a861c3791e21430609c813d1677425c59d50bf8e061c1485350bd85a6049285dc071009200fc3a3874ea173024406750b785a6080a85ac50b08c614bc28250b38a5e2b42858c705030a08d418850af83f642b63c78820a15719ac38787110d2942a6389870504660954030808102663eb404a8162969742643ce86bb0e0a2d2c0bd813302960af413f50a784620862849c7030e0a424a5a5c79d213200ec15e8fc70d761abc0878b4b05651e8e41787a2a14b01dc0b48195019e428e8068780a143201c3ca509f8e261c3c84ec5610a6d1d4e3cb87e90ea5426e0408254a1331e7415e8b8491831c4c0ae870311822cb484bc081205d42560db85608f6b20743da5093838e08e410c503787aa2e223cec79d206e1c3c83c907b05de064483e5091846607a2843c6eb210b1c3440d882f10591e3e407878ea06f1e7483c907b05de1c3c81b9085067a2df47e38b6305121f845cb50858f3a41e483d8705210a421a847c6af0d72423626080f5096d4226006802702c604d2843c79d20f241ec1638b84a0ff03b47edc0e906752c1e163827e8e7f1cfc3ed47e184663eca3d8c0671fb51e96382832506191e763ce8f208f4320bc3f0479d8f3a1c0c4fb82c70d7641fc5f4479d8e0a0c5c173830d160e2fa481b826105ae1e843d28839103e1ec440c879d210e0b2c844508b849a0c7a844c7031601)) (q (ReplayFast.packedGroup 6 0x2db25ffc1f103b23ff40bf8b9c97af3f645fe817f17512cee59d818d17f52cee0f881d916762ff47fe8bf096770f6c034870300ce19f42cc816517f6062459d8b9b81222e6a59dc19103e20764202818f1ffa2daa0f8c1d903e22cec8028bd69737125c0688b839e9e0eba59dc1d903e201a4033870f0e221c0c5c1901516762f9a5c9c62113912e3638190fa8013089c1698009081608225c1c1d9212607c45e2822702ca017c3ad88070f561d6440b876d080a07c45c181d902ca01a40338b8d17c6062c5b4809121e2033a5c6d093178a089c169870305f614041408bdd083e2df600b81e883e3076403480670e1e1c4438181f116772e4c33c42f9888a2e6a0f8c1d9212640143a682f9080a0594034870303e22e545d6817d03022dec6158fbd00be1d6440b87c50a0230747ab841f18260d041a5849707520f5460541f1880a076417c900521261d340f8816500d21c0c8098bd10c422e6c02f8759102e1f147868b7d16762e340be8f57083e2d845c583410696125c81b83a897371c0c5cd844b17fd3c36169828d83b2059402f875b100e1eac87882fa850b0a341428f0ca02742645e882d31e412ffe224818120252d3e7ab8c1883e33f645cf8b8717fa05f45b680910a02059486c805f0eb2205c3e2870317f207c47ab828117ee1f2e24b904885f30764849806900ce1c0c8698679200a1d3483b82f9063630045f4868117fe06fc0ec8405170e059403381eb03d216dc140829d17ee2db4224901085f3434c0ec80690e06019c33c90050e1e064419e907721261d343e582f9037e07648498405219e2e540b2806703d22fcc140829d05ea2dec5a787a885f30764871816521ea017c3ad88070f560a0417c47cb880a07640b28b8718021f2c87ac7030cb227da83bc1d9212601a4381806721a619e4802874d0e1e064419e89fb0636300487a8445089241da87ac31b080a2e1c0ec81650f97017c3ac87cb102e438c5b6876d050242e2869c70f0e22434c34d475f8ebe304c2208c1ca1d72ff40c58b6ca1bf04f418d887ea1a707643878711172543063aa805e98130c6c5f2c2d311a52e4e5d5869e8f972fa414e90e28e9b439c1108bc883b307645de431997ca16bc5ed41d983e607dc0ec8bdf0f96308a0ecc1d903120c64396c72d045a08bc5da472d978608ac6004319984a2e4c0ec81890e9a1014381831917822ff45c8872d17a60b4c60484450892404e8098c1898131cb45e981bd02ca01a4381805f0eae1d6441488170f261f14104862118323d5c20f8c1106820d2c2d090df18110c665c98165089643ac18c90f500be1d6440b87c52182434c2808bbaa1a7019c0f990d2a1eb10148774319a1d6101418c90ef96fe07cc5c150eb88962e4c202816500d21c0c8758b4b217e2e04834805f0c423d5c20f875920662e2c1a0834b102e2e243e290dea1d70c6487650e58a022f3a860c06900ce1c0c3828403083e005c1a0834b04322f2c5d790cd20ad0c662258b9302ca017c3ad88070f5607640be81890d6e1abc38183191eae173c86050cd8b42437a860c1d902fa0624225816500be1d6c40387ab06321c145fd82d3138e40fc59ac5a117790c660b28b35063213f62808bf886331c0c38282d305ee0bec4e483190a0213fc27e861f0c322eec584828b05063c325c9c1d902fa43a259ac501174507660ec8b748f9701a4033870321991d360ec818b16e9076635d86af019a07643a68b3517260bbc15c87ca97371c0c222844921dd1f2e2028b8f03e60a2438287cb173643ac85dc2d312d11f2e0f9828900ce1f2c16990d321760cbc4b850bba17e2f1a7ecc181031a2e7a59acb3517272e4c5fd4813905e204c3564b9383b203340338fd917492cd618b874d03b2033435d86af05de0ae459a8c2100c2019c0c081f304aa2e6a5a7c8170eda42e259dcb9103022df259ac289169e0bbc06684050a5a063c3e5811f033621823e5c70512d11d360ec80cd080a01a403386af0e061c1435c8b7f172e3f640c08bb5178214045dd8f57083e2ee42608017092e08645d782d313791cb6033905483b32cd45c9904d031a01dc202816500d21c0c3a6872d16761e043c18817100e1cc43b6875b217607cc0ed81d917062f8c048805f0016110c1a087caa17701dc0b2800101a207cc0ed8be300be125c22190a9a07e2f725aac1f317bd2cee0b28077032a066438787050e9a0a0418681910e5a0cfc0c6840503e62e0c5f1813b0a8a2d4c0828be08e5b1d34140818d0f4a2fc42028b8500ee059485f90c1178e1cb4112805f0886111c81f8bec8e9b10140f98b3b17062e14192874c967705940f98077012242e4852876f027204f4403874d0eb61e245aa832516752cd65c9840521522cd40f990bb170e2f5c04890a502722cf609e9097167942ee0b290a9166a2e4c0c880670e1e1c0c382822b042a2d3c04890b9214a1db409c813d102e1d343d4833d05ea0b4c84b8b36969f10145c74b35a15206440668405031e2e4c5bf8bb5012242ec8528b35027204ec5988b4ea1af0b4c17a50a983220334202818f21ca2dfc5da90a902762d3c13e8bb2a15310145bf807702ca019c3818705215142ee2028b7f00ee059403387030e0a04f4854cc2905a643da614c0910eee04925c9c705062e2e4c140830d21ca30a23bbc7770eea205c414876d0efe) (ReplayFast.packedGroup 6 0x308438290f2823b43a40ec840500d2019c381829d023a2e2c7ab8b8d206d047614e81d92126059403480670e0604740be817f030213f430e8b3b168a0b4c02f87570eb620a440387750f562d240918f5703e2081c142809102490a161698511051a306458484ff1e420bdc17d86190c3e0bac142428d85a61c0c3828b92840f2de42808b7283e330ac2808b6e8247424c59d82d30e0630442808c0d05f6107c1408b7c823b0a740ec816500d2019c381828d031a062c08e861d0246081c0f88f57171a41d4169862318520be2311cb7b088a2dca0f8c18b031a0a740ec909302ca2e845b881f101221dda103d093179a2e34103461d8c3a089c1148bf7171a300230ed09317922f345c68f0c82470474146818b031a0a740ec909302ca01a4033870300be1d5c41487750f2607c47ab8b8d0c3a048c0928005012208248048b7a82470a3408e861d0eb2205c3b68755104e1df40c6852d02ca048c1698b9d173d18763ac88170eda1d54413877d031a07648498bc91ffe2e620f8cb71179a2fdc04890bc823b047459f81f105f30be45d641f1853a04e40f8813d184a111481f8b40840f415c2228bd4823b0a340c681d921262cfc08e8f0d17950476146818d167e047c09c829d03e20594381805f0eaa1d5c3ac88271052205c3be87930eda2d3c5988f57023a2eb45d18621040d047608e85110272062c0c6829d03e2059409f813d165e034485c848f08c60a0429b85430332187431186190c3e18845fc8b090509188e83c8bfa8c3b0a045858c0116de41e4311861d05092cbe84b8b2e966304e45984b4f83b2424c0b2805f0eb2205c3b68755104e1df414e81f11792415c84b9000967f04e414e81f103b201a40338b8d16632e8409e9097167d0a3614e840503b2424c0b2870516762d14146818f169e3f2c114805f0eaa1d6441388170efa1db45988b5d16f22eac5d44b5d96620764849829d16761014146818f169e3f2c1148b4502ca1c0c2808b5d1eae2e8c7eb8b7296bb0a740b28ba11fae2dc2598c139166204e420281d9212607c414e8b4502ca2cec146818f169e3f2c114805f0eb2205c3b687030a022d747ab8ba3027a2d0684b8b4096bb047408f81650e261c3c3828b7101a214bc2ae89c0969f07c40ec8405031e3ff414e806900ce2e345f5428d83b20a745a290931676062427e82d3044e0a325a2c06900ce1c0c59e90dd182243f45a74b31975204ec09e8b5d16622d125b7c7031f752d2614e81d900d2019c59ecb8d181d13f63818bf717fa3d5c27e4b3ba0ae1f1e2808bd2853b10140ec909302ca0a7459d87c7172a2e04834822900bd1f1e5eb8ffb21b22d240b28b3d0f8e06347ec8c2916d91f1e5eb90d916760a7420281d9212605940c78fcb16de017c11487c701222d9a5b7cb3d17ae2dba59ecbd721b22cec14e811d167a06343e38c1e97af2d240c8817f20ee2f5a7fdc11f21b22d2459d829d03b2424c0b281231ff6017c3e3818d17972f241148c008f8f0764849840502ca01a4381818f1f9608a45b38bd3092e14040688bcf0ede107c403834106961f1c1d483d517953fee5a481650eaa1d6441388170efa1db45b7852d031a3f645ced04321d52dbe3ac88170eda1d54413877d21b207c40ec840502ca1c140c78ffd173a2dbc5d5c1951ff642e25b7d0d91676076403480670e062de42808b73083e2eac1a58b6ea1b32d24066818921d641de27e81d921262cec0b28b49053a30045e4822900be01a40338703083e2eac1a58bf4983f2cf40c481f103b23ff459d816500be1d6440b876d16d6034424b8bf0967b04e45a481f1167a2e7a5a4cb3b053a07c40ec909302ca0bbc786805f0eae20a43ba9069183e05f486c90f1024a023c0489077169143c60ec909305a62f4286cc1d921262cec0b2829d1e1a017c834875b100e1eac0f8811f21263c34869c7e105020bea83bc6bb0d5e1f8413e82b2a0d32cec14e81d9080a01a40338703206e107c5d5834b1711307e0ec909317a241dc0ec90931676059414e8f0d00be1d5c414877505a60494003809120d20f6460f8b7501de023c5ad5077a0ee07c2867c06900c21c0c20d8053168214045a2507782720764177840500ce1aec35781bf212e07a4596827d01ba0aca834c1d921262cec0b2829d1e1a017c3ad88070f561d6440b87c503e2018403383ab0b3207bc12a8281062e0bd281bc1d92126101480acb4b202741a45ca4fff880a07648498b8102ca3ffa800c1d921262e642028b8102ca2cdc09e850117a63ffe0c58b67217230a417881949e1b089c8004bab8eb2205c3e28341002e0f547ff83aa96770a742248c24853b07c40ec9093080a059403487130e221c0c14e8447088230845e88b8f182a06040c6818b0836107c5d28bfb16ea0d2c169843d185204e484b429d83b22eac6118b3b00d21c0c033867d0b32076484983db053a3c3480983af0756125c1a08347083e2dcc0be8ba2a02705943e288170eb2017c1138bd09e1b3c347dec18118413c3614e8ba497ff123c5cdc09101a10a7614e8b3b03e210140ec909302ca30845e88b8f03160b4c5ba8c29027204f484b8b42853b06440ec840516760bbc0f8852d031e2fbc14e87e0967707c40ec840516762e1c7fe8b84967707645d58c2300d21c0c033867d0b3205941ed8b3b17ae2ffc5cf817d1736))) (q (q (ReplayFast.packedGroup 6 0x22c04a800b003e2d5a5dbc081010e058a5d5cfed0e85186611b861889fb10fc11b800900be1d6440b87c5171e2df427e8fc720362dd25d0c17502f22de47e38b90973f303c7ab8c14971b309422a8c0e96fb115c6104b6fa1460662598c49701a1187e0b8817317f913f638185990b3e19d43468c22863308c40364285a17e2eba004c00916620a148028b9e850b0bec18c8285023a187c5c643198632195427e80090e062fdc5be8f5720e90c6627e8285023a187c29e854100121ccc5b78319173f00245fd4b6f8e261c3c5a08b6f093e15825bec72d16f92e3629e85410e261aec357870f0e0a08d47f58311062a158419284a305692df627e8285023a187c2a0848f00122fdc80b8b6d166b02440b78b2f80be402c06843198e1e1c4438182430cf219f434f85d10b5e0c6430ec1f3177113f6004861d09f926b638787110e062df227ec2fb001213f41cf861f00120a145a0873308922cd44d687c5102e1d6402f816716de2cbc5cf4b6f9fd62fea4d6c9ad06820d1c60a8b5d8e06107a59ac22d177926b6224811d0a82123c59a83b08c3f00245fd861f17be40140f98bbc8c3f0474035870500122fec188832517dd101685f8bce80130a1408e800900de01e45ef90ed05a610144d68b55207e187a5a7c289167318844b2461f935a0bbc29686bb0d5e1c0c3828c1520622e745de82b90512187c4b28621184926b62298c0e880b0a14004807700e22d0c03c8bdf21da0b4c037811d00761adc35787030e0a0e7c202853d16aa2d045a78c250b9e106c5d28bbd085e15442d08b3907f626b25aac23300d91016142844f08092d3e1cf8b4105f33054612862105f12d0635b86af0e062d72202c00900f20a143818705168a30545ef90bf17a20b4c5c942f9873e1adc35787030e0a10145de4009801240fc17c8285023a0024227853d0e1e1c443818449184a2d3c1208b4116dd2d3e227811d0c3e0bea59cc3d907aa301a17cc285023a00242278541091e1c0c20f834b06822ce4113817100be1d6440b87c505f240fa5a0c703083e0d2c20d8711046601b40408f2685f30be41d440098012305259ec24117191ea6144896880130a1459c80090f5210fc169844508122d04612824116792d063818705023a10fc29e82ef0d761abc5a0861f0ebe2d3c5e1901705120ae44b24b4185de047435d86af0e1e1c0c3828c0f202e0ae483c89a7036e0cf259fc31b134d187e35b86af0e0608dc33c867d0eee2d52004cb39044e05c4142811d00be1d6440b876d0012187c1468c0d202e114c59f8b728c3f002459c822702e2017c3ac88170eda0a143c98ba10c3e1c0c120867d168216c48324ba1823a1e4c2a0848f17362d3a5a0c2331679187e142811d0f2615042478b39044e05c402f8759102e1db42968b410c3e2e768188b74969f304c80b8b7a8c3f05c430f479388a6115c6094009967200241468c1480130a1438787110e061e4c5a78009183a115c5bec24116df19e433e85b10d3d0026004824118492d3e3c982fa969307cc5ee4793969e08cc60a80099672089c0b8805f0eb2205c3e2875710521e4c142800916912d3e1cf82850d6e1abc3818b4f183a115c5aec2370cf219f45aac68d0b952d3e59c822702e2017c3ac88170f8a1d5c4148793050a00245a4823718492d2608e8703168a150424783b10b3219f46124b4588ae309259ccb3917a12d0608e8bb9202e114c5b28b3f97fe150259cc7030e0a0a723bbc7130e1e114c2a087770a792c2e03582148f53110460a4787844208ac5d84777893e1584043806c8c3f02441449048850b0a1461044058b9e0bde2d089c4853b070410b42858c3e0a1414e840505ee18768028bfa89fb2fec7fe8bee85ef05cc16984fd0466187417b44fd844e1c0c7ab82f700ee01e45ef8c0f174a1ddc27e87c5102e1ea4869477780e22d0c03b8ba50e063d5c01d87050b3207ac00b803d083a26cc21783fb02162fba27ec06f21ba1adc3578705138e171401e89b3075e1804297825d036e270217bc22721ba017c3ad88070f5613f417b870f0e221c1434d8bdf049a272a27ed0dd00be1d6c40387ab21a5101630f829d050a1ddc3c3840500f22fec11a8bde880b0a1414e861f0eee1e1c399870300d6107c1a5834104363d5c86e817300be1d6440b87c509fa08d458584050b42413227ec2850e6613f45da90cd17e91e1e38186af1eae1adc2e7870505a640fc6128b35138d1dde3bb8787166301dc03c8bfb17be2cbe7f58ba496172ee40f98bda8f0f0a1486e81730c3e1ddc399822900be1d6440b87870e060a747ab8c0f045204743828bbd17f606f42d08315050207823bbc2850d5e1c0c14e8f570d6e173c30f870505a630943bb89c696130d2c040843c8eef2ef42d08c0e8e673f2c600461f853a1c0c30c806b083e005c382821717a1187603c8bde8c331c0c3828fef17a10a161428c20880b111c399840489ff01e40388b38880b1f141d583d5176e07cc5ec4285850a090411b82fb96aa2ef217cc3d518090a1608e87130e1e1c44381829d08a2106c20f86790cfa005c008834b00da0a1421e429d8a023052142c0810d3e17e40ea411d880a04745c74123891e034208ec123207e305408e81f18a023ef20eccc2b092e2dea091c6b9023a0604357817d073e13040bf81d921262f445ba8bfb05a6) (ReplayFast.packedGroup 6 0x8dc004853b0c3b02140364619982a14045be44ff80122c8a1b7c36f044e08945da436f976e2f2217dcbed050714045f84009a0ce002210cc8070ecd048e22b8b40823b42c483983250569034e22b89ac80132fec06980090e06048c7ab8219212613f408e8ba1089e1e247e38b8e823b1c0c7ab8c0f0e0604743828283180a04dc27f80150116107c21f844f00be1d6440b876d16ea2cc461042839f8e301210cc0d30e06048c7ab840304321874854421982461c0c7ab811d0d761abc38286b9180a3f1c09b82b9002a107c2278b75177a3084260828903b3125c4c5412380122d2c14181d921262e347e38bdb182a0a0c0ec9093171a1c1408e8137012a022c00a801301a613fc7e3800916961e2c786812304320a2c02f421980122d2c84987c10eaa1d6441388170e861db410c8621179a2d44827801f050200fc06883cf091e07a403583c484331d6440b876d0eaa209c3a18b5f1826007c01f80d103f20f3c2478c2d0b6e0f220ecc12301a6002408e82fb1f8e3f7c0ec817502d62e845b88b6308a6412a0ecc0d3024607643a690a883b30a0c39680d302460bec7e384ff0e0a047409b80130116086483881d88517111461241d98e0a047409b8095011600547ef81391f8e0dbc30c828a82470a0c069800916961cbc8498b8d1f8e13fc5ed8b8d1e1a0e7c3af81d9182a1c1408e813701163f1c786800916961f0402f8759102e1db45a281230a811eee18d819483b32e34382811d026e022c7e3839f0ebe00245a587bb00be1d6440b876d0f821f0c31081d901a11f0e5988bd28f832f645bd47bb96e6306424b8b2e8f172f745e2862117cd1cbe1cf80d300120bec7e3872f17422d143c4472f85061cb406982fb1f8e13fc382811d026e004c0458219073e1d7c02f8759102e1db43dd828301a61cb417d907105f63f1c27f8705023a04dc009808b04321cbc5a442198e061c14035821917d50bee00490ee85070bec06989ad05051e26004811d0d5e1ae40ba816b17422d8c2a0853d0aa212f227fc11d00ee01e480c84fe8e5f0d1c22087870e0a047409b808b1f8e017c3ab87591052205c397876d0f121e2c3ddcb65208a03423c5c705023a04dc04a808b037a002c00f81f316a51e265e281f3175d1da62a08b9f0a791d360f98bba85f7034c382806b023a301409b8013050607ac2d882fa89fb439c3a68bc485f7308c0fc8bde85070bec069cbfb09fa047438987110e061f2c069909304662d5c5c6841b083e2c245aa40d38f96002408e87030e0a0a0c0698f57083e2e2c230c015026d034e14184fd0e5a1f2c0048b4b023a1aec35787050f8a3f1c7ef813716ae0ae409c80150116025411884610a82123c30c878b0c422eec6068b7316b206f424f8289003e305c06987690ede209c40387610f1202b40f084750b32167460183c707ce306a3c5cfc7179e2d9c0ba836e8c3304742a08b7b16be2f545e18c1302ea0a2400f81bd093e2fd461387690ede209c40387610f1202b40f084750b3207dc60583c707ce30b2230c2311f8e00245d0828b06de2eec5b9828911a10dbe382811d026e022c7e38009169611143108baf16ce0a24067876f100e1d6c02f807700e22e647fa8b36851700245d08705023a04dc0458fc718562fd486e876f100e1d6c5a3805e850713f439687cb0012047438187050c3215042478bb90806106c20f8421002e00541a0834b1f5a2e245ca8b7f206600841ea844907621f043e187c9104e20a43f487bb0e5e1e2c1b8836f214e00245a5863f0ace2c145c081bd20a2002c0fb828b050611847e44bb98f96047430c85410a7a0e7c27e86af0d721f147e38b9f89c612f23e2d0bf1719186627e872d0f96002408e870317422e7c201841f002a0d041a58fad17122e5481983d508920eac3e288170eb2186402f4b9f8d5e13f435b839f0b9e1cb43e580091696047435d86b90ebe30147e38b57057213041188bb9173e188481a8c1917fe2dca5cfc705023a04dc0458fc700122e845bd81d917860a248248b4780ee01c45a34b578e261c145ab4b8d801240523e5c4fd00122d2c3818b45174230048498f0d0f962e345e88621173d1f2e6028fc70e0a047409b801301162d1421f90910502186461087cb16e930160048b8e980300245a28ba100d613f408e87030e0a1cb46008b8f1f8e04dc009808b043240f430c8bea968b01ac0048b4b023a1c0c3828b45089e2e3c60a81370c42004c10c8bd098031abc27e86b7073e173c00486b9184a2e3c5de8c210b423f1c5ba84c117ff125c5604bb98d5e1adc1cf85cf17962ee25f5c43f00122d2c5f5805f0eb2205c3b68bf50c422eec5eb8b7297eb2dec5eb8bc297d710fc5d78b670512017c805904e97b705d45bd8b7317b318845b34bd78512033a5a3cbad1fea2d1a5e5cbd50b422eba5dccbaf16ce0a244cd4bb784562eba27ecbfb0c3208dc004811d0e261c1427e8b8f16af3f7c09b8095176e01b230cc009023a01dc0388ba516863fd45c744fd8012115c5d08455087e1864113811d0e0a017c3ac88170eda13f45dc8b8f16fa3f1c09b8b5716e92ee6004811d0e0a2e2c7e3813716e2004c04580cf050242425abc08b166113f630c82270012115c5d0843f00be1d5c414872f08aa11445ab8bbd09fa30525abc009169604743828b8b1772303409b81bd0816)) (q (ReplayFast.packedGroup 6 0x12f407b80e1040e2fca3bbc4f509ce14da17ccbd10a020b4c5f18ba906360be22edc7130e221c0c3828029004e408c0168b2d087621bc2038864880b0484397870f067a424c4d684570bb5034e849800916321f1406984048eeb0ef425e472f824208cc27f808504aa1cbc0904769974a1d9e0398b428eaf115459e472f8e1e0cec16087e0824304845c7453b8012041c58e412182422fea17bc23d0cf90a36015804482432fbc0f88120840f1c0c38282d3051907c608384fe824307c409087870d761abc387833d040e0bdc5dd8bdd17460c6c03d87671832062c15c876916e50bde1038067024207c417b818b20aa1aec35782b90e1e0cf43c387030e0a14ec3ab8b9717322eb45b182890e5d1d5e0b8831b00f641ec20487c100be1d6c40387ab0eae18845d78769851225c23abc17117862f5414490d68a771c0c382878b218e435217cc7030e0a269c28086211855081e3878121067a07c43c38171040e2f7460e8ba3063601ec3ab876718320be429e853b0f06201c3ad905900bd1d9e5d181710e0a437402f89ab0eaa047c413877d0329081e3878713040e0bdc17c861e8a77150c0cc42f98e061c1458542078e1e048419e81f1048a081c3ba84050a7601f4036845317a20b4c17c453b824207c4387833d040e1c4c0af87670eea1aec357853b05a6114c17cc2f9181d1d9e5cc90df166d101600487030e0a2cac58b8b130c420b4c59f42078e061c143c590c7139107c60f88705047a414a0f8c1210d761abc10381f117762f3c3ab817d05721da45b941f1840e07c4381820700d2019c33c867d00c2048435d86af0e1e1c4419e877503160ae42028bd105a61d9c0048705162a2c645898b0f06360a244ae44058d761abc1038775031610123bac70f02420cf42ed4767804e1a7c3008044840f0484004820716421d5c0838bec8eaf2f3c1698bdd0e1e0cf45d1831b0e0a26aa399c70f020e0ce2396c0f70571176e38287c70bb614046048ba88bb714045f1420789fe081c0838bee840f048427f87870e261c3c2ed820708ae187e29e854109c61582103c07d02e22f44169872d0eae20a43ba90270c3e04e40928091040d1cb65ef8ba5184201ec86d461f80fa40b22edc70f0e261aec35782f708ae14ee29e85410ac2128c202c2b90e650bde2808c20824304845c741d9804e018438987110e59048e58e810717d104865fd86bb0d5e04845dd812305722dcc14487670809048e09080090f122c82090d0bf02421aec35782f7057214ec09181d8851b188486a41238c3e018438187050e66009c0918bd105a62e4c35b86af0b8e1c3c38886950e261c145e18b7b185a0a244b1828d12ce10cc2ed83e912bd14ee29d8c148ed30a243b3c705217514ee85f86bb0d5e0bdc15c812103b214ec3998bd105a61d9c5de472d8e5a014a3b3c18100ce01a4381867d00c20024389870f0ece0a245878b6b004e011408683bd21391d9e3898711051a10cc01984ff07d23c723a6c4f50ac11cce389871108722f44169828d16ea18661448bbc8a771aec35782f7057207641cf812100d2002438987110d72063c29d8b3b0f2a0b4c146843307d20d2408484bb07890bde090850103161d32146c7030e0a2594203896083b304840348b4103b22fe4399828d0c4242fc5e4428d8d5e2ed40348b410e662fdc2d08009163a1adc2e787130e061c144e28501023e2ff445d8be903020a16080815c83b33054090806916821abc35b85cf0d76076415c90bf184a186417b828d05090bde14482f705a62d9a30cc7030e0a1864397c2d31671187e0048b1705a61dda0ecc12100d22d040c587c3217e43945e9412387de0112090d0bf0d6e1abc381870503b2048c3b3817102de187c5fc8bb517921ccc5b690170c42173c5fb85a102422712091c72f170e05d45d0812316c11cbe0b8816f0c3e2db4091d0170245076639781d90ece2f443b48bfb0d761abc15c870505a61e4c5dd87a916e51e4e35d86af05720dbc1cf87cb0f251e56280820705122f023c9c2d30e061c144b285010f8218840488bc318561e4c0de8541091e035c3b788070f2a080a3b4c1d90ece1abc39780090d721da458e8bf90a022ff45f4810d020e12f484f47698d5e076435b85cf17a21d9c35d872f05721c14169876917762dcc60e90350512258a3b4cbd103b21d9c35d86af0e5e0ae43e187c90d5e1ae43b442f78e061c141448b7116f61f0417b47c985a61ddc3e487cb8f960a345e147cb85122dd23e4c0650d5e1adc2e787130e221c0c382896512c618842038bc3182625842cf8439086630b40138f1a8eef00243818705162a2c3c5a78b2a8e5b10cc1f480448c331adc3578bcd0b9e2f2c4cd41d98d761abc39782b9001208dc30c8b87162202143af8b7f16c20a2435786b902462e2c26081d91721186611b861908aa1ddc39646198c322d023e2c0090a751d7e22a806c8e5f1cbc3af87668f870b4c3818705172614046154767a02642623afcbd10e5e1d7c3b3878981ee2fb23b3c6af0e5e1adc5e8875f0ece405c2e7852d0e061c143c48bb517ee1ccc2d08621138a047c81288ba8f13033416982f917391d9e60a850117fa0a34615475f80121adc35787030e0a2c5458e8b2116560b4c310853b202e173c17b8b1e8e5f2e3c30c872f16811d360048b2701ee2fc2397d0170e5b) (q (ReplayFast.packedGroup 6 0x1b1c2c247a7903e1fda3adc82f0eb51e9641787ce8e5f205c3974765902e1d923cec82721811cae413872a8f2b1ee43db47918f721e423c9c7f10fdd1e2e3f887e68f131fc43ed4787901e20123c1c80f0ffd1de640787d08eef203c3fc473190721cc23b9c8390ff90bb63f482ec8edf1fa4404476d900e1e0a3b4c8290f791c3641b870c8ecf20d4386475b905a1c323abc82b0e191d56419870c8e6b20c438646ad902a1ab2398c8110d590bb63d382ec80171cd4005472f8e62002a395c72b001519760488ff88c731c747bc46338e0618ca170c70505c118de38186368c6b1c0c31a46318e0618e2311c7030c610b8e38282e285bf1c1416f40d38806034a30cc6d91ef9176e1a88f408ab700ac78e400980122caa29dc009164d13f60048b24884b0024590440980122c7a1b7c00916290bee0048b0e85330024594428b8af60062142c6db0df1081e0b882d3040e0492141c171051242e2104c1810a81081e10490a10ef107c63f487ac82a31c5c19c411d9bce0a246a340d380be1aec35780d31f8e0472069c05f01a61e945c280d300be08d43828315031a1e9414140d382a21abc35d80d3056a1aec0ecc0eb04fd054630f80d38502034c02f8235064a13fc84d870500be08d41928311213206347f5824705de1c4c38186b902be00ac145905f021a04044608487165a1b14451887b10de225428682e7219e109478940d3a17e034a090c8270ee5034e382805f046a0c941888feb053213fc069818d00d204843108fcb168207640a88ba483b31c1402f8235064a0c447f58713050a07620a8c06920721c4c0af87670202416c3b788070cba2ef2090c7c71701034e02f829916e9017e02f8bed01a6017c5f440d381a63f1c02f812102f6046c35d86af05661e740a890930e0a04dc00981e904820dba0a8c0d302361aec3578fc700be0acc3ce812102f63fd43898711040e14ea090c05f17d2034c02f861f0242046c35d86af1f8e0acc3ce82fb02a2438c7d641518bb63f1c35b86af002602540f481ed0226018c120804507ee1cba090c0d30bb6017c7e387130e2207c4030804505160544090811285171c4c388843883e3034c2ed805f1f8e1c4c38887051fbe04dc04a8163022601f4022812187e610ca02fc1f117f61c3c090833d01a63f1c00487130d5e1ae402f8b2117ba2e8c5b9810100f60c6c0868c170516061c60c855b0976124c2a289e48517305c7e38b7316b202345d1905d1fbe04e40ca8781102e1db4068848f0926427c60c405f8242102484984fd0e1e0cf406987550202043431181750516019c0c3875700be2d345d38ba9011a124c3b4405f8d5e3f1c35c84bb0e1e1c4c2ad81750c3201ec18d805e8eaf110c87e405f8e0a017c09a81391fc518665f0861917c5017e009808b03d20a0402f80ce8517034c090870f067a424c27e87550c4605d438987051fbe04dc0b1808b00fa0a2c3ab875b0ed3017c068475b974e123c249909f17510a2e21f806d04820a2a3abc0d31fbe04e4090909309fa188c0ba875700f61d6618d8fe28eaf04845ef405f8ede201c3ad805e8c47048484984fd01a63f1c3bb84410c461d5c5b8475580122c64589831b11f510265fd8c1501a604847e386bb0d5e0ae408d879d08121da4080810d0f0e1ddc0ba805f0eb2205c3b68789030e1e2c09c8755011a2d6a3c5c1750e0a04d482d808b051203445df849317811e263828fdf026e04e4045875480bf017c5ef807b17491d560ba87550eb2209c40b877d0eda033c1448bb1172e411c3dd47779f8e2d8c5b4816b00f60c6c02f8755104e1df40cc819516ee151409c8b79030e3f7a3b4c11b0f3a10243c38fc700122c5458c903b161e0a240ba805f0eb2205c3b68b0d0e67023406741218242034c7e386bb0d5e1ccc15987e08e67048415e87e08c3315142498ab6824700541cd412181a604847e386bb0d5e0ae4004812302f63f7c0a58ff502361e747e386bb0c3209fa103c20716d5187e0048b1a8c33041c00487130e222c545908b0f051214ee203843912fd04860908bfa86df2f1c3108bf28243034c83880d31f8e1aec35782b902421c3c29d833b06dd176e01485da86df13fc042811b0f3a3f1c389870f0e2200ac12f86951e3610cc1b78bec8bb71c4c382908886df1f04203836f12fd14ee38784ff0e260404042871100560b1c12f86951e3610cc12a805500ce058c7ef436f85122ebc3108bc2824342fc09042fb880e2dac4bf820785122eca090c0d31f8e1aec35782b909fe021411b836f0e1e048419d8254824313fc11b811b0f3a3f1c389870502020b1c84d8163026a022c60a84090ed21c4c0b190c916ea017c3ac88170eda186406740d3971e04845f481210a76034a090c5db0c3e034c09086bb0d5e13fc399810701e20acc17d820717e50bee12086bb0d5e0acc0f785b120ca0bea399c0d309fe187c399472f87da1712103c20717d9187e09080d309fe041c35d86af0fc203c415945db8242034c0049093162e041c5e340d397f61c3c397833d0242424c38280d317ba2e8c6048bce880b036405242f9837e0752069c1210e5e1c3c19e80d3212610145e882d30bb60be4389861f008a1e243bb84530ac214dc29e83bd00ce203230fc7130e1e0184032861e8f13424c387833d17a20be438986af0d7201143bb85610a6e) (ReplayFast.packedGroup 6 0x1e5e45584cd115d1dee3df87cc8ea311541e342038b6e2032092c06500c619f2024c42f000b0d2c20b4003839207a2000c2d30006049400080050405000e3bd90030f2e1d4485b800300913c860288f0f00a9080e10e82029e3b11ac34ec3590d85078611281e08d331a6438a869c9e3701f4022462988a218a41ac84188fcb1e1c3f24f1388061892786c81b0fea160a776c7050e353b5636686e89bcf1b8c3614d9786ce351e2b385829a33148c2ae4cf1857a3e92677c17f1771339e321851309a2179c1b38b6a997b057c0ae802f00a930ae2b68c2a96eb165c01c8b74996f195c2b48624995f0de41c58018824700340914cab89f2183a653c1dd1bdd328e36c8c9b8e421bea64cc229165d30b629087270f9d30ae2fe859698531b0413f4bbb97761522613c4e117f530960db833e984706dc19d4c218f1211da60fc519181d1ab63c486ac983b193c38d4c1b8cca1a5a60cccef19ca04f464c4c1789d6121260ac6d11e0d304e28f84d916ad30466518ca7051232aa607cb2d0e69302e3628c0a981b159c2c24c0ba10a30262f986ea980f117c23c4627880e189a2d3c5a70d851d563aa87770b052fde38b907e97e32fc46c14bf597ee2fd46788143196d1e6e3d1879a980b1c9c84a4bf797ee35ba601c55b067d30060de872a97ff06a419d4bfd8e7e11e25fdc6db0df92fe60a3813b195d1f5e3eb873496e72dcc23b4b3d8d8a2cf25fbcce7028e32aa5fac13b027a326a5f9c14319792fc6667813d1b752fb611c81c703d52fae0438be7037e4244370823304aa0ca4133827f01d20aca5f3c233101907360e681cf0d85257e1a4895e865f021c197825497c7021c5f0c17f00d92f7e0438bdd830201b25edc45507952f66324862297af08c45eac1c104210c2e0bf830a97a7190c5ca4bcf8ace3c1a5e6c5e50b162f2e78286ea979311ac25783550d852f1e29184d908ca3e2a5e2c03910512f0e36886e88d0b1a145e0c73d10411d4e318864d082d080e024875304050c2e11a830a977f08d412a4bbd846a0c4a5ddc7930ecd2ee611d806c976f19343194763847e07a2056c3df08ea00fc3b180ac976b028409b4bb3807200625d8c577175f1b843614bad80ca018c33c43ab8892166c1d54bab80d601940f5800f00892ea60c1809b01cd2e9e24f8ba388a60f2a5bdc44d16f52e860b4900f01a92e7e16e8f6e84bf020402a425784be018c12b4b9d85fa09bc16f4b99846a0c525cbc4f71ea91fb638584c50fd92e562b2858497271174262847897230b2c19d4b8f859642025c6c7210e352e2e28f871a9713147c2424b878e3a1bea5c2c095025d2e0635a8f9096ff08ec1894b7d8c921c6a5bdc351078d2de638e871a873b193c34f4393872600441ce4b77806610bc5bac34b07292dce3c4876696e31c7c38d4b6d8a1615225b5c7d50fea160c353847696d3181c2cb4b6781c22d9637184c096c71b8c1594b61870e2d7e232848896b71c8c2b04b598d7a165c01c834d07292d5e232848696a71b8c07082b296a31c8c38d4b4f8ade188a5a6c7eb0a8d2d2e37180e109ba12ea5a4c3871ec92d1e3f187d78fae11e25a2c38308792d0e392871a968315cc2b88018964f143459347b58f6a0c8259fc10502b92cf684286e8967709a416f4b398382084a59bd0b50fc62cb640e86ec9657159c3134b298e4e1c6a593c45f0a0d2c961a483e507892c8e20d841f06963c9a590cb2302de2c82591cb231a2a05dc6cb4b2382ea05c40bc8d18964305cc0b88d588f6f01c403c8cca81af125c3db8f4f01ad2c7e0118073163e1ccc803874a963f051c02442f58aea188a0f8c22106361d740f882f4963b148c0b14b1b80420f541d58bab007d2c660c1809b025d157e27a85598abe1c5c2ac4b17814209a40974b159e5a3d540dd4b13857a039a588c17517ad2c3e04a817b029604ba586c1d504d609fa40fc64b103d2c2e01583f700892c260c6853e960b15f414549e59daa111c76149c98a5201524e2c35506a61b0a4d5c5210865047608e8e54934f0d3c1ca4335866a1c6a198c3310e35259e11a8087065209524b2c45f0a05258e12c87250675258622983cc92bf0f9c1e348c1831201b212dc23704b61944347871a9177193431b487ba00e3f9a437c56f0b2d219611b8254907308dc3468258906f0b4c0b88124906b0c4c13782e490670c040364827831a209a418c343075120be333806c905b024c073482b80720e52414c34f0731209e1218f368963114c25883ca903f15bc31b48178aea172a40ac6490c6d204622983c4901f1634361400b9e9a002a404c06300c20c42403c2bb062920161a483948fff3d0c0ea47fd8f3a3f9a3fcc2430cf51fde3ae876f0cc51fc610c800a8fdf0d241e647e988aa0d241e3475f84861d7a3f3c0550a5205723edc24306211f461a483e707311f3e326871a8f971d8405547c99f8a01223e3c34907311c36386879506410d3e1a7834d0d851f1612183128f871c7438047c18ece1e4c2a347bd87de0a3215bc45f06c611da157c2af0d6a0ada3ddc1731fad1ee61a88f4a840f089c10347b78886406a3d6c5d11ea51eae3828f5c8e6705a439945878d8e161a2c4c6c70b1111f6364847c88f71b2423d44798d9211e2375c6c50dd51bbe36286ee88ef1b2423b47a99dda21422c5c6c70b15160e36385828b0b))))) (q (q (q (ReplayFast.packedGroup 6 0x3dac16f50ed84de43b404a82e49eb30b947ac82e0a2970f741eb8eb2a2930d74245514786ba2f2a782cf050dd14516327856d0bf2165a8a1c6df0d85450631f884aa27f114434c513da27a145428b889090eb21d44ec851d10f121d628a851710e944f652d851d115d44ee89d8a630a3a22da89dc5150a2e226a886c64f221944e62878a54a26f118c490489d8a16144444e513586260b7a5e5c63f1796351a899cd47184330843fd51318a4644be09882e49f5314a47d450dfa1be1ba2896d0fd083544ae268836708ed44a63828f0ea24f0dac5b551258e3a182c380498d89a62632876c26f05ca43b409851238db61b0a890c4510d29447e2908556906b04c441a82e296570804595511d8c16446e27c870088fb11f43fd511984aa1a623b9c773103141b62b286cd20d9432e865869ea1a3434434f51178d7e1eaa88ac6e105690a16274828496e71b245b951138bfe1bea6cbc5eb1b2d44463008694a21f00c402c469d86ae1a72886c71d0c0a1a52885c5f90b921a6481187e0a21313242698aaea1ff18fc87f50fd80d6019487e5107848e1a7a882c26f05fa0b82881c9430c8e246287fc641122943f612a90f6911f223c87e888b0a2a227287ec5170a3a2922447c5190a26146c44750fb914e1474529470d83261c3287cc6410c7e29a223ec78908f943de228869aa1eb1b7c2e250f38e0a09bc5d850f186a2113420c4835826220d2877cee913d543b6137830905bd43ae22f90a6a1d30b7c0c28130a1cf159c31f8f6ca1cb090c34d50df90361e8477450dd8db2173a86dc6df0b9d43663678ac2a1af01a418950d58bca179c51f4f5d8d9e3d72869c5f50d05433e2358018a18b43143764b2b8c7e2caa866c0e12075432608d8b26a18f066c036435986b2107a853c5690d9a204c85350c188f642fe3c487faa17b11b400c50bb8be21ba285cc383185542de15990a98306026c09850a790361baa851c75b10361bba84ec5fb0ada42727e3c5fb1f8d428636d84e5096d427e18482b2a13b1b642e24a0d899a135c5065099803209dc844c46d0d853e2e06d84c08f5b1eb47c54f8188be2c9c7c084769d9b2bec5238ac9074614bc766507f96d6206a83dc7230ab920b64168116a0f318fc5e74f678a963d9c37750778cae2a8a83ac3671ec541ce2e785c70c060f12778c8231de13d967b28476a0e300e421e506989a2131450f5065870a10f282fc7b51ddd417626884d3147d416e40d86e8a0b308f434c505789962a0282ac4d109a613145104f5d899a303a000c22100013c863828f20815f0094057487b80ee21ea3dfc4470f7d3c362ea8f0c994f178465340d782ee035a24dc6cf09353b061ed8f5c9d6b3b0475a4d978c7e365a5f1c23517c5414e391869ea0a3194434f4c178a3e305a802c187200932de31e8cb697a7174c5e9504f831a1f125c9c51317253c9638f8f24a09b1c1409a80150e0604cc034841f030a017a5a7c64b169d412e0c390089fff16ac7ff4c278e3e309a824c0bf19e13c6e0138f1a9ee718ac7b94f0984723c22823c23d00d941162758556a08706c468c503f84de0ac281ec6cf0dd140ee27384b8a07308cc0f740af88ea02ba81bc1bf03d940d635f85ca8ea71d4c31950338d0e2f043774e7b8d820ad26bac26905c10eb61a183ac905b20b408c4bf388ae063429e41e1837a078243bc2e705d221da539ce7b1d1e188470c4a6597e629cc322864314c929ce5f98ae90c8e29ca5f9c63d0c8218fc533449b8992117424d472f8e5e2fcc6ba50318a3e121a369c6d30d9e2bea816c0870ab1409e37186e10791409651d86571481408e370856d0b893de62f985dd14711eb67bc87ac9f17324c7bccf8b1ef12a862fa85f3146129be550836b14dd0c3e254830ea037210c425836b108940660e081d4a02f15e400c50158a26134c59e50138e4a1a6a807c2e50629402e2d787509ed7071c7b55009814604da43dc16f10f61972802c44f0a79400e38e82cb0df54006326857b0826188a33ac189062519ce339806b0ce93ffe35886b70d7a07247fec23303d53fee01980508f7f12440b987390f7d160e32385829e1b1b342b28f0d0dd510a628a84289ff3191c7834ff58a52058a7f7c52509153f5e286845f08ed1d2e40d850d08be1d2a658c6430d051cee39d86ee8e971f5423b472f828e04ec65841df804602340b48fd700e61d3c3a5900d0e5e1e740ef80ce9c2f3a3473c86211c2d2cc60bb8b309fcf029c08a4fdf9d660f847644fd9845a08947104fd7828e01cc0254fc98dc60ae27e3c56d0b2d3f1641086ee9f7b042c0b14fbb8e7e1bba7d6c6b509813b3e36786ec9d6f064c2a54eb59d9e3ad41f18eb69d9f0f7c1f08ece9d830f541ed83d91d813e2e1ec83db1db53df60b4819881a7034c2124c8b9916108c6194c078a1a301a7bccec507c63b227b2c73f0dd1081e0de82069ebb0f4c6414f558ace18fc2c24f538d7a1ac425e45cd8e4a3bb22e4c5cd0d6217227a5c52516ad3d060b48d6a9dcb0f547324cad995a35c40a18cb8995b051c09d8cac9da7194432484189da3193c2cb4e09804200fc1b887690e890b0e36e82c31935381e22e847696370d0c58d4dfd9da2381c6fe859b1c113b467728ed10b3a3b4a772c59f0b423b9279bce710b423a323e6c56d0b9518be316862f0b891efe1a183d10751) (ReplayFast.packedGroup 6 0x179e13489550bce24ac1248723237a1e1a606c6e10b8d179e4a185730bce24ac4aa87878f0e247a2f3d1d30a1a25644aa85e50492117c2f38c0d22661b3c1ae890d126e137c377881b0f424732606c5e51819474e5538aab0ace17943f151d189ea2d6a8e7c1ab0ac147363d591c588be1434291811b0a0a2c9c29684030ab2053421a516f8e4646f27bbc1291eed1d5e8d18756a29f092489bc7230a463bb22f3c3670bce44ca80bc71f09e615827e2c0650a81294e286850f14a53d7622f9136950b117c2318a849dff032402781ab1fe91f963f28efe84c73ed47b58b3a8493098c124894894ff133453f4c158d8a3d72131c26904c52cde3928f75067d29762878a5c965b1b7c3618b078aee405a4a9c651070210ca465d14f0031098e1318adb1196098c824858913250dee1bd848a926b005c0ea48cb84c62c1a3f1cfc50b09099626684d31241098e13282628f4f18fc606426584ca1eac08d840b20923e3c49888cb0b1318fc2b385ed1829102e2668b3686db136c5ab42659f32254c2b38f99238a1eac08d82650b0a1fcc3ef90b51f1e24d2132cf990f56046c2b391c51f1e45bc3f185ef0f4e242c2c4835d22b5098e2b9892b0a1641244aa87ab0236159c26986c50272117c46886d11dde2cb440d87e30faa204c59384791fae098c132840b06da1f2e39587caa397194421e51c988d615dc8a151c788d62ec28e2c63f12a5470e39291bc979b1b445e651c18fbe3bea7e2c7771f8946fe31f8926981b1ba440d87f5181946f63289128a3771f7440c4a0786d60d9c503514d86d60d9c501503f84de453481f51b9857e180c79551b78a1a2a4a8b8c01322e118e627c8638a36b03248d9c04f1fe946c63d38bd2a337466c56f51af86ce2952889c71d0dba0afc88951ad89ca1bfa4a1c9430c7a46ae31f8944a353077470151a78ad21b5432b91a183ba168a8c2c0ed01e605728b2c38122b5440e06581629657114434e841e8f0f101c1b58fd715221f6408d878716560b9287fd0ff2205445e4e283cca1cf1b1c87350d386d63f5c864d0bf0b15430e1b59132a0bb12ec25e84530a793bc612080029d771c148b24b378d9e2cda127c46b1e2109264a08249049e3bc475d85730dce09a435287289de32554124824f230a15cc4958959123e134c13487ab023646343f1881d0be61bba583cf9915c129de13486a5858e42022b9cf9912b5093e0e98573222e093c5b44531889e106a127c12b21850926298824f1f321a948c28adb154e2904124905d14ee0d8c7eb87891de114c61278f991601093e7cc86a512b646844a082499d761c948b08653062e461409c82cf2192093c1248aaa85db11ac361424f88be46143298ebb0e4a43242858b06849317dc26b850b0d8a1bbc819881b1042208c124824f0eb61cf43c982ed21a6151c22585310eb92c1e2fb84d704d22c1c37750c98a5209a450c8a4509a617cc377881b0faa1e8486451a19f321a944ad91852342298c5148a93080e0d8c26a8fd715221e2408d8823220a3bbc4c951a1a2c6461423b890d123e109c4954b0790361f5423c80a7160d1a964a086a5230a24aa352c9551f32468475d87290a26256c26991a70ba217e435250c9a1923f5a352c45f0d92194c2948269129e1b3459690a70fc61a94864c35d08661eac20190c8a34f09a432987ab0256074c2b9859706fa3c428d0c941230a24ac13487ab023624348d0891ea34b0afc7d251a38fbe14128d0c36309a22a442038954859b0b34796519f858a1bfa5bfc2e516fe0b8259fc10b167d467628c8a5ea337195c56b519986c63d8a8cbc56d0ef12da63278b68a22f181c32787ab222e09d413b8caea1eb0ef41ff4a498382459a3bcc3bd21e911de2868a48884f117c20384d106c611dc21387790fb1465608d815aa3270d8c7eb4f699ed21bb28c8c90f0c82249a77dc45f1df5463e0ae816100fe01527e4c0e11f91177e48685df129d463622f8efea317003c00b8394a3130d8c5484a498a16143c52451738d462dca5d7c56d175d415649e8641122528462f08a109f03298c1b18a288ae715cc2b891729ecb249c31e89288d4b1aac3528f64942317dc5084a279526135c50c49cf93be135c4e74a0d944e41545069188952314347c04a7da2da0b7a513ca7d2316289a53eca7d1522133c507518b8992135450d4ab5878a1722513ca27098e2ad28c4ca850996285a8c3c6d10d9a266a8c2d17b07220dfc0e89172a3071b1460751818e2a165a8bfc17f02b945f60408258a2f7149c06091798916119c8bbc4691e2145d68b682e0a2e745b400c917182563d6229cc0650a7145be85a89349d4f3a9c2a28dcca2db09d413b8018a2d7069c0b1807d022125be36886cf12dd45a6035806504b1459e1188212a2cb0b7c7b986c28f8314543e0516392aa190448f516192aa18f44ac495192a2190431e891a92af254c31e8956a2bf254c320891ca2bb17ec37f515b8a4e0304277848ca2b3193c5bc5117a22e165a8abc63d127d45562e585c722a711541e24f7780ce06347bb50b98ca642e275dc65322512ba627c8f2a945b111c58d4951945a254251ec34b083928b632289188be328f42f285f1145928f657485eb1479250e4a8864312852676368899c99233aec76383d519214546297898aa29f1b842bc86c2805f00bc0408050a29b)) (q (ReplayFast.packedGroup 6 0x1e848fa850285b30b6440d86ef12b50b663d082d9164e26ea16cc7a10f460b9c16c86ab0a0d126602a8065082d09162b7864f24022d3a0cdc2671bcd05668248c0e81cb289c3278f1b002a01242b88597002e45140ac8b130a5201340cd82170866103c1ab80e483371a4c12a871b00ce187c27e8137167d03960729049061903965bd85290ba22d9c07284fb16ee253c8fa86cd0931039602685290ba203943a5819b00da412484790371e1e1a2c12240e5826e03948754b678a7a40140c0874a9627004400a805500c201fc0408125026e1a6c38b874b817e05720acc64f00920564103c529082610ca0acc703002e004432780490ae2165c00a91451e3604e402a806300c201fc0408809042207ac09b8633103e1a2c38d8159040e13ec0938b1309f60442103cb7b0e06185c1038f1d0d961b8c5b381a7834e1d2a5b3d2090dda2bec4e68a7b134207745b382f11be1482623b881b10461f543c98f81240724342a591a9063647fe7498c7f07aa3a628d4cc691b6738fc1ea8e429b4b206c3ea8f8110461e4c23b8546840f09e468182072162069c73242079b6635b46dd8da5011e081a7c0ca931f023f5a858ce310636395a644c3d319113b363a8869898e7168458d4b778a6e3b3212dd0f70835049e6398e3303e637aa024c12706fe0e3429380490e0a193c5a88033049240a42b7806522da105c31b820f01963c4477580bb0256029407a815c824f0124382864f16a22ddc09382490cca2d3a093cb7700921c143278b51049215bc5a786670cd218dc134859324161c5c8408249041e00cc13e825b072a0134093425b97da00cc1be918f05ba096c51391fb1db5096e134920323f6253c8d488d08093193c02485f9241a096a214c6b504ce47cc00183490b95096e019842904b60dfc0e880ba88ff3c448f9920884b72ddc21480490ada17e40198f1b23fe0e54788804d0172484429490b12136096c035823308fd4846214864f00923c6c2fc81d123fe3c4405c8033072a013434c869f0cda19ac38b8126a3ff0d248ff447fa216476c1e24429809215b42fc864f00660d7402384c324220e341bf847f2052020434c869f0cca1c3c8f986c30d96256c376881b0f4a25044aa891f080e10a2909c6e104e21b0a908c0490ada17e427d86df2422020412a866d0466171a908c04909f61b7c2b685f916ee00cc0e89049061a1a6402f866d03d2172c1a4849d241f47cc361520d8e46482e34f90cb2135482605c827ea40f0d248f952058c9e085c8fc8b4ea36f142c8db51fd856a027c361404980660124040805504aa10bc1c68231103e47f2901cfc909f5163e37190888093164c34c858f08a20122900c637038247e22c7c5930c9e1a6401981d10b1e47e40928055071a47f682491fca3ff1eb448651fda1d647ee2ef895aa1d7239c4ad89551256253c46882610d8a43aa8fcc6370cd208428fbc0b9003147ce135826d003145be8fa916e981f239c4a0895b11f6458c173850b0d8a461c607427184e247ca8ddd1bb021e037c09b4fad8166036c2368fad014946ee06d810ea14f1b14853449992b624ac4868937129e1ba422e91bb093147d64a0852f126d45be486893722de253a8f9c273003147c612081ea8f3f1e7c02f51ef8a2a152a093c01900da066c093815ca163017c7f590b102b9128625084b3022147b61738b3c884f1904213505f85e20b9c82f51eb98ee38d40f98deea39b049c0ad40bb8a4e3bac00c80bb090d2d462918b509f4f058c0b0819b026d289e8f58fa7144d3eae8e689c09d9b3b345704b67948e0d8c55641a793aa27741b189e2831f069c036819b01be063a0d3c1a70112040c0ad49ed8dc63eaa4e9c6c1056127465b384fa939f273c4e989e109a227b24e7c9cf09aa134c4e851eb948e2ab42688ae09f4f13542698a288e9727f44fa89d513c61d2c7d351e99cb2479e719831b1b852d9637286c281cb03945b251e58a462dc204bc09701321b0a5a2c5291689478e0d38044a18f069c8634c6582fe0c420fac1f51bbe07dc63251e1826e056a8efcf79146e178452151d9858a0ac28e6c9b3136e3bfc4dd516f87463b1a89cc6f71cc907e636786cd158107d60fa81f918a5307e36284c9183d3bfe1b184d11d7120ce17f8832979b07740fe4bc78a462ca2490c50d2271233e39185e78a46473a0cfca77033d15ce0d5855e833f41240cf426384c63cca0cfc24922de067a131cb23081e3cfa0cfc5e70986067c1314291a28e12320cfc249178e067a131c5730dce179c4a184c30492148c77f81ab017e057458e826303aa04a400b81c50382476459d806b05de090c20f89211202473430a8f1b23b604448c380cd0dd63c1c40c86a90ace1e6414888ce92431d3438a843306ba25645e688d09203248426a84c91201248649084cf11fd47768ee84d50992287a8eeca13099e2a023abc45f0a1a1d5a8edc6df0b8d3dde5d48110833f09240cf85591eee150403591d8833f09a41248523033e2dfc0a691d900d615042ab8715164610e28ecc31323af2ce459d51d58da2267a8e9cba902b947362f585e5121145c607e83faa26b018c03083128f0f0d241e445e784d21a942f3904904d2032c3d5812922e209245e385230f0e40c424691cd08ce00e489a51cd849246f60d58558a26b150400c806b038244d23c3c4ed0491) (q (ReplayFast.packedGroup 6 0x2ddc50891450b2e47ec2b88c951d9a3ad44864a118092063c0d3816302c205ec1248f61026d1a4e09286988877193c21d913f230910ee5ba85710839109e0d3824921de063c024864f0bf21a4c2c9843b22c6109c1338c0e884f43bc02485d10dde208c3c98b77017e193c2c9843b0b1a05840b1842702f64022349d0ef0bf2069c124818f0092193c2c9858d0d26099c21e8c0e8d272ddc21e85d10dde208c3c9824922c610741ab80bf084f11dc2e8816304fe0644083869309fa1b0c7d586cb23d9069e23081a70bf2199434c41a78ade063c024864f1422069c2cb81d303a209141ae834b211e100c5bd8b7523e602e45bb81611fea046c21387ad152228620d3ca1121de063c32787030e3615bc23080490ba21a2c3778633169e206c4118b7b0faa1e4c2c981d1087a3dbc10891b7034e3e04031828d240528460c7864f0e0615bc02482690d56074c78e859703a20d7400c834f0d961bb440d87d516ee284476d4f1d84d2074c024818f0d5643bc32787030e3615bc23085d10d162ddc3778633169e08341078b7b0032104c20a83570696069c80286c32162074c2b78703049e12e433a920923c63c72858d0490dc9401629e90051f7b06341704b77817e3ef484046ab825602e40b0454b8a26152a349c9ef0a16152a230c18f21de01243278b77049248046f890b100be1c6c349843908c21a3c8a2910b1ec20d2478844618f62446421c824908c237c43d883c703a607441ca85970a7a1aac8b75119817e0582858c64f216244648c2c41f0ae20df42cb5119883215c45ba50b18c9e1a4c38d8b5d08360df421e50a38b92476c2ed4ab5a3b62ad26f8c06b23e92dde0c790ef0092193c2b78b771f8a3dec21c841302be37c40b14fc5846208dc3194df1812a3c426d2c56f0c9e19945eb863296ef15bc381864f0e361a4c3478b6796ea2d3a15bc2310421063e2938523144e256c38b864f031e428c32787170a46063c15b869f0ba2149c1248b66831f148c15b8249031e43bc29387170c9e3dec86585d10bf22d9a15bc18f032214a429185270a121c5c877864f0ade2ddc88c8c1b03a609148f184bf1f8a2dd42e886ef1036208c41287d50f261e540d382b71f020b9c19082ef24052dde0c7814f21de09a46f84427805a478a0c7c5230a4e289c294818f0a46149c2848b771b4a109a5bbc64f16ee1c5c2e8869e9b4b2ddc38b864f1b4a428e2fc869e9b4b43bc377881b0faa1b140c791e10a52149c28481a722c60adc17390a2831f47845bb90ef0a4614a429387170092193c2b79185183609147e28b750ba21a6c3348a270a52105c00a84bf12b6148c29485270dde069c6d2852d21620bbc78e84fb031e04dc9048061051942c629385230a52069c28486ef10361f5415b82e7104a1e541909049061a482478e810d216147868f082692101478682491e0a42b00e42cb51e18e2e2ddc2918249183614a429390ef009202fc0ad812923c1306e32785f9183528467eb8a10a3c34614327869b0cd20c4c0368089021a289c0d38f1d9d4a391c18d8dd496ef43bc0248f1d0f622ddc84080bf04da47825bbd0ef0f62149c2948f1d22321c5c024864f04fa056c09b8f61228a3eb45bb8694a4230b9c473520190122efa7d6c12510c93c768778fad046a3c7412a4fada1de14a429182490a4e1c4c59d81c10462095403292011aea04ac00c82690ade193c7d68b4f0d1a2d642cb86c306ba1b2c513895b0dda206c3ea8fd712553eb6134856f08060d5c36186cb144e35d408d920d10361bb47d6520d8f42482e593892aa40315bc32780110072105c2cb868d169d47d60328254a1df06a4877518984d209fa8c2c64f0cce43dc5a750ef94ee1c9402490eea2332f5c327856f048a18cc3468b74a1df1a9405f82c704da056c19d90eb830a04da847c34b00313f161a590f7082d109e556842715c13c8604680d0900f090c18a40499e4201240d480310e4a193c403871b1f171aec35248078e4a14a402a806300c201940408b37100e0cf2790ca770091279622189e4884f2c04523842714f50ade4dd89b3056e26da072cb5d00bd0126024917b01c937c67908d7481cb193c02480e50e0a2d447c58a271be1093e127819a9f171c143278b510b2e15bc1244df18ba20394382864f16a201248a282490ade37c408d812b02aa1c6c349868b0c662d3c16e84031f163c448008fad948e2ab48c48a7a9f1709245a78b7b1e361bbc78890012412069a6f8c0e504d235d46f88f2182fe41245bf424f8b1e093a6f8c64f01ca1c145a882491aea074c6f8868b1e3a3c826f8c1d103a637c402a8f1da09244d26f8c529200247dc0ae40e59e36193c07284ff16a1379e0308fc4965703844f68b6306b308fc0f542d9848619f20acc453078d039616c8159009a14a401880e50092193c8f98de70b2e1ac435b843306b22cac03591189bcf0b64024914516ef17445b3d04921d52c4e4e682f11341056616c8049228a05623a5c4c3097228320acca2702b11aae35886bd1f16006224cc6c521450b660728049228a193c381856f0b2e00c42e8824508062dec24c852908220744787868b0ea60804108806723e63c4429e82d9139e46dc4f189fd13de117c377881b0f42141c877811b1f590b662e880b904fe289c8db82d90236461459f8fad014a2ddc22d86ef1036) (ReplayFast.packedGroup 6 0x380c8528cdf00660cc2852c091027a43848524e0385020a246f78e02a5171c74324869f0d2a1994941927d005a018421852898a7e2de62a68b7887af1c7432486950cca4a0c93e83d71d823af41ea8c9287af1c74324869f0d2a1994941927d005a043474083d31cc900b63d68085008a00b494483d707a63ae2944cebd07a23b6a941cba7174612bc37c527da4fa3b22218c7030e3615348314331a136192438183310862015293ec6490e3a1a7c93e9283250f0214942c02d00894a0e941810d1cd94a0e8a58ec4a50313a429b527da4fa321a93fcb75072549f6324871d0d2a1a7c3328be703ee37ea526c51b0a3a29328a1c465228549ee29181ab23a149e638c869e983f1b3c60f527788ba132423c4f7f9dde3dfc16a4b8b8e462e2a650c72f19412d6e2758b5aa22313ac8184f4b89ba031c7a550358ca244426c9c6b50d7e17126bccd930b3e35e27efc5d107b63f7a656c6dd170d32766568c9c98bb1ad481a4c5198a2188462e4001827a000293ac6530b2d26e605b80db09ba0452435c6410a3a1d6a433c9b910d6144c43349b98a2e146c4dc4f059e0a351a928c5eb24a149ce28b8513113d29762858a5c80a7020402952718c7a460a937d189006a497a7ffcbed1ffe18ca936c55724d71c6434a526986d6351a933c4510ff120060db84fa8397072c4004f2182ea3c823dac6d10f6944b68968694a4cb19b434b52639e3604428edc3c30971436e8ed90db077a1852930c5750c65497e10781d4a3431b548d04defa47e40e434b4d4f9bde353c1448e5ca4bb176c86e525b812e006289cd1391d712dae5b5905aa4b31b0c2e781c9047e0a840f452318a4a0e3424250efa1de0062896c45722593ef60c38fbca433077490c4d2782de059c0b98d26a11301e403d8c4e987305bc0b38c388ef713b4246440d8a4604c21b8c52724610d161a2840d0ef60dc2013c0272111495e072834b00bd2d2e2328b4aa4a3365c26a8f04a4071b4460444298aea10a2654d20324a232a292ac5270915494e33282f4a407051c65449d38d66274a67bc1bf054e1d8a679c6d503ba480a676c525091933a6364851b0eb532766748c9c902f19e440b867a99433284676813d19ed33a6679813d19d132a665a813b195149460a18d6c95db2b8c5764bc197821a1a571c5e10bda17cc5714aeda4a22bb42ee8ae4a4a3175c2f48af6a49f17bc576524d84fa0cfa925c2430cf10a7e0f781eb053e07220e6c1cd042149260c282dd0265491e3738614a48b08847f04d1582d6345200ec01d007d2416321890492eb1b44367897485af098416b4b6f82d22dbc0674ea79bca0a247294acb8e3e158242dcea71d4908e642d81dd1161071e0e3823903d12a565658a9509a62b92921c44d06a20f32920c2f92447099c15d803504fd151e22585468bab192c91140d18baa1692005c00b01a148fe12081ee9d9f038408b4b6d8a5e2db239fc73f1d9d48f61c8827113d9138638f84e09777145c5dd51ad8db646b291dd1f324760062822c51f0e46411291dc0b504fd446e165871d22352e1e15f8b86872315dc1e085ca85270af4133839116550a3e06384ef09110346147829302ea034291cc44f082d48de36086b5097548d605f916aa4671c0c3268b8ca4633bac24250f7a1ee199c311522f85de075c158522d85763e92915c7250679423e01c908e96570af45955175a2ea026c00c44438886112c76b522995d6191c53a5227841a0922912c17b025d3fa60bf8fe8888346247b7421588820d1c1d441cf842a08440e78622815b007c056432d865a1c6a911c56f0c6548866f582891cb1487e28a875aa43b397c2d08e52a43714542a3521984c20a3a90bc3d51d792f065e086eaa413314c2d08c6c97fb2ff4374520384c20bc414752018c9e47ee1c38c2aa3eb106c3288b22a08717048f844e18db613824f2c52d13c910a63248428a02f148480b49538a4a254a77cc72720852276286889c9a8f18fc6a344378dba3be20f8c16b03e110d621b8719086947b60158f9ea3c70ef427383fea3c31b1c3ad51998a1e1cd2270c4e10df146563fa858aa30b14648cc5179806e0e528b7c0e704da09fa89fc4ed20611ed63da86eaa25b08dc5ef50d1a1a21a5288cc0a7232943f6019803702b53ad603380690cf132563198f090b9d32267e28258990b3ad46428c89192943be138858ea1630a6c36140a5a2da0064059812b08da0292844c07d00a9419e2b8837f0b2d40261a48596a00b056c5d4810e9feb1afc35882b29f5706341884f8198ca043a78ec6e10b95305628a8c14981f107402f4b13962627f25d8c17f02b52dde00c812b22e92a46235835a814b036c05242ed8dc60bb223fc1d308fd233e6ba817f16fd0e460df89ec831f099c5d84049831e012426188cf144e01220d3c6691f8a1a6a024c64f034e1c8c877804907223c9c799837d21fa2d7478743918722193c0d3872321de2d448968a11a0ce017a4dac3a315910e460d3864f0e062d420d3c1a7031f063c065917908c201240b1839103a211fc08580ba88c30dfc233848a8877142c28789b48853199431941a7834e256a213c6df2111069e0c780490c9e11840d38427087602fc21c864f084e2d6423081a703a643bc1248a110d761afc13385970d32303c3368428942301240c78461084e074c0b191e30c9e)))) (q (q (ReplayFast.packedGroup 6 0x1924929418383063f0a139c27323f944ce32491f8a18718fc86150d38c7e44ca839c6d920e507c603d81f0a08f191c86941a78c92069a3a6c5210e993d262ed8438956b188c31b8455208d11362268b7b0bb612748528f4915693e7e01a8f9e973705bc5cd531d83420cda977c211257e4bbc0358ab5078d0e5e019834b085e0e5a98dc187012a054c098432b86561c6a885c23d0c5a2ce21d5c3d3075539ee3598e7a9d6719ac1dd910a9b3f3acc6cf83d907a2320a759cec51d660f7c64353198d621afc35b92c6a62f148498ac653070610ca88fc723223d2dae28a836b09a62daa5abc0c716ad3d9e18e8f66a0ff41fc37746d78bde1b5c1d1856503ba169290cc6d524314c4e36c909d0f9a4c461208fb2a61f42d409f8b6ca61b10043f783fe9bb3376437b8dc0a61703141c48488a613012430853078c8a1a0a754c56d0f9a17141208ea88faf1b243eb5305886e039a981c7270a4615827c6c4ed1f191a1634286eaa24f1464893519389aa464a7c1c6d91f0546862b291a0a6030bac39a52ff89c612e297ec7230a42157297dc35d228937fe2f181dd1bfd2ba63018ae8a5f317ec16152f7823e231297acafb1606195c58052f38dbe12f2977c217042215d403583c6a5db0af491d80c31f494bae2b78049234f0e0c5b4512d8c6e188c11e867a8fcb44b434f45dd8bba469a356c45d0d5a2e4a0e4c2b3056a08fc0e4478b846a09640308b988ecf071c59d82e5047e06141894625880e1f9431245498f161e843b387eb029215226efd2eb25de4bb449582cb25e6377c301890c9bbf253c33f84c317f61c8412b829311a2077481b8ddea5e7131449b51298c9a44a2978c0bf02314bbe49592ef25d9204e1308812a5df131449b824d1f0e23ea976c54319bd4bae268892aa5d313a45fd5293a526171a915cf75245528565828814940f281c50a836514a14b9e3928b7ca5cb11743678bfc8d1f1a3c344871a97231c845c8523f8b6248fa41fc83f05ce20f2971c2eb11dd4b864e283c4806f00dc4144ea388463a8a96fc07f00ad4b7620f8434a5b702145eb85ad25b30b1c8c452d7897e0fea96ac2f113a902c623a80b0a5a700d40188160a19f026486752d18a6615620e5d21903964682967c2f705b20b7a966c2671197063c46552cb812a04c2964c09502f604c2963c9c507914b162f68a32a5871c8c5be52c1a3e60394361477589ce1dd295fc0170422085c11e9000a57b004c00681d49e0719443918f028c5f19249298429097e18ba5bec70316f930262f98c09049a42ba95dc4f90dba1bfa84fc0dd04de427a856c5f3181242b40fe482f8cd220ba95cc36b0b054ade38b843ca56b099c15e8b52849f099c12752b181c2138c4f681e5256211ac1e084bca5630af495892aea56715dc1e085c4a56300d40158114a55f006405a8cf093db099c15e89ec8b1f0a540f2829724ae163c5d94d8f9cba38641698d8ea55b0ef43e652ab84ce15b41274beb84ce0aec19c833b17d60ac2954c1b50abd2f762278bdca54f1c5419c4e498d023922952c6b30d820aca951d1f10c654a86232923096af13745ab529f870233b294ec38709121af45b4529b825602e23f3c7e702b54a662f5858aa52f17b456840b9801a02e48c752958e2e1c5421947578d921d5a949c6bf0d620ac25f0c24317c1426e040803100aa425c294909b16860962810c07b20414a4638b8162976306145d8528f84661f849168254a51b19cc33d84510c6d4a2e03181e8a51306fc5d9528786920f12941c27917654a061188258a4fb2f9c3f085f9248107260e481ea975709044064b47808a2eac5a35021844640828f5c72324d50f9e1a483e6a3cb115c2a050e18142028c852c5bb0b861b0a827c077007d3f5682592589e9f3d3c06a43af892e0eba1e6c45507993d360c480e6854b0a94361834f013e3bac2374f3d87de16dc5d583c697670d3c5d94ea988ae19e2701c06300ca19ea2d6c23104a9169e2d685a687cf0f9c8054d9f9d720f546474ca98c8e247a60cc4d31271271e6548c18933727d44e382f11335270e4cb89f105e2270a6ccc4a5093a1b0a6bcc8fb1acb234417888e681a315940684cdf92b62504269892a98ff17844a74b6384e22d8a5c3c52908650eae1a183aa96f305a424a80d4968f00441e3476d811a1cda39cc03907350ea60b78f4d0eda3f52003cb2f0e72001c1d449bd85ca061416f4863834615620fac1f523d5140e22f8b470a051bd6050812e8947261c4dd82f113c50f5e4de898b05e227aa14fc6491f8a19a434b402d8e3a0f5c38082c90e3a1c0c32490cb0d2a19941eb87010df21acc14f86db0dba1ad401692830cce413c25191e50a82061c7de89d5147625ec4d9888905e2047c6bc8d9889471c741eb8f3d0df110c64ea82eb05ce218a1ebc6490e062de4940433185d62102016c71d0c921a7c1eb92870e3a192434a8665250649f419883db0d3e00b421886f518e110c638e86490d2a1994941927d08620634251833107b631fc34f8be718ae167c1448b87133510c638e86490d2a1994941927d0d3e10c401644a389461c7432486950cca4a0c93e833107b63102251c71d0c921a7c34a8665250649f401686670e06062c25192888663192438e86950cce432c34f866507ae2f7c6498dd91d024a2c79c88270316061c7548d651b3e) (ReplayFast.packedGroup 6 0xaf405043f38eca0fcc0e38fb50f92041c05047c99676044c6e682c71af11d3e3b283f307d206fc0c891f9195e022c021874f02264a3c0e381e91f6a0b1c59d821b048235e46aa8e3b1d323aac752816900f6112424a8b2e8ecb0fa40df80f71f4a09fc0f490370482364a3b0c49517051d3e15e81128e5702445b746f582023a02247c31b13d2279c4b790ac830315840c0855685eb15bc17a912c875706d4044435f95662b7456284c5155108161d18c9c837b06f4112820485b70b6c0b3816f1a390b6e7a08d10850730e46218169186d086610c816f02d205d46b742198432059c0b88d208433345468741c39606225c28b8a5e82fb1b14843417b87de3cf42db8017168e018c0f54161830a0b6c37a41519fee21ca0a6c151067e06cc5f041478a5e288a07ad28b008902b6014925a8157147428c8882811f43ec28d8519113101f60158b0c80eb3b743408e4680970c348b68b7e8047340c025918901422c646c4808f1f4a09fc0e1826d00ea38c484b8bd70fc233547098de90046050c0de807d015631c407a8341003200e473283431cda048407384a7015a39f2090c06700c206240be89630f6103d604787ca8157340c050804b23122c646c4808f1f4a09fc03a8e31212e33540a18bd71c2609b40e186b50d822fbc015855b23da03e458683411cfa32bc07a8e6480fb01cc0388c7101e2370203ac0a11a06012c8c48b191b12023c03e8cd50046050c03a87c8814301f46818cd5004604846a4808d009646240508e31010e4a3c6f48fe91cae2c443b58fcd0156050c6c4817b162e09fa050ccd51a0604840259189028e050c6c49225014209fa0a3c0751a06008c6a4808d0f9101f6025803100fa0142090cd031a923704025814719aa048473e814d021d051e0468023028e01cc3e4404ba312340c09c8fa5009609fc6e0826d050635240b08cd5042a008c03982191cad05861418d4902c2012c681814d02250a0e025918905060c2e0c1815a8507012c0b0918903060574294802682c3012c6e08fa5027246246818c71003e01dc0b08e57043235240c189c8843305ac04680ab1f9e1d8418d90071c622c443f08de882c3012c13f826d231208540b080b0842b43ac0ad40b1a3123e94186404b8162012a0b0cbef00fa058413f826d231206a419f871703db43ac0ae4161806208d458680550ca6426a03ecbef00c6020403e8e3118e23e9413f86c10d6a000c0f98de8829b029c7d28f1b00fa04246e0814d16163a0404683f307da3994736802501561d847f6900707562cc47418e7f104e395c58893111bd105360539189027204ec6c492b304fd048683084c3019a3f9a058d1891a063e9413f8161021239f40788d49011a020c146826d038602c207ac025015e1d84090872b043206f46f440b1805600641a081d5004e32bc85c92bf1cca07b47098025015e37a40de87f0809731c40258d03003e09fc13681c31f4a04e44e48ba9029a03d42478cd51cfa2ed400e87430e8a3fb47e680b11cca423c01c9207042a39da025cd0318e2007c7d2813923123524046804b035202ac6c48761200e048410c8de9050607cc72b830b1c6108667da81c71cae20dc709404b9a06007c09c808d015608643a487650e9e1d8413f8fa52312053466a8071003a012c996932b1c6239945eb87e106be384c6008de8939346246818d89011e007c13f826d038604e40558761139201bc038807919aa38c4018928f17ae00646f48e13068230024e4cd03003e04e46c4808f015608643a48fa5007609fc136803f176a39f49958e6507aa39b425380e701ea4014030815d00622722995c1c30072481c0ea8e6d0b260f6c7404bb587be4cac01c8e64842b0854736416184fe09b48c4932f02c24cc46818cd50046070c35f8139011a4ccc6e0807302d24cb47e78bb51c620c5c3d85333805604e40ea8caf03522da499682571c6105869978cd504fe070c681815b02c203c438c87171a9200ac09c81d503524cb47188f7b04ae181c865532f99aa04e46819333265e056c0788d48a66733548c48d0302724cbc998c1831a914cbe2ad8e31265b023403a80230f914cae1ec83df1cda481c73240998d8609fc04c8bb2a39f1c6438a91ce997301dc0388cb8a6531c8c290869f087202044a3447d8a320dac23e92b89ff712442498d52928f10e47fd84328c4b251c323891c88c7118c08f8624a64f1a342ea532588a20012679c4ef253d1e6e16b879b19e54c063219300a647199481a532181060a3298fc6cd0bc21baa895c5ed11713eee2f58fbb22554c2e2288416a1cb0c4411a90e4a54b22a426a8888a3571b8c8d542f58ce20bd28d5c4bd254a08fc73d4b6384e22d8a3e8c0390b261f427fbd1ab10fd2d8e3718ff716c52e262328b888e1b145c3864b038a2a147445a49fd960609344fe42d785e20b5a8d5c2f110c137768d58afe844f08ac1138ddca59302747a652bb8c923f0c1e68622a567028409a40c58da2262a05bc0b7018a0062893c647224d1dd636f8774875f111c1d7512b8a2644aa281c50d0a05034636680d0a1ef192487b4b458ca62d120cfc57f033d494e277930a9f071c847c142c5858a4aea8fec6df256547e601582f886f714941bd49ab8ca226aa00ec07100393fa611a8fe887231b7c1c84b6189b62d820a5c14b259121be325886e9f87)) (q (ReplayFast.packedGroup 6 0x2740df80f505024c8478d8cdb1d8a374c0818b1f1a0d0356015809d037e03d415e809d2642016c051821d01aa2e94015809d008a018c40681bf01ea1fc4990806f050216ac02d80a3043a035467a8ddb011a112439b81770b76375c15082ed1bcd035604e9321037e00ac07a8281008a01bc78d822908920352114c1690e6e0234681421d8202040c73e40f78b260be2051c0a3014200ac04e81bf01ea33c40808d4a80b702742ad805b075e00ac0228063101a06fc07a87f10b5603da067c4c304de1b0c176805d9dd6123c506405b805602740228063101a06fc07a87f10b5647e406780f70baa016c02e40f7805606fc04e80f5008a018c40686e104ce412403090931e1203dc3618ef505c1033e01581bf013a0114031880d01ea1fc42d591f90ab64c840668a5f01ee175402d82811e36033a07bc02b013a01140df80f5057a3ebc13391f900c6203437084411ed612f45a740d59dba376c6708103163e342a051c02b013a06fc07a810319e1017602e80a301ee03e474440cf819e08a41118db1198a384458f810319f5033e067821d1c4e331c6da8103163e33f2067ce4f199a36e40818b1f1a01028e04e855b00ba028a02dc02b013a0114031880d037e03d42cc80650ab6016c02e80a1014734dc10e8d3e814300ac04e81bf163203d202ec09d0ab608bc11482231a6233dc706405b80ba016c140849501aa1dc43d783b106820d1c20f8ed70452388a04ec3cf013a033405183f700860404000817b0142086c4068fb30b6a18042d585b1017e033c52f43af875e39141148e0e875f08741118e2083d73f4c10c9258819f0a042cc805d00b607ac92c821907da08a411183af2502390c72380cf1b010fb66d08edd019e3b2a1d7ce251afa387c067c091019d07ae8498fcb04522f420cac177092e3d3c1d740a1837e00ac00080a113d20d62050c001014603f40f5852d02f60274066903b020202843008a5f0fc20cdc7188e6d092e0652050c00102f602740f580a302020fdc07e80a1079e06fc7fe903723e20a047418e311cda112c0bb8497000e035403d8771201a37543d783ec8b7705a40ba8dcc897b1b0c1ab80ac84333c0496541eb805600044f483f70146040481b809d019a00040bd81bf03d646ac035806701fa08642a0855887db112424a88312042373a10cc53f1cfd000605180bf20c2028c08084bd206e027406681bf03d602841ac8ff5016a019c3b080bf025e09ec59583f707f2490c07e91f117da18c42e18219018e3ff43a785bb00020fb471845bb8dea028a000ce371b9201ec72f8cd71c3600046c843eda5ea0cdc0ca868107da16ec26491e88b872c2c25ec02b014606fc05080b507ee00641db83f8891f379c2ac43f78206028a1d6cecb075a3afa1afc4c9157d0a5e37184bd1ea61ae436082ec8147028c4f940c58d9e03120ebceeb09150656563824d13d502be1a182d2814700ac0df80a10146008c15e81e9158a027406689e7048201ac87187e105960b1c0868043052e041c0eb803b07f21a644b181950a8202bc2af849306be3b7c7248ee0814733c405142ed85da43ba051c023037e00ac2d586010c0616d40bd8297020e027406680a103ae00ec0e387e103d2438c59d877f00d6279c2a080a307ee170c057c7330ed63f343b2808d015e38fc6e7848f1d251d9667f8d05091e33d2399c733173633aa051c0a3026d0fde0118297037e07a404e80cd020e018c1fb81948b8712542498ec681cb039424b84931d35039674e84951d5902760df802b0eca039407580f7165e09fc04e826703d248ec033824123fa039a072c765037e27240728ffd206e2fb40f5835923e21d84162806713f203f40809049170a354419b8aa91ab634d468d85c317c92aa619b8aa907da34e2554cb031a3d27e607289f399e240da2e1cd291ab60c6c69e45bb953e178455443ed8d0227cc2f089f881cb02843b283ed01ca0fe2169c449203d03960df80a11622297c01581e9158a01ac0e38b3b07da170c2dd83b712c6039405682d296232c440df876500560a5c7da87f1076e48ea588c3ed01421d942e083f887db06fc3b283ed0206043458849c98eca06fc4e483ed020604345858b1184fe33c47798d92961706fc7fe91f10d31297e3708b4693931d9405081bf00560fe4821869917ce1f841db92ae8ecb010c0df8b0b14be40dc0f5806700d62c442a18b3116de1ad4371853f0eca27246b14b6f966206fc52f8359206e2d1e13391009663297c597d037163303ac6784b1194be40dc67881bf14be47c41ac8ffd02f603f407581011a8a347c5818d671a763554224807b02d64912581cd41063634e256ec4911a8927266b085451a4911d64e492ec85a735546b08d171aba34cc671847505a626ea562ceeb051d297e01589e98bfa0be24f3c77508d642f24e4c357031d258e1db80e510e70edc87080188147005405192c0906f03340b48d2702ee35da3b0c1bf06b22fb459d41959baa065468440cf8ec2033a3f8c6e1037e1f2e2e287c98aee4bb2050c02b01420be23bfc2c7066d1d960838ff2814306fc65780b507ea02823a7cf2b058a40da399cb9b1e4236520cac19104323a946b08d9d011a04ec9478e47063601ec0ca87810efe40347f88733106e0a040e38e2487e70fcc24a831b1c850fce6aa84951d3102863a7876507e6) (q (ReplayFast.packedGroup 6 0x17dc51541cf839e18d21f9c7251eea0fcc0364be58cd60f0c2e24bd18e4a17447ba926500d91fb632887ed265114e60308538974b19ac2e248698c92199434a418b95ca062a3e5c24910691f26175886886133bac909418b984a2dbc18487c9031606343e5866b0a811f2e0c5818d0ba215041dd87cb17c9062e15e82670dc22d1c158818b193e150433587ca8f932dbc612830917a2322c2e88ba50dda206c3ea87c9193e310c5f792970a26381c1ae800180020ff23e4cb6f184a0c246458bd10dda20643ee82bd04ce1b8415a80cd0f92310c5f7839f09351f2e0f286e10ba21f2a64fc1e5076e4bb25d2c5d10e4613d45d24bd18ba2130c5e88723174b2e94335926c8e5b1cb41584bef8bda2a6a5e8cbd10bda29fe53f8a8897a317b48844ba58ba21c8c27a92a924da218c5f743098dc217441de80e1174a2f42183c307061201b264ec5ed129132562f689f099171b3c621c5ed15791f262e88f1d0af21f22292c65126510e3e29284671dd602dc1c7848c98734a140884c37881a41ea614c2eb107d30962fb92c498471c8c328869498431c8c81692790aad30367bd856098033e7c2454bef8cda01b25f2c66b077617225e8c4e7219a3d4c2e28bf325692ed613782fd216e44125b7c5ed16dd2e9607085d10eea0ef435e90cd1e3a14d429981e700da010c8f14ba185fa0cea5cdcde725512e263708235046e4a4a5c1c1e51e392de6182806c96df17cc57748afa4e6146c4574b6b85d633a2351c46b165902ae35180ab13fd2d6e26c8b888b031f5422f8580966b1c8c290856080fb06a405f82c700fa0462598c1a9017e0b1c03e810e965f1ca47874b0b838e428a581c727184928be4d982e9111124160d89302910714342888882910322044828a2e8ce319bc338806c92d72c0c585896a963f148c0d58b1d02ba3c6c588c18302212c2e58192d513452c0e4d982f112f51cde293873695d7281c3d54ae5857a2b12515c5e114552b467758486958b031c7d24aa980c63c8a550c4ed0375286e6458c829393335473b84231cc923564e488d4868f09e41a34a0f830a45fa503d2bd026127e6040805691d30cc447448818c862422351c51b0a32220232cc26725c1160e28c836b0cb21a843518c210b0527ce893905a928f251c3f6c05100223cfa2a4c575192905162949232827f14bc0a28c070fda1f4c09f91c0828b05142a48efa8b03204c2c08fd693d71b440be49e988ba434a4e4c2e711d126b6324869a92c7194c79348318ca23c9a064c0c923ed1fc639186948f5f0794606477187aa37e23b5c45d0fad1d96163872718451d867378deb0b423a223a7c72720551cfe07f80228e6f2df412447338ca22d0a37ac3d51ba51aee38b869a8caf176432b459f9d6237dc2cf8ea08caf1b3431e86570d0903960728d588d0309f408846598c8e2daa25ec4c90e7e146c25e42d785ce0b5a190c2f1064117c69108d4a8b87032c61492548b771b6437e45b99d4e354a2dac7230d3516ae8418c0689df147c2ab44bd8992381a240c0e51aad110628f8b5a87ef083c17243f383660cfa1f6c3ed15ca17bc51c43ed8bc6175c51843d39926485c76443b18ab63fa408743af8d7e1ad435d86c10b963bc46c943ad8c2a172a1a3c039161907363118637047a07321a1c2c7018e008a132c38324e908a632c8682843b149c24641eb89de4a720cbc09709023e7a0cac265125a1324491416989c6218a0a1c169028604f467a4169993e04ec65d40f58c4238ba06ac5f115d6435457e40ad8a3e11ba050c4fb013b2834743405d80ba17b455085f7145d017602e924f148501762f48aa080b700ac0df809d008a03d4031880d00b61b846788267057a03ac52f92ed1f5e271202dc1bf0056027407a804500c620343708599050201942ad805b0b6216e44d6805d04ce0af417680a11bce02b406a91890132040c0b48e6f1db206546b041699db6399c07bc3d31d89033e437925e815b00ac04e8045037e156c032805b135a03d4031880d0b72099c17686e11bce01843618eeb057a01742d893211e3648b41618103015a3ca425e924d166e156421a87150b2e03dc0678aef140e3ae207bc4351db2291c0a38ad1141e280c2f6904681ab00ac022880914bd033e2fa8eda80bb02742ad802b008a019402d89ad00c620342dc85b1037e03d4990805c81470384152405d89861b8413382bd05da1b0c795805c80b706fc015809d01ea0114031880d26421fc42d5805b01ee028c05080d509860a5c3708599050201bc032806102d234946e78ddb174a12541a183d1089206541698b351bae16ec6b9853f24b210dc067904a82d3130c14b86e10b320a04037806500c207ac0cb853f086e3c5c067821d092a2de43b887af02d23afc1e883ac843b16646b38d5d07a202bc0b581671aaa3f5468b4197898615640cb8491088e286c1e88ba11ab907ae14085430a8a14fc0cbcd631dc212540b4c4491741035601581bf013a03d402280a30986028414b806500c24c846e980d50a86151429f8ec681ab00ac04e80451d9606fc07a80a30142130c14b806500c2035422585411d8d0356015809d008a018c40681bf01ea1fc405180a11abe4c846e9816900b616ac370828100de156c5d0879d0e6e40443be808b011a366c0cb8f7d1a0e04e41f9810103d5028e06a80a30056) (ReplayFast.packedGroup 6 0x322c27585d103010e062e886510702254c21e90611eae0ff2187c30f1a6e14242fb80410ba234e432790b91d664514447872320a6432c3d8831324ae307269ccd372256146c5f7430f86860c3a645c5ed22790c3e69b85090bee0c3c645888e9123146c28c8890861f1c942e8903520a219ac1298f75061e227269bcd371a7234f647d8d3b85d6215269cc5f7193a42e48b180411a6e11b40628eb32402193c2e88d3b0e46414c86587b104aa34e48c14d3b818a1b9c66f91829a73130c2a08c209a6f32742fb914507160de41638d3583a248ea5d2c6d12306252431f89548fdb00d400c4181818e0602220c5ed11bd0c3e3289329034a47d43f692fc84130c0459d41818e461104822851f030244446098209061e1acc35e8ba49a6746fc4924a898dbe4ab2457d273115e2a22694c0411a51036e2e88465077a494c3ba83af01b62cb2698c4d317dd34a62f68996869b02f41a64d258a26460a230c4c3018e147c818846122ed348628f8b568bef17dc4864d1f8a4e032c2309177090d346e47e8641120d225e288850f112d345e97b89ca9a2b3f7c7608c869a2331c41ed8e6c9a1f02545bf4d0b8a1e2242684c1a30221340648a8515127133f647b82e711c92f9675a83149213242431e89069767146c28c889688db07448a280390ada174436f8cfd17ca340418692570d8611b45d94d018e0a451401c856d0dbe3402683c2c724753416033830123ad340e1a487ac9a030d3c84c4cff85ce237a59bcb070b8d20ce1638301106606cc59b4cfb8e4a33ec19c4cfd8ba20ebc1e091f299f70cec0d08f7499ef03fc082833a99eb0df493a4ce38bc22a7a15cc5e1057133860f282b0929b00c401a816285730ae44a64cd781c24bfa666c2fd066d252e1fe9243222e2e1c21a806500a10ae631e894a8117022c547851514a1022e289919c8083022c02087ca83170054976404183161b8413380410116174415e81d103a60ae438887150e32192c5d7827f24760d4c754855d190b03fc2ab43f99eae0fe2600c7190e2a425251bc303055d26e62f985e115aa134c54f482b80ce018412c40418082022c3e5c5f30d27178457c44d98be6178454f851315a90fce2fb86e71ef2178451b404183160fcc34983f30116062c26c85d10ada21bc370804100b61f342e383bb076e492c138872c89b3062c2e883f307fa0edc14a43f383161b8404586e70ba20ae431d87110c96194c2ca87cb07e601ac032806916720a3413381d103a6412414a818f138a33c4775888f002a116c26c80a7141a13ec6428a2f0dce28343eb8a1887e71b8432c83f28f97062c15c8711255513665ce87ca87e7408c3e681e70cf10ae60c5856d0dc217442cb8267052a0d3c1a58a108117062c32782b909b2174404587f120a61c8c86583f304aa0494349886e89b3062c327882b0571118e26f90f487e7062c32782b9244648b40e880b516a50e462b484628573022c39185d10316193c865869f0572419c28f839104aa3dec2ae856109b2379a19ac3350ab90d362e890670b2e1af435b86b118010ae6373818b0092022c2ef914500720ae400a834d0696284496642b98ada1c8c32785d107e6308c82893290cca19ac84b91f4811726e40c582b90115331e5f692a296c7084c118905896a717445a942b98ba20af40e981d105723b441bc923a96a732bc5a0859696970e1c8ad4b338cce001251ec3cd0d292746160830501ba0aba15cc2b901b22d024dcc18b0116193c415cc2b0d270de414a458f8dc219b40f385c68a770fa402d87cc8873025c08a4425a0aa134c8c8440980a2425c3494405832647ba1f9c82b1da1022e04585de872348b405e8f1085731afc15c4309868613ea17dc5d116822ecc76842b98d62035a152d2dd224210d214ac1d125d9035e15a8fb10565028e26e92a081171b9c0c580490c9e451404580d7007215b437085d10146419c8aa827103ca0c2400c8eeb016e413420240a3807215b437085d123160e545ac84fb141a0d243e6805b09fa2ebc79480a3052a045206bc18b228a00e41be86e10ba215b4045915503ca0064373838d141a13ec02d84fd012e0a9415e811481171744370818b0ada2f948a280390c9e0384045906708ca13745a5827120ba063406b408b81c21b9c0c582b90ba2022c8a280390c9e0e545ac8391078243cc0f392f313a23eac95a42b9a28a00e41be82710ada17443708be50116035c127864f0e0a1c3c3898b5d21ca0e74599843881af03843708b530b1e0ae2045d145007215b437085990c9e0a042e883f313722d8c833915503ca016c18480190c5e14dc51e90ab24ae1094045853b078a0a9c20480d705f52d8e4dc914500721b8432785d1072a2d647b084fb141a0d243e6805b09fa4b324dcd145007215b437085d1071a0df427d8a0d22aa079402d801909fa025c91643f387e6451401c86e10c9e1744160923d03ca016c5b19067137200625b1c2c10dc2451401c85d1247a016c3928395073a094c947861f1e510fce2e886e10ada2f948a2803906fa09c416080e116a62d8c18283f29853308c3288c2926513316175884a99771c1478148938a32224a614c6551e2502ee1bb80ba91a7191c90f483f907e30a417488d2993f005c00881d4949714745254c8b836e47420c5c18b188717b42f08ae6984b03a41574a2b8bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19044754a4b81160ef40be4a2b85ce235a143c45d0da20a1a46dc49905ce236a4f9c51513d527a61758844850f15a485383a30b4a0a1c24d485785d60b9c42b4917916a32ec41f48e1922e32ec47049dd8276417a4dfc23317111e6e173879a8b07134c2c143ed94560fb24dcc70318591ebe2bc87ae82d314d40b449a58ae233d2151c2a325910dee233837a889b0d4422649999e124bba4cac6df25611b56363873483971b540e549918e0a42624c7c70b1ecd0ea604883a892ff17ec989496f84ce2caa471c519218522f642282e911b120ee174883a90ef238c174884e8f9321dc3e488bc92bb23b417388d890f34b8c43c48c392ba0ba442c48bd90ee269245bc8b5116e25bc4f988ec916f15fc38582eb108e406c4f48844916b23ac458c2eb1085228e47a82eb109d21b636f86bf10da47ca450ca5d1a8e34021a6c34d182d227e4bf851d10c11cc643f851d13b911c63628567179611c4398486d8782173a349c5111171145e5468517114517ce13e91490b15176677a8b7e890b1fd44a484850bb2365c4c345d98da224ac4a492510909136e2858511116d12165538ce911850dde64e892486db14442878894869b0e241bb80b71dd6444206dc509090a123423380b6811701f43e580db1a52022c03e85f70082074c4c785f3069a0b1c1b6827f0f56341496540db9a52022c03e85f70082136c2ec80db0f951766045807d09b617cc24444db8be61ea226cc8df05d2212a244c24919f90ef6124889e86db214417488e4811717cc045435f8a4e0db215cc86d0a2e26fa0e1ca891de6465a05ec0bd08ce3c4206dc523035602fc0ae8b1d129a13d485c8d3700aa2ea491a408b80fa022c4ca804100fa0d7c04585f71332036c5a588a1132242e44be851509b5036e1af81c30bb1022e04580db06be01f42fb8ddd15161b4415c80c11f1e33cc55d8c1514cd0ae65458acf1a4a2afa045c0db0da20d7c03e85f70082174415c8b4b077a42e404584db03d22aca1dec35f00fa13644dc9182869b02fc16386a5035209ac13681d316a61c5438c833b067e058c11a917c81b71b441af807d0bee1b141a683bd149a031c679889714ca1d6c40d80410dda22d45ab871301b50ef6547834d86be070c2ec86c5057201f445e835f069a145c3ad881b0da226e4376435f86be34841af807d0bee174437384890356148c3498aed0dbe0ef44a681d505f22952349c07d06be01042fb8d370d251226698807d0d250d7e54f804100fa47542fb84f505720d7c05f81ab0a46347c0ae8b1d129a2ea48b5848921720152244c1ab0bee13d403e85d11162338c60f8489070649d498b86531e2e292a1afc07d0d8a0ae40e18d3106be22f467186ed0a36421226dc2b9230601f402091d489131784536434d8bc22b520e1c07d0bee0e1c0e881d31dd6305c0e180410ba2122426d8cff09860ae48c141c38a12070c329834c89130e1c2448b490ae202da15cc07d0bee0ae485c895094cf17b45334abb8bda2aea698c5f3008217dc03e8d291a6e42e48ea8bb312a234c48c14d378ba207a2698c933099224a2694c5f3153d342e08b80931e992a7e03e8a9e993b146c42545d98be617624c7c5d1131d17662fb8c9d0ba201042ec81e9a32e2a2412081d103d11766020807d19fe2acc2fb8c9d217225442ec9182993b17cc526c5d900fa26543688acf149a460a567ca8b09a62afe2f68a98951717b45674a4d80fa250a4c7c3af076e47ca45ec5f3117926162888d0a9163178455f48a58e4e1d360db874c9143264426989848bb301f42fb888f0bb2229485c85e5115d176645285d91142144c28d88b091432a2c28b88a09127263c5268892949f293c45185191129293e28d851d149d2ece5d98c9c95c706dc08c48bd8bc222f24ccc0411331265602085ed13292a7e2f68aee916b17b445a4a8f80fa2b8a45acacf099a2aea452c8b5114a145c54748b58a26146c45a435f8bc20d7c54f4cff8d9e1b444c449998bc22662049c1190126045a64eca510a3a229264ac389006a1232645cb3b137a0c4a63fcd75167604a4913806c97df037c7de903a97a34b2c3d548f391e60b9c470419d86720cec0ce8f74913f33fc47848919122227a53fd10914fd2e9635f826b04da2bae6578b6894971afc1fcc6b121020fe44a5c4e7021a252a1b6c0cb06d9227e525889e931f2934450448b998a23c21a6c34d0915213642682eb11e5260e4c784d3130501f603e8c7e936f09a45754409806210220b0c161030a11065c2827e80fb01f42fb9201193901f60c085f724f611042fb90b908ee01f24a9c97f0a32261a236c4a30a3225fc4ee82f1136d11062fb818124f601f494b851317dd0e06090833b031a130203ec18100fa49ec2fb407d80fa01041c0844108da06521c0c0410302092403e8381193a11b44a98b31a42223ea4a9c041018a1bb440d86c522c61d6a03ec381030209242fb804112a601f43278eb3228a2f441bc9029033a074478880c9239929562bc85ca80fb01040c0807d0bed254e031806100ca06b418a922a80fb1c9435281a9058e2cc403e833b09ce4b22220cd31252d0e061c085f7217206041248953192a0b9c22049538bee42e4694929717de134c5d243818ca206043928f8b1e1d0c3e18788a90a32226a187c51b0a3a29520c0cd370a1217dc18792010702) (ReplayFast.packedGroup 6 0xd745e5821d198a296c4f58f03128507ae261808b03d602f40ca41eb8da207ac83c8a7e852318fc78341eb89861b44063929f19da451c50e40db82820a4406d846103d619048c884c9122107ae47d81410986036c1bb829108c22e2417589e90992211a06dc141032a0a440a084c30da223ec04586eb10361e840638d1f0876295c26781d1070e07ac06d895102f90a460a084c30da223ec04586eb103643fc167829106ee0dec233858911210dee3fa8b6b06f50dde0d58523017e10ac58e42918116031c2e1851f05210b3e87f86d101161bac40d82cf179e0dda1bdc4c9111a49a445542cf8da2022c5e782ce86ef1b143cb82eb10d62962167c6d1143a228453f41418d260502143c92b0a3621520a0c377074a05041bd86d111f6022c375881b0faa1e8c14382cf0a42194c59584210c7a3d94484893310a23d8c93b835d13ba239438282690e361eac94a811b080611b2210c6d11a7605f2167c6d101162544233817d090a1ea427a8257049a393432b85fd10990a1e1bb83a502820dec36888fb01161bac40d87d50f462afc14384211976245c4f5892b1096239c46a8936850f1b4404586eb10321f74410878310361f5423384850c8222dc68d8911059e3d8c143835d228a2382242c6d10dd6206c3ea817d16d622c41989185108d119e045919113d205f21bbc3a511f6022c1bb894308ce1434045837b1025119e368817d0cb633121bbc3a502820dec368808b0dd6206c40184670e161c1c3d383770ace3c14614835d151e121448647a7874a0dec23386d101161e9c4484467874a05041bd86d111f6022c375881b0faa1e8c23384211976245c4f5863f1a66450449788df11ab277493b4467811643fc23348138da21e9c54d43a582820dec368808b0dd6206c3ea81ab0a4602fc0ae811b074a2b3c329892b08da100c5c3835d1fad1a4e286837b125511b6368808b0dd6483440d43a591f61b4404586eb028206ac05f852302ba2ea41bd88250f2a1b9c1d288f70092254434988130e162944126846d063d204e36886eb10361f5446d817d12ba28ac8c288d48d2705041d281ab017e2c740e9846980aa018c59c913516750e960a081ab017e148c0ae811b06f61b4404586eb10361e843d38a6b231a2a6a0a0c37b0da223ec04586eb10361e8c23483a5107e204c43382d720be1a4c0a085131091204e36886eb103605f4349884b14ca24b440988dc94cb064c82f88e6909720f4423881388ba186a349c8d9108a212c49143a586f60e94286892a874b09a404588fb06f61a4c23488130da234f40be892b0f56046c55983a514ca455a559c6d10dd6208c3c988471d6e24b21d2c6d10afe108437588190fba20843c1878f10361f54703835d228a299449d856903ba0a1c77385a503fa092c1d28e0894cb1b44375881b0f4242d24a5c1411089204e045865b1291186e36886c50c3511a61bd91b7159e022c47d837b0d26092436886eb10361b9c362846902fa49c44a58f6511ca204c499494b8ca601241868d7921720e0c8d38ba50c0e299437281d30d6e252c757469386f623ec368808b0d26223c559883f116e05f2559c8fb06f61a4c44786d101161bac40d87a11566458c0be4ab384d20bac4248ab3108d1a4e1bd88fb0116092434988b7149711dc4f548b78da2022c375881b0d8a19048c8891111ae204e22e861b9efe186c409469391f611a6173824911cd119e55d88b702f90e3687f86d101162a246808a4a80972ddc025801886f723ec1bd80c708ce33cc28f84ed091a0e3404586d106ba2f2c89f86b91e06250c10e8cc50d2605f210ec51f018e06ac8e9821c88cf022c36880c70a3e13b4246835d179644fc23484671e22170e2e189851577022c87f8cc502f9170e28f84ed018e06ac0b1842b82ba009c7bb437b818e2b3c1bd88fb0da2022c375881b0f422b3c215843b10461e4c89d817d0c82415475b884288770bac41f884715762122215c0c70da2022c375881b0f4a1e8c37385c322f6347c2938b4b04922cfc085835d071a012408d816312a20b5c023843b11ae101c21542b98572450449c88df1097064c82f42b993d60ae436282f112721c344254acf8da2022c3d389489143022c375881b0fea456c1ae8bcb11422b3a5c4c08b061e27aa52bc6d10dd620743628a038c824662267ca0309ae133c52b4a03940213345014b4983562cd2595c65309ea42e41c193171e4e490c83083fa95ab31bc63c862118bd2946286850f14a12abe97d8e0694b72614679890d099e1444455498f931e2f0250eca5b155e135c50e4a5b899e28ca52cca5b099a2962567d0ff14952afe32787230c0e414c8658b9b04a92a3e4d5865109ea3c9c8308a8e86f70e341bd91771fdd2aee1348ab38f56046c85a4a9f9a7a05f2547c3fb0c02490a0a4cb93029247ba545c2e5137a4b2a533c9a51e2123de05f8523035605740b184f50222009c98b855f030e407210ec523035613b410e916b18711a0e1c191c48cb71b4483c42298e12022c37488230f26208439e813911ee08a434186870a96196c03d8a6695131b443d349f193e21b44536c08b0f4d02f6918838d017a33b2533c5130a963da40b68fe283d317f40f445c38b860dfc23f4a658c0e269423f4a0f8c0e0122025c12b141e012a52ec1f31c5127764ee82d694ab1444287889a949b)) (q (ReplayFast.packedGroup 6 0x31c22e1ce831cee18847094589a5ea19cc30985f51dc501d603a8eda8a97125c73a45479416238c519442b8856256c28bc2c7160610dc27b855b08c910ae163842b099713ec242ca0d1cf910ae1638721090a3e147c186b50ce609fc21584cb23363a2463c8a2907be0f6473587871ce9132e16384851f0619cc7968517099640946ef8e88899739f426884cb150d145e52282c71cfa13442658a82890b1c841638485245a488c13386dd01fe03bc19f82b517ce4be417c44cf886a14aa247c7e10b9d12261638022890b1c842428f9304d202d467b830102621eaa242c2c70e7e11f639082c707f111ce035904088d3362409e8cd4888327dc234844088e308dc33b446988d22c042618471058e3e1435a827f1f423e1c0db8b030eca119411a804325022b2c2af931b031a403a238cadb06863e1c55384c5158511a62348b0088db146c17487d688d30b1c27c8e7c888327dc2208b0108cf130c1a182c70e423e1c7c28fa10d6a09fc215846508c3118450f8a13098a2892232c2c7036e342c3b2446188c241a42638ab088c3415c5464441960210961a18f870e420b1c2128ca31e5a326c35a827f01fe040c67b833f046a290412c8065079610ee6888e80884b0b1c2128e7c885703f46014425948210942e882c7004613dc39082c7014e03fc19f824715fe070c7c3842b15622a34566864306ce432483a442b9f0e10ac3218a9715722e4c3ea852f169910ae343880b0faa10ac5c98aa688572a046738ab8884b10945204359858e48b413381d101de33dc1ac82b4884b213c16380230e4233dc16380ff067e08d40818f870c3e17ec37985d104f6164c2c690970d86096466a806100ca44e46388dd9027a3bd41e583d51b3510867408c7107c239921fcc33f0f160cea1dec5d30aca11f21d2c7730dd50cc6247902886431c2c50185111115028e05188d08573215c4614229931a2602111c81d0d8a1cd20f5c919124e24c48c289068387145c289851b1165036e0c9854a8147028c4aa40bd8dd6207436a40a58c8a4c1c8f7921b0d0e151c111816d1fc9028e04580bd01b623ec0f580a3014a24ac0e1863d1a7614344f541c3817a23ec0e181eb01b6028c052892b0da2022c375881b118a45845b540a5817a036c0f580a30da223ec04586eb10361e843d185290452138c0d580bf02ba046c0e882d7014a2c7c34189ba814b06ac29480bf2366057427180a3014a0df48e2892a8453036c05e81eb0146070c36888fb0116092449582b90c7a0ef431e86d1059e263c11442b984921b4404586eb10360cc48ab88e509a610820f5c8fb0386250c04583210da21bac69d81eb10360ae41d28a6c8643036c05e8529017e0c841fc81ab084a05721fcc0bd01b623ec368808b03860c847c78943125648441ded01512810cc6368808b091224a480a893e8643067c4a442b996d622e20f5c0db017a1b4404586eb10361fd47a581ea83871b4447d808b0dd620943ca80db017a070c05182b9077a20fc19883211aca1ed44a086d10dd6206c26990150326108441e4321908a248c46c819306410ef606d81c30dce0fe215cc1c301b623ec05e82b906620ef4286894101161b4437588230f26134c75b8854877b028c49542b98ca2453a0e1c8fb01b602f4368808b0856070c198883f1e960ef40be863f1a66306415c43bd8da21bac40d87a3103222bc433826105e20b5c238894b0f69070e22080bd01b6070c368808b0876196c1de9015127110ee05e8f8f125510ae045842b066210ec220c63f129110ee7a5865b198a22bc4f543318ca20cc2215c1c304910fe60e985290ca6012485c83830c0e2e948d393150d6e0fe2212c169257a04da1c6cb1708810cc62718521166a447c0da894704c5070e2718b48830717f40e140db817a036c0c1838d06622544368808b153d060e27181ab0a4602fc58e815d004e04440c1803108d10e3606d80bd1a420e3469e89210116458c4f5438d8e46138c2f343319a420c3a0f5cf551535050693d804881b702f404580db028207ac1988425111e27aa198c08b0662135c82a89eb0a122d5a198c08b018e2d5c28489eb21fe2d8468d41eb8da207ac17586eb1092206c26b84d30fea0cc44f480c716c23d5466241eb90f2135c26988e911da1194063828f16c20d745e5848a8283036c05e808b04923e3c1678141124607ac489414189a6050448742cf92ba134c114c8ef05ce23720a0c64113e5036e05e86d10116036c0a08d3d0452223c8b18b3c84531b4404584dd018e2d5c5af87190e2e142452b82cf167a41544a88843032643142c991068283036c05e808b04923e3c1c681411496022c06d8249017a3e3c1c68141085619040f589eb0a2a248a0a0c6d10dce0b9c46e8229028233f2215ceef1036464446b842188be186a167ca8914ae29aa114c709131d07ae320851913d5036e368808b149a036c43a8d3d1679036e52680bd0da2022c7c786e9103607ac59e80db13ae14544ef41eb81161b4412480bd1f1e27c4373895d028208a447741418092139c0f4860711e6077481b8e0481b71b143ad90150a32276205ec1410986036c0f58521059e02f42108b2b120110860d580bf163a05745d488f724c50e9631f8bcb08e605f2167c8fb0282036c167837b9256132449b42cf83d6130c368808b018e40c494f8ced0d72) (ReplayFast.packedGroup 6 0x34b2113c035044a0b1c2e942258b2622ba0abd04d030a10345a140d580e63f8204ec225045a318a003c007148201d42ff8605058e001c233809d0e4a0cfc06a8b0d00220f247c883470ba5035601a80ff05f2049a04ec00700ea18142ff82c7013a3e44586834700220f242e98a40813b01d428b80070c0a17fc01a81d5115e005c1e48a410c0a00d40ea8017257a17fc5f386910e4a367c3798cf711220274057870508e62d72057cf351f3d027684b80d3086a14ac5a1400780ea18142ff82c70e4a02742618fa31f0a212c35a8f91006a001c19f833903660754457901902ae005c1e480af01aa2f8422884351bd238c40f980f5943623f206acde901aa404c769843f01ea05d60f98c7081eb31a43db8e2b1c5a31cc71b40d581aa07cc56a40d59c1603d471b40af8986367a003c4c31f0a1ad47c88035058e1c947d1884b0c0a17fc3468797212e0ca40ea88af203203a467d8b3b002e2c3c1e48d9f1192001c06a85c3089e2c8405782891a8632946a68d131a8a1efc0388c3c800f130c6cf843f1bc232fc6958c531bca089c038849502ea001a04ec09d04570b1c73e409d858e027401140af9cbe333c7298c6b1ca201c42d080ae83d7396c6a682891bd90356112822d0456387204ec2c700ea1c9437986050bfe224442585d1006a03fc13d8cf703aa22bc9268017038a425c04e80a19a0a26da04ec3c908e64b7420c80d30d86116c2e9854711fd01d606a82c700ea156c581407581aa109404e846109f607ac212855b051a0284031806515fa19e403a41eb81aa109430a86130ada3c6c27d809d08c20b1c015855b00b64c84146873f03a216442c9883d066e018c032882d1f5e1c5c483843d0cf2462440985cf15fe1b2c75c84412176206c3ea81ea88832a941b18a74884b0b1c3b841c38cee315a06ac42503860352195c99d1679070e1638b030eca119411a830504b201942a0902c81ab11041638425013a070c19588750342045401a80b501aa074448387ad08f24c643c3846c88f315b43d6846d06920062236c4611db649d40458a75154a3bfc56c40d5884a0b1c19588750386110404e80d510cd0cae0e1809d08c21104212832b08da022c76d446d95fa162451f432ba45a02d4053809d0882099c91181c3084a118427e82c70dc20cac0e88baf0f4e116c10c87ad0f562214509890908da26ba195c0d51d0d070e2128441058e185430981c310ea06841958115a2de0452195c42508821854309859303a6074404e846109fa204c6cf8a408387174404e846109fa0b1c9168267175e116c10c87ab10ee070c423832b066d070e91680a7038611e45528f65114111e623c87d70f12255c411903d1261110604e83170dce1102215d1dd1601109604e890708560b1c455842509f62c0c3b2823504b20194592843a915f24d41cc44258986027421248ab8856027418b8593248e1102215c42b013a2904445c2c7084110ae16384c3013a174421586e7248e13ec2c88b030eca06dc84b823504b23d6c35c896300c209ec05a8a4f12a222847dc888a91430bf443b90d916792246163922d04ce490407782b4911f10f420d484f9e9a0ec2409c27b016a204a425c7e11f6a0ce2215c09d062e1102050c2c701161b9c2ad8b0301410276215809d058e1b9c3e0c55b09972c0c26544cf858e2c0c3bf84fb1a150d2e5178b3c813b0b1c215808b0dce0d2c26787c1036e02723e0c2c7111e0b1c42744cf899e0d2c21586e70f8206dc50684fd0342212c309859303a60744163923b002a039c08a827b1026367c48644cf869610ac37387c1036e283427e884b03a606cc02886130b22164c0e8884708ea133c19647c186960b1c43a87c1111f2c0c3b282350ab2379c12c48759a161e5c19b47c19096074421586e70c260b1c1a5809303a6046413d8a0d09fa204c2c986c5175e11d410c87ab06560cfc94a89511b3e28a45058a2f028e1f02195c61303a60b1c0e8811904f6283427e8093102616442c9832b1b3e08cc12c8539108b051c76c434b858e10ac37384fb16061d9411a8259036e1ae47ad827b06960184339d2cb201d0d2e42582c708561b9c27d81b70eca1ae405a8b03046a096443a81d31e2201947ad81d10116211433983cb111e0d2c539488f8ce60f4c446c63f1d1d222e5949131173121e62e9897312ea2ff243ac84b058e10ac37384fb1606425c3b2823504b216440328f5b175a2c8c2e14867836e13ec5068857858e3a1a427c08b0dce0272425c42b058e022c9238e8090933de45214845a4762d043708845175a17143889008908f48b40748a5e908b1b844df880b04b22eb4811483da45a099c37080eb05690ef65218a17147228c41de8a08905b018c0308085062a1dfa409c5b30f4d202e13387a7938a00623cbc117024220b2195d09703a2099c3708475056210d4295832a8f17423c1a581d107311dc6390873fa642300a385c24317c9051e0a38a288dab2864519904714151ae613f82a38546043a349cfb5161a00442398be120e50d66390832906b23e8c68543598c1e07440e9823504b248ec00a80610652425c28b85910b1a164c39086f306b23f740738b8d021e09ec36186838a560d5c21a46778ee237ea32dcc61192e1884646463fa04a291230dcc5118a9066603b819887a734541e945e787aa357a2e9ce6d1dca))) (q (q (ReplayFast.packedGroup 6 0x36f4668883701a9089e43c897883ef37946f68a2d1bc505860038093028e16342c885fb02c2083439091890b26074c0e8923b03ee03fc0d981a10dfa01b43598415156a0d6a0fbc1470bf62e441ac815682c32cec2ea82ff2519051e0498269000e1c0c30a860f059215d436c918924de025c104912e81270b1c049411590de192c2b7881f0baa176c93f845113723cbc3d681471d0902ae0438c88812704540b080931002001c0d08071006a02d405581d110de1e2c40f8b4f023308f410840ab812604540b0805d10cd024e16380ab022a058400387030232024c08b827b03ee0cfc267833716061c541558a0d044e299c5ac80f4844f017442b41f78156024c08a8161000e2f5c0fb856f0c96299c11341f797ae046401a809300ba21d417c81d5002e15f40fb828b1f8a4a34115428b9802283476d428384560a2c94640ab822a058400384fb13722c0c5eb80ab0ade192c113cb75103d02ae08a816109f61c9c0568035014e001c4dc84c300ba0e4c11381d5002e0f241e9888101560ef40fc834a84572c1431942278e4e02b401a857505f2075400b83f903ef1b848aa416787a624320b0c2c91e5a326c16186b504fe03fc23e4115858e04540b388010c2a074c0e880070c2605840d081b7247601c4506827b03023c2409341818e06207c2ea83570b4d059e08a8161000e0b24390833902fe059c7d086fd0d661ad435886d908e60c5478f87f90476164431941678e4204540b082c90672001c381816703a216342c88f6f065a18cc31b84510299059e0b080070c1e15d439082c9067206cc07f922d0d250586003808717ae059c30a808702c203fc7c1860f02cf20e42ea4161a45a3e443f086bf10721754318925d0c1d055e1648721067d04560038703058e045419f877f0e42185430984cf03a20c0c23a8211103d045616380070e062f5c08a81570c2a184c40f81d108ea21d20abc2c717223e0c1ac411597ae0b1c0038703022a185430984fb103e0744393847507f10456163872117221bcc1ac85fb11220fe2069d0910ec60cf203ac5931b3d001e03a8007013b0b1c392873e800f01d4003809d015f0b1c392827f0d6a400c05681a1036e13ec03840ad858e1ae419d409d800e0b1c04e81a1036606dc07f8b15141a08aa04ec27b016a00d400382c700ea1c94926833b013a1f0c08b8875015a02bc50680d305b2115c2ac40d38f862834392926b180902be15587c309fa3a1c1f681d105f502b615582a704a2094c05785c70d6e02b2057c66b118102b62e487af0f4d027603a8725249a0b1c19d827b016a03bc04e8517015a02bc32a868902ae1eac069811508a20b6208ac0750a2e0b1c00393291a363a0403e89b1147228fc510888707222822069c2c7015e02b45ed8114815f01d4392809d000e02b428b84c3006a308c8f586950aba193c5d388af07da0f4c36a40ad80ea001c05a82c70e4a493419d809d015a145c13d8035015e034c0b08e810302242a069c5db22a616f406989c482c30b1c08ac007087502be2e491eb0d2a1574327845303aa005c1e240ad84a609ec01a87e117ce0be415483050c9e45143c59329134e42ac5aa409d80ea1c94163924d000e13ec6518be701233a04638807383ee37a2003c2c700ea1c9439f800680e33e9408a4007800e0b1c2658007058e01d439280711f4a462413f826d109e1d9419d84fb03420452038c07524fa1a4400382c70e4a02d40398071013a055c0778090813b03a404e4091858e0cec43a82fd02c101c603a827b016a49f41638725012203bc074833b10ea0aac03885db01a62714057407180ea024407782c701d221d4392833b055604840398035044a02d41288b3924fa425c3468007062e089c2a18559106214c42a0843f015a01c450d8a09140a27fc50084c90cb502b60b380ad0c3610ac62c41679af6059c6d44227806a089413d927d212e1a343488a0d09fa2d0c07a86bd0b9e18443418f1081eb00d47a186c31f3e15c40ea409180ea01cc01a822524fa425c3488007058e0c5c04e8117012213ec2ed85431062034c5a1854d01ea37041138d271b1102b60568da8813b06dc19480ff141a0abc2f888c8812301d40398035044a094459c927d212e1a343488007058e0c5c08b84fb0506024416d8543164610fc04e42db858e2c8c21f807185b601c403b8cb485b739947418c731cd902462a1831706de2d0c2a68b23087e315c16d80ad1b4e35ac68e8dab1b5e32cc6d18091092e01c464c428380ea001c163811709f620c42a1868d0d220c5c0698b430a9a11647ba81650506286c2e18a0485073704113c07703321e043a3803f00423992056c07703321e043a3801d007e0084660407380ea02d41288b3924fa1a343488007044e176c0698b4300e60a0c056815706522cec9124157858e1c9419d811702ae13ea141cf4d17ed02b600380750d1a00d411282270bb6425c1288b39058e02b40db80ff090902b666a8dc1086a399473b85c308d2108c44a4073a12e176c069827b016a00d403a825116720b1c39289d1173a0e3403980ef01d20cec15589c510163d0c056848480e70a0418b82b5055e1b8419483cb022e10fc27d854300e602746e08d891a9211a443d409d8506027461980d5189d01ce20c8c49185e30ec62280730e55106616d8da903321e048068d7b0cba) (ReplayFast.packedGroup 6 0xcdc831809884670ebc30a85930fc2425c1c888390366174c4e38840831f09ec86780b5165901f603e80070526001c03e818184ce488c91691c713da02d40df801880fb001c7c3823300fa0b1c1a183a90c2640e40c0918904fe2f5c136818f16f60d641c0881f22d211c41de86130841063e5eb90390c260b6c0e99169031e1e2c40f847106e60ef68ef8a73146a28fc6538976831f45a4309886f07a6477c78c888c830308cc1d4807d0c260d0c1638007006a09ec0c78b7b016a45a41c08b411b323c641668b4f0301063e01a8613016a0b6c8b48f19031e1e2c5a783730301063e16d861310de063a16dc39305b50ea61d484888763115411b82c7000e129c0878087034201b21d4c007075215b401a827b03a20b721d4c34300fa1854486839311150e068b4838086e7184c21d4233858e08cc011436f944e049a119c07d04660b1c309903703e908ce03e82c7000e080e05a80c304f62c1c59682dd1e2a06fc30a81f481ab0f041d7407d800e3e1c39282c7000e080c03e86e317d60ca43718ecf05264aac448407d8e4a0b1c0038343046601f419d837307860efc1b7827f04da0d64788861101a90dbe07f80c3016a45e400c81d10c22044c4864099813209fc36086b52119026607480ff097101f611980690406001c1638b99231200d403e83bf016a48ec7888a071ebd01f61638203046601a45cc9189006a09a404c80b500fa0dbc9658b050f5501f6163820304a608cc034809908b21a34417843b1d0201f44854099858e080c119806917324624128803504d20d0c05a878b0ce6094c7ad8099019d0e4636f8b070b9d08ce101825304a20b1c036812104660e3667d9189076108ce1b9820306861c94003852b183a2d0c347890d07261a4408984a5093a030c05a8233166e0e0664f83c686e7080c1a187250a5630745a1890d07261a441e9436f80d2115c9658bd90f550d6601c9206852f04841c08bdf0981080e39282c7000e0cfc19c8297245a488c13380e1060603fc10142978e4a0b1c19f8343067205fc14b831504861a6c3278393058e1c9419f8359004501c60388e0086b303fc48683591cf90a5e392833f067205fc00382691066462405a80ff01d20a5c1e18455077e1a647888610852f1c947a990f717a1080e37182b5037e0a5c8678203138a4294766417586ae05d4038435998e20f7c73243579c8e31a41ef8e3e8697340c1cc433d8bea178c57b42338466000a196c3490fd20f1c34a9168861315842ac853508190c1629a85331ee90bfe0e28d98859b1eb4402811382260b341f183dd19050bee381857505bb109c351801885b718440b342d38e0615d48a14113859a3af41ef8c92815b194434f83e70d35001e05682c70ee20b1c05680070226156c3a74113800e0c2405f82c7015a001c916827f0ab609b40d483371e9a044a056c00705a61c8405642d385a6001c184872701590b4e00382c703524bc2166ceb9191e0f8476d42c380920e4a056c1a9017e02b2003c343000d0aae3328fc3161610a2145c5db17b62d3a113c1c7247e17520fbcd5d0bce31020c7c3d3030318fc747808b1091055e84b906a822b10ec48640d588422432057c7210b75024e359835a80e3315c1ef8df8807f0b1c39f4007800e109416387c0800f00fc03880af016a030c003864901aa06cc0d0882f0125035601f8071015e02d406182c70e4a001c324833f0676024c33386650796045406a878b02cd04564198bd681ab205440f857d03a9024e1159019160a299c5b34071800e00fc04982c70e4a192406a81b3034220040388035016a026419c81150c221634417863321ee2ee208ac6490cca404a04cc2c70c921a3411581c120320c6404c923a81ab0b1c3928649015a0cfc19d8035016a1a3411581c117ae406491d8833013310545a740938c0a0b1c3928649012606cc0d080d501fe1bf4358882f0c6649bc04c40d58c923e447c986bf105e18cc04ccbd72025024e30287250c92055c056868d006a02d402cd019045500fe02c803f012609a40038703058e06cc0db81a1231200d405a80e901fe2c141668a0d031e074443780990f1604545a7820d00da19bc40686e505fa0aba02cc093030207dc00382c7231200d405a8b05007e09a4381818f03a2192c4378f1101321e2c40f8b4f041a035402c85bf10ea13ec3b28b2905ba153474080730433311c637850118e907de1638ccd099d063e049800702c30b1c8c4826924de08240b04181858e00fc651809317220bfc0ab8007231200d405a8b0501aa49bc180826902c34b2c1724147a51a18ca06ac64b10de09643c58065225900fe163803e81a7176c2d78b4e807f058430981470b2216340e981d1012609a4003923b0302083401f81b3034201b433784150c4500fe00387030126051c0e881d302c2184c91d8059007e21d202cd189031e0864882403f800e051c0b08613012609a40e981d1247606043819189102616442c685930afe130c27d80ef0a8626e43938b030eca2ca42a680591742034c94082dd0a1201bc63883170b320d042e99189014e174413480070e0607dc06a85a706b6100c4bd81db044e008401f87450e921da41b98503145a361c6698d451b7e04f41d442279a8639ac730883705a503560fb85d308b60d5c11381db01aa279473f40d581aa2c6c73640d59a86)) (q (ReplayFast.packedGroup 6 0x177223cc6470c8625f2239c1d108d911c64fc869a88db2d045754387874637fa147c387051d11a6775913e88cf047c3cd4059a57a0162232c5d110de022a22dc9e105d6229a173c2e710fa0ba44d44459a17e2e4a227c9b5148d11068d8873485cf0bac1738870887715941de44338c6618d42bd8416885721b417d432186421b3444943218d8a2cf43748a4f0a1a2074190408180a202041f04427905e18ca212cca91291107e642907a88331a84101440f88ae44b21f3c6cd0da2260a1f1c6650aea1de21f0c1250b690cde19b88f887bb3d641e092ca87a31aec21943c3989e1bd46e743c180ce084c4de43bf947e101c50443bd86d6430495c43b382fa190c4ac43b19f7a4c6c5bf43af9672322a1d6cb7b0fd2188a1d4c51102a10e36294823284a311bc12841cf96f6073c0f6c01703d906b61d4838d03590ea67488c7b07b23a521c6c3df07a231f21c0c64310a108160a8896b07ae08144cd437d9d4a3a4c1e88e9886eb3e9c02a8061026d081e1ba864d040d0dbe03590d686b711ac891434d8b3a166c6f940938aee024c2e2434b8d661ac41ad41158af64afc08a42f1938227bc1788992868f009c084816283db15ec0f642178c5a085a19ecaab20ee2a9a04cc09915ad0cde1758852865b3ef443140f781ee452c1968ebc81ef3b6c07b8eb8865b0f447644315876a2fba185c351076644b2184cb1309aa128a17fc5e50b050a5e27884870e2e1bf2141c9e911d9094e775834c84a32c143328b6484671c0c3e741a184d247cc95f81a084071b1c7b641cf878e1d445bd806b039d07b632491330c4506ce0988b7e835b32041ea8e9a83431afc08a91f2833b19c42e4418f97ae0a0a0c0c211028d059e0bb8d8c82af01b41dd83fe829b309419b4115882622ea07fc6c70d922a6207ac0f50c8a190c48a40f5928a191c48d409d860235d204cc52f158101768c386ec807f2b842978ac8805f461c3754007805e01740038727007d0176017870f007d001e163802f000e017403fc05b13d9017602e809d005d0176017800700ba1dc41a1802b26420a340e8882d247609a48c480150d46040c03f91df07e60cf203fc613144e3a1a02ec02f0ee2017430a8e80805f01fc824802e80ff00bc7c5802f058e001c03f80f50092181404c40f5805e29dc0038f87005e06a401782c700fe11fc00a80f5066e0cfc38b80bf03d903d601782c700fe11fc008801501ea299c05f810f04be0c2a07ac02f058e01fc23f8011000e03d413f87e10b22184c436810f046e426c18540f5817e00ba03fc02f00fe1a92056c34b022501fe03f802f058e001c13481a9017e0cfc38b91bb02b901fe01786a500fe327c01782c70e4a09a413d91f3006202b42398bfe815b1c947ba8bb1033901fe017807f0d49026636d8c9a80ff243413d834704d6075401887e10d7e09b4134807f0702001c7c380070c2a053203fc02f02ce185430790dd107206b410a8b90805f13fc01781b700fe00bc163800709c63b3a03fc02f058e2c0c01781b700fe094c128802f0e4e0b1c003833b09c6045c96888c080ff00bc1638b03005e0b1c003807f09c62b8a03fc02f058e001c13d803500fe08d4194825900c2026478a84e3016a045c81684b301e9026680c92bd0e4e138c184900e80ff1d94017c2c70c3e00ba03ec7130e221c0c02f9257111d00be0038f87000e00bc149802f0302001a017c07d058e026408a87250ca200bc056833f067205fc07f8b7b00fe1d7c34d407f80fe10d207fc07d022a1c94163802f0672194419f817f01fe462418a866d0d3503fe1638115005e1c9419f834301fe0ce47da836e805f026403e82c702ae2dec017827f212e063a017c157022a01f4328872501320d0c017803516f610d4112832c831f0d6421a4157822a0264163800707863dd4090838d022a0b1c04c800707863dd409086df006a09ec11981d503420bfc08b411581320d0c03e82c7022a2dec0ab827f0d7e0d6421a80310c2649d45864157858e00d45bd8157069234d43e34157858e10d494a8156822b01f404c82c7000e0f0408a918904fe1afc136826b06b247cc78880310c2a24341e083c3086a044c253810f034206cc20f867113321d4a08ac007022a0b1c1014115813201f41638007022a09fc3f090970d7e09b41ac843506a22dec7888615121a053686d83b10225045603e8099022a2dec84b8435069245a41e3411581320d0c03e82c7000e09ec01a90970dbe08cc95e88af160e2cb421a8d99095a3d5c08b864d0155026603e82c7000e0454392814d067e0ce404c86510e4a2fcc34d414d80fa053408a87250ca20b1c003825104a6425c0c7918904fe1b0435a829708e60cec04c8bdd0fca10d41b9c5930c210a5e1288725052e3dd20c7c34300fa05341638035031e074491d837d05b7174c486423384f63c5405a80f4831f18440c74115829a184c1638114831f327c1cc8166829b001c36f807d058e08cc392873305b609fc01a884b031e004c0e283910b961a34335814c85b71c9400386df0d7e0b6c0d080991096418c2e742db875e1afc392833f0d1a123a119c0070dbe0b1c119827f006a063c0e881c5037e0eb2119c2c700fa001c36086bf04da09a41d7827b0c2a074c2c98f1125662a44209840f0466001c36f82db24b24c7419b853d01310b6e003870b1d6a) (q (ReplayFast.packedGroup 6 0x23c7a282030aca29ba21dcaa515e610ec53a418f9f8a063a265cfdb055d0dc6003922306e20a4a10ed1650439121e36388d2889f0bf4226c5bd0dc22ed2217c6dd0e3a444c37e80ef01ad109e7d0841189f2001a06bc26701ad103e38e860b0df507362ba81cd097e15221d9c635235d0ea62278afa872304ec85a437181c21dd44f381e51cf50c8e324842686034c3c45f42cf88aa0fea155c06700d219f2128c06b04860f142e740bb81760dc210ec4eb22b603047c785dc834f15d415540ad8bda02b417980a30c9a1c0c0508b51015a0bcc051864d014215fc0d38269040e497c02c86691915069e17980a3022a02b432680a10a521c0c2bf81a7121a3c3c05f92bd040e406402c8429099628543458fa71e3610bc1e941a785e6028405180ad022a1b9c32687030afe45940d38f0f03424af480c805908521a2c8c3821d09ce3b6c16791b70b0108763818250816714a405942078a52013c83841a78a52013c83240ad860202840568f8f22ca0872056c323060202840d582f301461934373857f236a069c20982071e66243430a8f1b0159069e05082f301460c0419181ab0ab246d432685290afe02fc0ae8187257a016409b87c5034d0c8e18084f50bda15fc3738615121a0bcc05184ed09c602840d5864d064646d4457438f830e1502191cb870bb617c2185c40f0c450c0617980a30c9a1c0c05086e7165d08be2098018816746d4059822e85e715fc05082f3035302fc16381a9042a2c3438b894c85e702842bf82d285ab173c1f585c685a702fc16381a9236a2c32059c12b01660572143c64d08222e1a0b7c3b70615059e0b781671a2505be0b781731a9909ae32887251ee1092e1dc83fa845f40045db820f00310806411879310421cf405241a78ac22dda0b0c48714e103460d1869a814315fc0688b6f0142034405183010afe080469e848f24de083c46886d10dd60ecc40d87f50c3605840d382868403028441f80d10d8e080412586d10dd6206c41287a30f2a09ac321822f0eb509ae4e58d1705ad092e050883f01a2267c43086430a221062100c0d1014225c4368820082c334f40b0422f8752422a100c9fb10fe190c2888c0a834f1484276838f0be503462f683010142028c2bf81a701a2199421493230c021c5c34c826b17ad034605091870dd6206c3fa80d10e122e5442640d18402461c37588250f2a20843c1867f0142028c30b88d111f625044a7885503ba14ec0c980d10f6a0c8c22482f3045e092c3fb426b891e40647cd80392395080605083010aee028a0d3c0a101460c042eb8fc30852100c0e381a704d6080405080a309b61bac40d87a30faa1e8446882d5128224344738ee9061e09a449b82d3125509ae05088fa834f10a47e185750cca193438185210e4632ec0d3869b04223dec12a8589001e004c135907b089a0e446f345d7a30e1bac40d88210f0623444a787d50602243418786d70bae24aa32ece9f0b4237d22ebcf4b126d15861078a7c814317b426d90790141136e36888d081430d0c05041618766136c20c40a192aa02842a3857f02c10ece38383b2814315842bf889d0b02058405045818dd6206c37386c702fa24ac66f88d10b02239a2bbc5212585158618088a5000d0c062bf891f0bda0c042b08647227634f420c45618c8e234436886eb10361fd42c5836b068624aa243cad70b062a8a187c3670aed0c06180891e836b06940da43018bda0c0418786471a7a106444b889f0e621b44126865c861f0c0405186490e062e2c180830f1a7a175a180c5ed090e1b443238ff90ace19cc1a18647090e1b44375881b0fea162c33b841906d6001c39392bd117a09a41638765036e13d493783012262158233bc343061d19ce1b68419014221da243c6730c8e227c24384188ce7191c44f841910c20ba4163866f12d1121e05084868cdf49bc247466d86d6465223dc36b08f519763238bc08baf191c20c40bd8d8a02f4350875484771924033823b084d085653b82148a77175c8d042f58c960bd21f1c60107c50cd63938334839b1c0c0e643f587ea14ea17ac06b05e9196e2698fba8c8b191c3218a788c7f0b1c581463586d60d9450c43ab834a01a42ac818d0e4e0cec0d28f748087010c1d5461b8d8a1d6a2f8c3d3021a3a022f3cde7205917760d583311639171628c84d506c617122ddc5bb123d038e07181c88b97293447a45c98ade192c31b8b330ba91716362875b103645cc37445c380d61d022decb9d220a2fb42de4259973609622dfc1b10a4632f22ded0a9055d0d1e081834683c7078c0a345bb8c8a25622d3c38b06f22dda1f8c3f10aad166e0ee8aa2837306dc2af41b5837220ba0d1c1a3036a20ba2c4c7231f8a3032184c30912d511f638d816303561ca2238c47d11a1015e02b812508e115de26a8fd68a8f151c4734419883205f22a3c2e910a90ade15b93268a2f19942148fc3038e12fc2e444fd8baa2d3c108806b000913c696b92bb07f50dd619f8fa700620dd226ec2b501de33c2267c64f0c0e414a0dec7850379132e5bd87510c69130626e8b5e894b0bac3864497816a1fb224ac2691eb20f04503448f84d20b944de8a06867f4b4c8c742158d4a02fc0d482c704da0cfc19d821504bf00c412f43e787ce1262244d0f924510f9e1f3817c890f20ec46340d38bfa034a23ed2030ee6) (ReplayFast.packedGroup 6 0x15642a4826704260c6459d89bd05ca43b42478ef5231216348584319a23e1c8c2ab85230ab2163c38c869f09de152413384bb0ba2142441f81a3047a145c64f8739063218041fd82ab079a43947e443199466439c520423d8ba21b1430385f90632346c8424213838208f42ac81a3042517761348c8a8b1f40b42d8858e889709a422545d7857a3a022d8d02d037221922c7c00710c9158e6cf8589049e15260d180a28a6f0f3c1c986110b5e367a28bc5590106041c07e8fa510c620bc05144bb8b622eaa240c61901e60e4c3f485930f5903ce08980f31b3d0396072848081e716248058bfb0db611ac07984ba89e329a48738a7489cf43f43f344b5831e0922254c86f2031063e5ce84a90576063c93744af997e334c6188c7319a112a637082c120922ed2226c2fd057611320c7c64b220a001c91682bb03a602542399049031d0f0600a8017229e0f0224ac01109fe1c1478d804500ca3edc03e40d581aa0b72246c4e90b1d0a5e06383ab052d11de38f8ef688df1b648ae444f81de049a214c6d90c1d10061658ac487ff1b6422743d38ada17ec36c91551f6601ac12083c521390a4651186d307da28ec5198a41148e159414843b98a464b0a1d5c6c11f210e167ce88f086330c643754327a3fe367c8d4810b06360f0a18cc6cd14750b0e32787230d2a114431480051da1092e303864f0ab61a6a0e6c715256d033e067904902030bcc05140cf803610a201fc01b03821c8c01f8b7d053a459c2678494807f1c6408086070c02406401c802b09ea0fec00d81cd193e1c8c01f910f019e010c34d882f02d20f32067c1cd257a327c0e080cf17ad08c67518cd882031c4c38c87230382177482987f116c63dcc27a8100845331d42808c468203199c134872310d204040da85ad010a30841ff84a9095e1b0a0dac6671eea06d404e81870ab104062f3930d0b5a0c6496d8101075508460208418840f180431786e10a2d07360e08495053900fe00d81c10ca200fc80c800d00220e140188435087a442c38b869b17ae2924067c66f04d20b1c97687b10365006e0e080cf003619441039019007f469c303856f16c5006e16182310c92073480c8035001a070400d821117ae0dd411e86ba80370b0c11881cd203200c401a926f04d2006c0ad8d7517620c9c15e8b7e803707340678217058608c49379227203200c401a802b0072006c008800d03822e7c12585090a4e053c9138129023649bc38186170c1618042e8803f057a09a41e784e707f6044496b83b9096a12b40368ebb0d8602242b1824704520f4c4ad422995e2461c375881b104224943ea87a10f1e117c5938505088610041148ee7152910067eb83450846337201fc60b0252046c13487030c021744237904901ce1b9408886c30986158c01f8af1091a1bbc40d87a1124a117c282403f880200fc21287e2880310943f184008497046c015803900222534125915b0c1614dc30085d102164124278856308ee2bc453f8ed9091b42cc55e447788ee0f4c312803f08032a142c291a30fe50f4e8c384251e0d092e863810b04950b0e93d80ce842f073480c802b0072004406781c1042e1c8c5b1840110d2192426f8a3d07f9085e82482310c92073480c8035006200ac01c8011019e085c16192910a2e10041fe869509ce0f32161c10b0801085e0e69019006a46240e0821117ae41620e6c0cf0c9e181c0e68723226e17720e6c0cf0c0e08c443781c1039a169c5eb82170d31073611880cf0c0e193c0e0886f195e0de45cf81cd0cce0b0c38b869f04be2f8c064815a8587181c43780b9195d073634a87170171033e1618231019e175c0e68665261107362eb8049203200c401c85d7058608c41e98049203200d40158649019e184464f81cd0aea3f0c91c8007097e105c6f890f70e2e4a44079810b23b612346cf8a0d1089073680c8611006a49bc13f8efd0d6a07321e9c2c3046219241e9820720310f4e2eb80488587175c02485230585033e06785230e4617743828c1d058740640d5894c8463092414e40cf819e175c32881c116c6081c9759018819f07045b180cf0cd208c434c40cf83822d8c06787170bae012480c894d0e4a3dec34c8667218d033e2eb85dd04921cdc32482c310de033c2f8802b1f86327c34a875107a60fb42a48ebc8be3192431686948bbb07041088bd7053a19a432486968baf175c003871d038216b47cc8211053a19a44d645d780c63e645ea44cd899a437a220c64308810bd640f82f517a9173e1c1856f234e42e4329912d00ca0a1c81784348b7b03040d58b1c896703043bd44ab895612cc7a1458f8db61bfa2c4c5af17b5078e5f681e3198d16062ad83790382125c96d4577892237122b8c929049a23b2072cffb01c9159e1d885590296233a2b0cf030a7515265198635141514ee34e841688970b7c11a8c8a8467148411943c1878204c47ac44498896112473840e39f4a00d40e880e3049d113e2fd86fa831f074c05a8b4103a2113c29d8181031e03a4181877e8a7706041de8a36885f10bc7d24143828635cc0a18bf919d5038e35e86b70ae21b8c13880e3003113ae335845508ae433430844898f6237c42a0445b8e06192c5e342179e1618ac10b92048877182416243bd837e331a101c6e104a218042c7408f8876023c2b3845b077a29ea047c57f0912))))) (q (q (q (ReplayFast.packedGroup 6 0x4b42a9854f00561a6c5f3801d0a464b7c04e89671be2106c0b380a3184a3e920b3c9c914f5050e16f82e304ee1032029c05301a104d64e485d3141504b6068860726421c8c27f8c1c81a3193c391869f21963dec09687230c9e034434f85530aa20ca419a82c300bd04b6391864f01a21a54865869f0aa615447bd81b1066a425c09691ca81a3193c39187e50c9e1c8c0158694813b193c30280d10b2e1c8c886869f025a02743f2802a825b3fac02f845124ad034630287230d6e1ac437c809d8aa64562029c607000d0076391823303a6014c00e84cf013a01143918605028215bc125802701a243dc0e88de700560434081923b231207b442a812d002a105a096c08300c204bc6f38143020600aa029c01d099e2434391801d0c9e014c961869b013a133c06885530a9a148c60d856f21ee0f2c2a185931922443c044882f000e04b431688fb0ba609e415e8327137a0c32096d10f078605b4327856f077a070c31b824513ca04b413e85d2825b46a410f90890786462407d82bd03ee049c92491ff064e07cc1448a1b12d9049e0a187fc80a71c8c5be801d00a601c632785b480a7147c00e84cf0e46306c068856f21ee0f2c6cf932500e20e546f38541030e209c02940f3899e001a04ec01d00e7193c82940539aea07b200ec01d001a0044788401d8e4602742b7868d0496034403986070bb6001c30285f90c9e3ffc3818b511f8a185c33f8053024e09a46f882550f62158403785410bce001420b86e5002a0af409891891bd2174c0778a2301e6059c22484af045a1e743ae87430ede00741978660824f02743468bd70ba90276039856f0c9e165c99287f080e715bc3278fc501a21c0c3918fc30c6e2d3c333868d0b2e2f5c5f3825f0b02085c01c87ef013a01b47ba808716fa09a428f803f0a823d844d38c371aea2dfc656829b1d02010457d807307d502765a7868d0c9e15bc2cb80390c6e2f5c7e2806104aa0274003812d08e503462b7864f036a091406886070fe24c945b440d1836a0914201864f0e4612042b78703049e2d448878491000e073c161859316b6138c068932102d21564099852d024e0c2425181510e5e140a093c007061a443c1be888926422fd413e8bf081a31244327870316a206d4887856f049e1c8c24083bd048a001c0e7830d0586164c0e882b709c643dc5ad812704fa105c00a813501a206b41848212835b06b45fa888881a31c8c0684127861a049c1848de914ba31aa0dac2370c9e001c30387f1099e137c0da423784d21c0c2b7824f0762181c11b84b91aea138417244b98762181c11b87030c9e2d4485484e3097212fc0158b4e89c344d41b78cef0943138c2ac43b18e0615bc127864f0e46165c2e4803f09c235d489a8bbf0d3d08de0e8870304d215bc0e982dd049e001c3278b510e461c6c29a83b10a9e2dfc2ec84e10d86174427586cb094200ec37588210f1e08dc46844eb8922256a270c0070e06193c391871b16a215bc28f85971ec204c43d8869e8923181427044819b4a306a040c6510b2617e48e5803101010fae6258c47186231b409e83ea88cf14c477c440f83ba37a21f5c8ad0746221a1e6c6dd233d0e9636683a50b450e76582823a87371c745fd43578b5a112a19ccc7903e638da197d20918f10c6612685e90c8647843c687b303f648bc84542fda06e37a2173cfc712fe00e440242cf87ca25fa166d15712790abe1638015002648ea11bcbcd129d08962cd8986842732840a8402187be01dc7e080208397156c1ce40218042413a016c64f0c0a4434016871d08ae0ffc86841b987d60d441e2849d0f71069636e91d883471b7415f86fb19563e8a0b8c16b02e235b20a5c60725d617244374123831e0bf45ce922d05762fb4524814c820f01dc3fe40f39d1a152c6a840f19cb6394c2488e58811f164c1c9402b8e46155c038802b011e18647d1800713aa148c44480f112f628ec23389b281e3001c13485671f21023e01580710426291a015c559011e00ac11b832e8057023c01582130e46155c291871909de447c2ac86550d3e133c2e8860b0c0206e443182bd01e603c457840f384d22dfc0d1813101e64b3a078cb1315f615944d081cb1399023e01582130e46155c29185090e3213bc88f85590b6203c40dc808e81e7048c167408f84fe052c05387230d3e182c30085d1099e03cc17288cf24de4b3c2758a85011e2bc2079c27f01d21c8c34f84bb01e60abc1218c6481e71c8c34f860b0ba2133c1868b1305ce09fc01a92df193e068c1cd92d7020d03c639185570e3216c434f85d1099e00ac10985230a12447c2ac86b504d2099c20780f3061a0b9c58980f100724b5c0d192df020f13c41188e5081e70694403833881e31c8c2ab85b10d6a1b0426787130ffd00ae10987230aae1c4c38c8559010603f4990802b020e03c47d2827f231206dc43192370d821ad41868639162603cc865806d08aa039456440f38c0e1ffa038c72309de447c2ac83cf00e24c841e7839301e60c62038c3cf04261c8c2ab852309de447c2ac92df2642074c24082cd044a12ec1e782cd1b3e12fc346835700e207cc50d891c84271c8c2ab871309de447c2ac86e704260f3c990831903a60b342c681d3079e001c112856286330f3c29b83930225084e10981b9000d084e39185570e32163c34f85230e26) (ReplayFast.packedGroup 6 0xb3c03940e3a556038a0a1c6cf0999050628c847a827f1794658413d8a1a259209ac579170504c629384b2825b022c19541278a1a04fa092c4c925c9048682483768233074c23941078e46107a082c57b02dd03ce32883d081ab13cc00340d189ee2b2a04ec703092a303a04dd049015901ce3278073228a0f4c1bf82e681030afc2174079823e270203ac5f9034d01ce2ff89a507a501c6320862680af0de461540538092006c0a5403da06e103a016c2cb052d00ae08c84fc803b14541004009805a007402b80530ba201d4038807900120db4015803d23ba458c24c403d803a014c2fc807101a207444b780a28057001c4514009805601e4029802d00e201d42fc85d100ae0074003809b107e002438383208013007402b8071000e028c01e839f0012335c016801d00e2015c003805300f217442fc802b013620fc11e80730d8a00f40fc86ef0102206c1d1886b1221026e00380a304ce193c1e082948057002401584c30ab1020603880530bf21744016817d0c8229c203cc05300ef1814507407380ea014c3028a0f1152014c3028a0f005a01c403a85f90ba2015c0398789104622fc9528ed480e701cc44d8363111101ce9528fd680e3014c302803d0bf2015c004802b09420ea201ec02b0012014c01e80710ab217e402b84e3013a0f2a038c07100ae014c004802b0942162201ec009005a007401e843f0836039a01ec0530c0a17e406a8afb00e6015c004802d0056007401e868d00f2156403b83bf0b2646a425d8c910ba6070c04d80fb020a07cc10f81dd187e1db461a407780a600f43468723005a193c00e825b1d8500f602985f9001200b4015801d0c9e1c8c2ae869b17ce00f40408dfb00ee026c763407781e601dc6e940f394923f6203bc0770a863b0c20e841b04be00540348cdb081a1ff409e8d9a807b01cc643801d005a014c30280d500ae0efc0398009007a164c648403d80a600b42fc801d00ae181406a8ecb15f6026c30283bf007a03cc32f8b0081e719fc3ae876f0cc6101c53d407980f2313403d8c6680f301e403b8db6813700ac327816d02e605e40bb8d711b96348c04d90eb226e42a206ac08100a6193c39180d50d3612ec6fd81f31c85035602985f9003a1a345248be701aa3f646fd40d58056374c0048ec702da00ac6e9802b010200b412f8cb901aa0024073879d0efa150c0cc83170102150c06a802d04be0074524800900a6039c083802b19721e743be819905d6091c2ac84c30e46157468c85930ba201cc02b873b0f620bbc09a8105028604cc09340e793ca3b1a06ac02d00ae0074327872304b6106c04ec06b00ca001c12a408180e6321a03ac0090056147c83d405380ea015c04e805309da00b432786af0d6a2d645d7801d0e46020409280d110ca1a7a029c07509da00b427b801d09c6015c327809d0d62165c06880a314a62a141ae84c300920cdc8af805281a3015c003409d8c9e02742cb802d00ea13b402b8f612316034406a8fd12505035603a84ed005a015c327809d0b2e3d84068918b16ea017c94140d18c9e0274016807509da015c5ba8b5909c601cc01580d100be1b0c13d810f005a193c2cb8f610e46099c34f812101cd0346327809d0b2e00b403a84ed00ae48541ca8b7516b2138c039802b14221b0c79482a2813b015c35b80070c9e15b400e87230d3e1c6c7d691ea80eb0024015855880e701cc02b864f0e46156c34f407380ae007432785f9051a156c1f04057801200ac2af405396e62ab2004c01d00a6002432787230912015c2fc807305561a6a039d1e50d35015e0048053091201ca029c1670012379c4138723005641f2004c009060a03ca004c053003a00b4298807501aa3eb429a85330c9e1c8c8688491141e015c068812d001214c42c9858d149202745de844b162629ec1188e96825b181c2ad40d5805a193c391801d0a6201d429990d10c0e0f841468533005a007429880750e46193c34d849121a2181c29a858d0b2619f412085310f3e0b6417b809d1676028c589890b23fe402c24f8bc91d4a09e40ba40758dbe45142b685f90a6a00b432787231e721a7c0428a1108c601d46099067032d01d601c856d072a2d648c5819b01a9014e32a864f0e46014c34a80750bf22f9a03ac053005a05a429985350caa03440a0910d025a01244fc80750e46193c34a85f915f60074298802b030e05644af801517922724098827b138e22620c3cde90b4239b20b4c6550e46193c34a85f9025a2e8c03a805301a205048868afb148e2b241d18c1d0a3e153455684c71cdd01d632a805301a2050488687230c9e1a542fc812d148e05a45d180750a9a307203ac075148d05a6391864f0d2a04b42ad84e30bf205a4258807482d300ac271868082cf04b400340758ab601d20a0c655025a00b400e85310c9e1c8c382805f031a001c87240d1825a00b400e853114220342096c64f0c0e1fc2068c01d000e37c405187b10102163404ec24f0a810206391864f0d29014e39186550c9e1a6a016c02b25fa014c80b82cb0059014e0a0802b25fa148400e864f0e46098c84b80810d3d00ae00e809d01a2181c015852100920202015c05301a2193c2c98723025a154c2a7802b0d36007428f8607013a059c524827912ce0b7c15e80a3162629ec5238aad06c63a4a0b3c05301a2193c2fc85930e46)) (q (ReplayFast.packedGroup 6 0x3bc1598497259a4a241a9809300a2427c0c8883480a341240078883148a0af413380070862170c925886f14660c644ea403780220af406b401180220af4133827f0dba1b8c15e80070206031c0fa84fb04ae1b8436e800907da3a02008c00f0dc61b8436e86b120920af4133800700b62f9c5f682ad0552203459d806300ce004427d827f170a00dc1918009052100de52291df1c6a363c12689a28023031c550810e801f0af4008800f0ba600440078267000e0a3402d8051006e3e940758103222a03dc02fc6110012184a028c2670dba069415a880901d6462201bc28d00b627b429c8267001e09fc0758103018e1d2c73e4011806e0af400880cd001e099c01c8b190c3e33c405380c701de20a436e86e10c220fb402f403780220af413381d900220af4066800f04ce187c0288295069e1b7413f80a701de0dcc01b805f9ce631dc1ec80ec80a3099c370834f052900de02085e315f5004600886dd0dc20af41b9894f0bc63a02008c2bd04ce0ad40088705069e06fc9764011968e0af413382b5047e001c4048c65051a043c30f80c7006e02d41a78f10801f099c00380110692409c007805f00a201fc15e8b47056a08fc24b8f8080ff0144008805f0692409c13382bd01b2187c01c87a680a30044028800f0692409c1338007057a038494387870b86338202fc00f0692409c1338007051a016c404872c80a30d24028800f0692409c00385c3168d003e1a492ed0692004c00782bd1f123c441cc4051878e0f140f289ec802301fc1aa801104ce005c1a8814100be0bb400a835311960f2c032828d00d201ac5ed89c50dba1b2c00382bd209210842e882130c222d3c0048df100a2475c0dd8e3101e6395c4e4883f1b820c6c89d8ae50336273c2e58b3c828301fc1aa835306a2004400a801704ce001c15e90490332271417688cb0dba2f6c1e580650b860a348c484210c222d3c1ee407f857a01fa071c2dd0ada075203fc0e3051a019403f83c481c7099c003861f084205040e480e31e8e16a42db89d31cf60624256881104060c447c4918901d203bc2ac848481c7072407186108393409c133871d22263e8c1e484a7093a07220a0c4210c3e050430780e381c60f220a0c2170842402c2e8861f204e099c00385fb1e8e16a42db827313a644540c484ad0cb2176c1289305171e10040329169062246dc7189189070a00d480c80ef1f7e18c473e89c90282118445a90e6842f108430f90270c2618542b685b704e63c42109c6dd0b66184a0c6c18d000d084623583b5214108061b78b0883f3104c2e741f78d8e1b244c0402d805a031c5c0400d801a0aba0f6c70504d22a2c0e082dc839f1c7488e41c38ade21bc13280048373182c88d41b59c6638b40dc8e2e832312a459c41678c1a184c2c983fa81f734bc07d8e0481ab035401e4161882200f206bc0d7029703bc7d240cf8ca61c0c9758b2e808f06d432382f30142058402388ef119a240c36885eb06ca1bac786882112761cf4067893f049a1a1a023c1b50142052c0b080471f1e0312023c0a1121a145432385270bd60d9426b86eb1036208c3d28793085a47bc02381912205052e056816714c602b40b38a9302c245348db8647120617ac0a5416782ce070c2f68582838705840568a0b02ce134c2f5865b06ce1bbc353881b0fea161a0b3c167015a243a0b3c1c30bd6059a0e1c16111fd059e32384d706ca1bbc40d87f5253105864a081610142059c05681c30a4e073c065918e839f0e248ad41c38236102a0b0c161126d059e2f68161015a0314375881b123e059c4954161820206d40e181cf02c20f8c0f68993130e0bfc4cf41ed8c8e15fc3688b6f0dd6206c336892a839f191c8364161838602b42bf8c4302c1070e1af80a0836b02b448f41b184d21d9a027c5290c9a2e1c21e804f045d06b64a4885501420104323851d04224b8c2c18ae50505067e1818b78833722644ed819314c1066630f8faf0089065e319930b0c6d0516408845312c2180c79d41418bb610d201ec2c90079044e2c98bc4815f1eb43c38112807b1c84380803d0c16001a01ec199015e3e8481b8141007a103c4c9403d8e421c040038609015e3e8481b814103361c840578fa1028a05040cb8bfb17a61fec01e878913162e4c1a189868337103c4cb4145828a05040cb87210e0217440cd8007068606b43048565033e377455584590b09066e0d6819b0e421bf435a857f171e19ba0cdc19b035b1c8438080070c122bba0cdc3430282159439086fd028a065c3658fa10336067e0cc8ade83371b1c4cf89cb15560984356414582821c840578bfb1f4200f44c441418e421bf435a827f028202bc0638aa282831c840578bfb15821c8405787010ba2065c003860b0c1205140a041998e421c04003860b17f606320a0c00708ba2be45738ad70c8606643fd878902821d3453841998b163d541b58af5137229c20a2c4c50a262e4c3ec87d30faa1ddc3ef87eb15f22b9c321858b1eaa0dac57a8a710ed6051418041978e421bf435a9082830f061c1bd418d8c7e1d9411a8258830f031c1a18cf1014505e6367893682ef4124051417583563e34060815d033e412c8de41738046040c2e940ed9ad23a1c0768d0c82df466c569416d972e10a423b416987222db20b3c6470cd9056602086ea8297135483f4073a28a) (q (ReplayFast.packedGroup 6 0x2ce7348e630a023612054cd9f07f6243203fcb4b00ef003c0054075861a03941eb82f1133614bc6fe405fa57a0be458382d4809b0b040cf814c8093192c2b7819a804707040cb401181a60a2a005c5f7017203ec2b787030dce002c0088593009201d40e981d11dd6031c26086e50d8609e40114049800e23ec48680b9000e03ec2fb80110dce184c02681d303a2089c0548257049a01243c8882524062342026c1d303a2089c054825723aa1bac410878f006e01262c98db303fd004605c80fb0022256405c800701f617dc008825711f60934725400b801601243738e810c2602e407d81d303a204ac054859300ee01fc003800b04ae0134024890d0ba64c8402291351cae017c48080b280bf07440e980fb000e0bec271826900be479a03fc0b9000e002c12b804d009207440e980fb0dce243403f8e81044e164c30980a90ba64c840229135016705cc8f440a981a616bc2154077809202e40e881d301f61c0c0d080a90dd6206c3ea8077125501360248007121a06e44f184d50dd2206c3ea804d00ef02e407d81d30342243426a85aa809b001c0dc890d13c61354374881b0faa001c486919311d5012605c80fb0e06074c0e882790152001c4868077001600dc47d86eb10422064412878f0fba1e540248d3d063e07fc0fd892b11a221540ee8289129e038c49b84bd07aa126a024c6e70e06074c0e8827901521bac40d87a304fa192c29480cf08fa06ac026815d00922562054d18701c60312024c11b0ade302446882d703ba239c4a780b3025219c2005c0b901f6001c373890d009201d4004918700fe1bac40d88211032208c3ea87a10f1e1e0c3cc8793017a25c44f1887f13ea27bc7eb8c07015207740b4836906c207f41ea85a50d5215ac00540bd921a01fc49591870dd6208c3c9885501b6250203bc0b9000e243405e80cb0b7601dc2fc800910aa00bc03f88230f2623ec48f84051281032e05e80b9000e243406580771a7a24ac2e2891e819702f405c81d103a603ec38180070dce184c01b80e3018a2f044ac40bd8172074c07d864b0ade1c0c003886f00222dd44d385bb006e2d3c36586550d0a256205cc6e7121a252405085eb008e069c05c8615015a19140658393037606ac05f8b1d1ba24a6412f87771c82208418e86eb017a1b444a941bb876624320dcc6d112e1069e48689490bd6001c06589e309aa0c3c3c48823178625c2065c9490142032c4a480470142001c05180338a4613b47c685bd035604c48e786bd072e00cc0ae863708d21564107904a8257192c988812a834b182432585968337065c015820b17a906662b7864b103e17540cb805724ce2cea0c9c26f060e0b7c170820d025201b20c8c367121905e60638cf282d7181c32791a721720e0c4d2856f081207341524159857a19ba07bc2bf15d2003a009c013041e09d487480f6828302844a4413ba372003a095c1c724c10276212875a811f04ac89a836f19de139a02fc08f0dce2434261807f0276017c007830d01460c2404e81d103a609e407180d306f904ee00786e7061a0c2472b41358206042478d89c6821f342c6ba410b8e0a09a48e48f93092e030c2bc81ec81f7001c00780a28023003c00381a7002103de13a83f680ff135403f40f38a5e1d5c3b5813b177502de16684d31ec9027e288875a811b174413283f2803f057c8378162802300240398049002240dc47d801f0022177c4a0894f11a2215465381dd0326042c6d6401f80220024039864f003e1c5c04690370bbe3814048c94f03ba2342046c1d303a2130c5139067016e2b4200fc0090022193c6f780910ade21bc1d681cb0d2a19540799187013e27d44f789d512e2178498f8ca703ba135c1c38dff103209f41d28c5b19f20e843cc80fb0d5215ac00f808d0015027e0398049012215bc14f80110c9e37bc004890d129e234442a89410bc607740c9809f1b5903ce039895a812301cc00880a312b501ce04086050e3a0a1403981b90c9e03cc2ad8def05960242072c0e515820336066859e81e71814327871d0d3d01ce039861881df19d48ba402f80fa00ba076c1bd03c1035e5728046819b0d3432e40b9801e04043248703001e2d44050409f9ef61a7a04bc16b04421d62049c00f057a0002043c22300fb01f40bc815880fb2b9403e407f89ae2a4a03ec0410dde1b9c66f899505250146404807c800315b42fe809310de025c14e85970e2a0ffc38c87111da2014402090b90dc2027c0f2800107760edc87885c10172033404382a100fe3c4205cc3b70062443c00c88730171021e38a92a7067620ac0438b54800317f400040cd93fa095c7158e0b1c5e38dc66484230c4229d204fc5fd0ada024c2cb87110dc209cc3e683b71e21025e2b685fd012621bc76886e1207e025c15387cd0b8e0eec92540978ada17f404985970dc221bc13787ab0e220ad40f2827f006a21cc00040938bfa024c1bc8051071609c4370856d026a0fd430f859500fe2d4a049c6e107ea187c1bc838b04e22ebc2b683e51e22027c21c407f812e09fa028c5fd1d0100de4ac824d11f5003e007890c802300441e6800f0bae0104485401180a20af4008807f00b6187c01b826704fe00d405a9289228a0be2028c01100a201fe15e826709b9014615e805b0c3e00dc0f381bf00224124133800704fe2b9423a8035016a) (ReplayFast.packedGroup 6 0x2401985ba807f00fc009801900fa206c36280430092122c3ad4049801200cc07a40438066004c4c2403f802600cc00c807d103a0004362818f007e18ec26c89850e6900fe00c8001244600cc95e8c9f20322c140cb400d81d6113a004c0090066010c0068019007e01da021c0010c92006403b8703031e2d0c2848043007f074401f92ec808700cc00c807d1036004c36284d9013900fe00a8119193d002600086490066006403b8009193e00fc0cb857d25d900ce05080010e06010c03b80330031010e00080770032010438180a10ade173c12784031282050c49b40338ade093c595401991a200640a0800b0066002401b894f0bc20774857931e8067050400c81d103a601dc373809b00664c7c41187931256215447d80ad128100ce005894e8033002c163809105f9002e00580a0801b004c0d68a6a8017002c000864b0dce01dc85c91fb00ae30ac0498049001a006401187290a563bb200cc1d10002074c325807700ae341a006c0010c9601dc02b8c2b217201242ba8197041a074c0e880930032002c006812b0c96015c8f98c2b0bfa42e40e88257004603bc887923b04fa13d402180331a12055a019c4f50c9630ac2fe83e9065a0672005c00100ee42e41034001810e0d0c050800b0002021c019807100ee07a40478927236e022c96c80a7024a24c2047c08f0142021c005807100ee074485c8877014630ac38a821481470034657408f81420004005803300e201dc0f48187217246dc8b1812c80e301dc03880a322c200cc12480a1001600048db808b217207a40c386ef0932206c41187d50f26247c4a0892b10aa052449b40718142002c00080710c7a01dc04781e9030d023e050800b011600cc03b90b911ce46dc04383170dde1264410882305d21cf43c9891f014a2502038c00b000200cc8db80a1011601dc0e88183030e1bbc40d87d512b224ac55789368017253c0388001010e0284060800b011e09ac8d34071816e0004019894f011625548db88e7123e19041f38569005e20643cc881b100601c4168921911a103064ac847112a902de00080a312aa2564238894e814700cc124808700020284327808f0a561732000d049010e01dc05082bb0002048c91680a70066028c03e881b0faa46dc36285470eb602dc6038f648147021c0508077001a0462043c0a300fa206c01980a101161b140e981d1010e18ec38c864f0b2a164412b80d3006e38d413e875b03ae46da043c0a3014200cc0608509018e458c065808681a700cc065cb31049234f2063c50900ee028c03e881b0d8a14a40b591611a7a1d6a060c0a100ee028c03e881b0dce00cc3628177018205e40b591b70e523bb441f91610eb503060bb80a10066030403b81d10146062c08c40c18dce028c39489511dda20fc05ed13b010d0146032870500a100ce0508009006601dc85c88a5006e25544ac8657129d00ce0508009006601f440d8955123e25644018407196e024c4a740338066148c05080a30e4e119c06080bd0b22284438d40c18a460d1c48240bd80660284051808b05322f1c2ca890500ee137c77c83fd1bce114c1c785be8067458c0198a55010e00cc8b1808b09b629540be40338142151c69e807703a607442268032817305e400540a18026252204fc2d30351026e775828e811f05ac005405f81461b9c02940479696002a019c00d08da0b1c39381b7031a0fe41348009001a48ec3b2863f195e0ed418a823522d2187405d40138066011c00989550c921c0c179807d10361fd4020857f00ee48b491182bb1686016405385090cca253c1b88b95126e109409281791255011e00982f300fa206c3fa80411ea900ce00982f300fa206c3fa80411eaa00cc00982f300fa206c3fa8041050215fc373807724460aec92081d520322f4c6f481c501da386430686e10686011c32a805f21b638540c68194808f01f4410873d027d00ce00982f3245a029c15d8041209221441a189290a360dc409289328027027c009857f0dce1b1403b80330a86011c03e881b1046121c3c988fb123e05e48db875b017218ec1c089430e062cba019c08f1282026c019409f813e215404f808f0a8615fc0d68077014201f4411879311f602e62a186e7123e05e449580ad99be036a04fd04902020ee4023405d80fa0172019c08f0066412404740338afe02e4291803309ea06ac05f816302ba009c588408f928202840098077011e05e40568ca900fa206c362809e815b01dc0478179015a191c42140ad8d8a004c050807d103a023c03b81792332226a047c85511f614440198077014201f440d87a1103a004c2bf80bd010e239c21289591256047c290872308be2c9c28284030a5a26ac1f885248067023c01980a10afe0562047c033014201f440d87f50082023c5728f55124d00ce047892b01ae149c7c780c10afe06ac2768131043a16f401981750661023e009857f011e41240808047015a148c96185ed01ea143420c408f8afe028415e8fa50186406424740138afe023c020807d10361fd4824883f193e3d549768013114502ee26f83fa811f028402381010e0615fc0568077017e13d40d58121163a009c088803103aa12ac2ac402b92ba15c418f89e280470de42b7864b03a23c4406481970056023c2d340178a4e05e464a80bb002e15f401140c5898e243205ec6c72601)))) (q (q (ReplayFast.packedGroup 6 0x11e4005401b801e001c002830d03d604742218501182237a44e4802b19ca077c6b64011800200b478d800f000e00141868b97091a46dc00880290d6a1afc80186ff0df603e408487150e2e016c146855b00c601840328539162e00941ac8f490bb6165c0198d4f0036007c5774033801e001c002830d0572002425189c3003e064423c8f4480132fd40048859049a217a012c6b518ba205c01240299f220002012c30d040a03345fa809903d62172008c001091a2e5c0028007001e03ac0148103008a1f0c79580650a72380c81b83cb00e90016000803f04d2001c00782cb231202d4002828d00c206ca002c001059600440028025006639ca012c00105960014012803300020b2c0088c6c804b00041658011004a39b201fcf990001004600082cb00020014246800104d2462401a8005000e003c0d880110db20f2c032828d06ae07d2008c705138a4b1c970915300d2343c59b4005800209a43828007001e001437b86f3231200d427480b500224b843d3806b0382322a008c001000a1bdc8c4810304d21c14379803f05b5001600082690e0a001c007800505963e640214005800209a43828007001e00b41658f911f32030c05a804900e611bc0e88f110b2616442c6835b009601041d78011009a1c6c378869d225a01941468004809b000438b86fd069608bc295404b800209a47c88705000e003c2b38b70809300041348f91000e003c0248567000200b438282cb02da3c0c1c9871f184e09a47c880d1020e03f464f814505b5012600082691f220b2c00780071f320104645804781864062021c0430db60e6c08580df0c1e2dfc77a880e8087462407580e91752043a020c06315520a3408b403f8906044a01dc2cb000100e603c8238800b00142c980a8806f019c7cb40339d020094638402f84d200ba018c02d000100be4de912e8057344c2808d4c804f0f64486402587b62432011c3df1219007e2f7890c803b1344486401b8bea243200bc56f034900563638440802702040d1400b8a16049c07940099c7235fc2808e3c800b02bc486400192b6028401980050012002c00086e70ade004c02982f50806005429480b9022a02341c6802f10361e840e8847f01920ccc0ae811b24150056004807f0dce0024000805312b20024000801308b61b9c0058015005e0c5c09c891f1282337c00e40158dce0024000805300161f2a009c0170012004c291800b000200cc02f856f0c96001438186e700ee074c0e880230e360604031806700aa006c23f8015020a0dd4012801e803709f423e4017800200cc0048013008e017c002800b05ea100c2b7808d005e206c41287a10f2a005c09e852d0ae601da00bc4a30055004e00080090dce033c019800900be002c0009187000a01dc03f8023236e11942dd8b3102f90016004800100ee006c32580130a46116c0e981d1000a07e41c182871f5203240c9804a800b006c03b8009002607442918005253632ba002c0090036000403b86e700a6004c03f845b0ade192c0058465005e206c41087a10f1e005c032912d0806001408d84bf164e15c40ff890f0076143c05d8f5d0a0d0016000801b0c96002c2b786e70012014c00b8065225a100c00980771c0606bc43781d104d2148c00283bd0e060cfc0af827d0192009c4a78de9067204140b3832f0b42130c0f981b4802f000400d864b00ee1b9c00480530026148c0e980550d563c4408287030e36005c19f815f004b15548b8401780021b9c004801b00a601dc009852303a601543558f1103320834325800b0ade04a40368415061615ca009c6e70012000400d80130c9601dc261801719bd004e00580090036017440d87d50026301c01b40138072029c8c4801b03a6002c37380090002014c02e881b0faa001432580770ade0ef41e78617002600c47eb840306ba00942e78b4f225a380c21f8055068a108c6658cc319ba07cc0868a1a8073002400d803780fe24aa018c0a70dce0024000801b00a615bc325800b0e063f5c1ae8465005e206c3d08b27023600dc39491290072056c018805500c2019413491891aea44b45bf829b0a7500e61349189057a233a01bca7700110016000807700361b9c00480530ade192c005870322d220ac0558fc5225a187484d8403168a12fc00281c302ce1194261802f10361f543d08037180e44645934037800201dc00d80090dce014c12b845b22d215bc3258fc50e06426c5a2800b225a00142328247005e20843c781fb096a0d0c112401b8012006c01b809f04ad00de01b809f001100de009801b00161b9c576860d070a392a00dc0330012000401b803f0c924af400d8b3b0bba0dbc89a824304760e74219857d0072013a01fc0010c92002438191c325ce4af464f801b04d208240cb82e50d7a1ac40a7815523da02244179012806f0024000803725ce006c1348b3b05ca0c940a99188806f002400d844b00674124004401980f6025a004c001007e074c0e880770092094c01980430012002c00c864b0ade1c0c12781e3009a010401b837b206500ce0218009007e000400580190c9615bc01981d103c6012402681d300ee094c03e881d0d8a1ea45d98734809b063c15d922d0e4e060418184ca8093002c0008019001200fc325856f03c60744024818f245a0604031806b1f8a0132024c0330032010c69e80bc8087) (ReplayFast.packedGroup 5 0x240018f37156e487427c80011bd200f43b08545062605fc6df85a11b91001e6f487611e6e124c56e4005800e0014186401b800201ac03380630012000c29e801d004a006c5f48e5b004e00ac00f86db091a4ba427487171cb200a405f8b8f07561afc13684b7026e0d6401140298056019c00d8027001201ac001853d1cb6009400c801d155204cc6dd80291b0500ae01282fc805300040048003003e13a472c85450071009e035806700c6000c6ba918918fe4b2a00dc01900350096000801900122ba4002830d1cad007e0ee8098803b000400e8f870db600c4033806b000614f40318009091a4ba4274870f0e2e006c72d8e59003e3e6405f8b8f07561afc13684b7026e1f44011c7bd25a63944635920f076a008a00fc00109d2002472c80031f0e2aa46dd85451325006e00d8000803b0004033806b000614f400480151cb6006400dc30d231209a45bf8f99259500660b08000801300040b08008802b45444c94011884e0002004c0010012003c57480010012099c17786dd0566002c00180810562003c1408bed16760384824802d058a037427c80d9025e46dc00987150e1e016c5f381bf101a12ec8d2806b04362aa401b80c3092e3ca488b817104561a7410c80b30022005400d801d003e38cc6e18d8b0032047c0f8401f804215da00ece6f004236fa00dc3a701cd00565638abd0f920052008c0031582026470b8e85153a1314569400b800210ec00740099af2000400284f90002462401a82ef167607046ba8095000a00246578609168246043804009a3120bbc0238b3a8007000400182ef00163c9430480091676011c8c440098012000c0088d788017000400180090022001461383d7005a13dc25180c51cf9000e00080110012309c27b84770db2006c0028003061a002a00dce57000200240088477172e1ad45c7830d1f2602d43048035203200ba008c0d50001002e6358e59004e008c72987871ca1002621b8000800700ec78d8003017e4cba001c28d000200b40078007000a0c340418003184e13a4004800100c2309c7a8400380ca01842a080010006020c016800f000e00141868559001300241788e568013003c0038005061a216c251801d1cf9000e00080831e36001c028806f00c2018c008802d0de6040c27b8539001209fc081800f01f23c6c0038005061a1b0458b800300162fd400d81eb0b72111c6f48d831b7635040ed87ba8037003c430400b800a001c007813502a100260008539001e03e437984c3010a020c78d800700a201940308005061a05ec2ed92e107962c941e28589162e17ec2ff84350682006c0fb800905e2128c4e183d702a2)) (q (ReplayFast.packedGroup 4 0x9400e800124de32bc00b401d800605bc19e84c51c6627d41268af8800f001c002c0050029001e000801b000e3e1c00e8f9500290076000800709ca3e1c36d801b0422005433a8313061a02c479881851ebe00d44c840158012395a003c0010b32006c004801d004600f489280070cf60dbc22b845501e1001e0008023007a007400d859903de37a40048003000e490c00a820108a614fc7978e5f1cb239543f781651b7608b42ce84451ca2008472e83ef18d500560008599003a008c0039243007a006c0048015175219d46c18e550a02396a00ac01d0046001c00d859903de37a400480250b3a005472c8d410926396a00ac001003607bc6f4822d248600f4001836f06261fbc0b2818502fe02cc00a8e851d1639e46e283ef088a00841144015803e0052012cd511d1a124c7444007800200f400d859903de37a40048003243a19d41008006803b00042cc801d09f2000400d8009007a449433d836f1cad0076000801d09f200040048003007a080472b401d800600740118ab7004a39fc2a28e7c804b000401e801b0012009c72f80251b91009e0009125007a006c2cc81ef1bd200242ce802707de395c000803d003644d4189825d02fe38c40f98c4a804f006c0048e5d1b8e00960bf8312804713e4000401d8002006c2cc81ef1bd2) (q (ReplayFast.packedGroup 3 0x16000800b002a00c4002800f001200340038ac11f6213e472c84c515450036000800504ce1b7415a894f029604ea005c001000a004404082670dba166400580130e2a00348d28035016a2c140f182b50562062402c82430fb649bc0a3400b80160012006c001000a003c00b91a5006a10ec16280810062004413386dd04ae0be415a8ddf0019005e00080050062003c004843b0002020400880ff209227ec4628ddd094900560008005001e46b43018292800f000407b8005800200140e78001002a0014003801b005a006427c8ae90cea44d41b78313061a3e5412e867b030a462413489bd1ebe02d424b82111582) (ReplayFast.packedGroup 0 0x20b2c00280031281)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32996 : (runProg 6 (evenMask 217) (s32996,get4 s32996 0) p32996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h109 h127
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4249 u22 22) u63 63) u86 86) u127 127)
  have u67 := (R (R (R (R Z4250 u22 22) u63 63) u86 86) u127 127)
  have u5 := (R (R (R (R Z4251 u22 22) u63 63) u86 86) u127 127)
  have u20 := (R (R (R (R (R Z5072 u22 22) u63 63) u84 84) u86 86) u127 127)
  have u45 := (R (R (R (R (R Z5291 u22 22) u63 63) u86 86) u109 109) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s32996 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5654,Z1023,Z1023⟩,⟨(R Z1870 u104 104),Z6600,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2698,(R (R Z7623 u40 40) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u71 Z363 71),Z4991,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5757,Z1341,Z1341⟩,⟨Z2171,Z6852,Z2171,Z2171⟩,⟨Z2885,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5249 u22 22) u86 86),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1582,(R (R Z5871 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u45 Z2310 45),Z7127,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z740 71),Z5467,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,Z6248,Z1749,Z1749⟩,⟨Z2566,(R (R Z7348 u40 40) u104 104),Z2566,Z2566⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z5678,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R (R Z6680 u40 40) u104 104),Z1924,Z1924⟩,⟨Z2735,Z7672,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z5016,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5781,Z1378,Z1378⟩,⟨Z2221,Z6897,Z2221,Z2221⟩,⟨(R u57 Z2939 57),Z7781,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u45 Z615 45),(R (R Z5268 u22 22) u86 86),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6008,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z7193,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z790 76),(R (R Z5508 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1768,Z6324,Z1768,Z1768⟩,⟨Z2632,(R (R Z7391 u40 40) u104 104),Z2632,Z2632⟩,Z3589⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4925 u22 22) u86 86),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1174 71),(R (R Z5704 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R (R Z6759 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),Z7710,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z479 76),Z5052,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R (R Z5810 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2241,Z6963,Z2241,Z2241⟩,⟨(R u121 Z2963 121),Z7813,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z656,(R (R (R (R Z5297 u22 22) u63 63) u86 86) u127 127),Z656,Z656⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7248 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3339⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5571 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1805,Z6440,Z1805,Z1805⟩,⟨Z2658,(R (R (R Z7448 u28 28) u40 40) u104 104),Z2658,Z2658⟩,Z3642⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4965 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5736,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z6825,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2848,(R Z7741 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5230 u22 22) u86 86),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1496 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2274,(R (R Z7030 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u121 Z3059 121),(R (R Z7847 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z703 u94 94),Z5420,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1714,Z6172,Z1714,Z1714⟩,⟨(R Z2506 u104 104),(R (R Z7283 u40 40) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3412⟩,⟨⟨(R Z943 u3 3),Z5615,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1834,Z6520,Z1834,Z1834⟩,⟨(R u20 Z2675 20),(R Z7588 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u5 5),Z5661,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u45 Z1885 45),Z6620,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2706,Z7631,Z2706,Z2706⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5001 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1358,Z5768,Z1358,Z1358⟩,⟨(R Z2186 u122 122),Z6865,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2908,(R Z7765 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5255 u22 22) u86 86),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1591,Z5930,Z1591,Z1591⟩,⟨Z2348,(R (R Z7163 u40 40) u104 104),Z2348,Z2348⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z748 71),Z5478,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z6264,Z1753,Z1753⟩,⟨(R Z2585 u18 18),(R (R (R Z7357 u28 28) u40 40) u104 104),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1946 u40 40),Z6704,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2757,(R Z7688 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z447,(R (R Z5020 u63 63) u127 127),Z447,Z447⟩,⟨Z1385,Z5786,Z1385,Z1385⟩,⟨Z2226,(R Z6922 u28 28),Z2226,Z2226⟩,⟨(R u57 Z2946 57),(R (R Z7789 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,(R (R Z5274 u22 22) u86 86),Z628,Z628⟩,⟨Z1640,Z6024,Z1640,Z1640⟩,⟨(R u126 Z2394 126),Z7200,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z796 76),Z5519,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1787 u3 3),Z6340,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2642,(R (R Z7418 u40 40) u104 104),Z2642,Z2642⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u22 22),(R (R Z4930 u22 22) u86 86),(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,⟨(R u20 Z1189 20),Z5710,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1996 7),Z6780,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2800 126),(R (R Z7724 u40 40) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z5210 u22 22) u86 86),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),(R (R Z5816 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2245,(R Z6982 u28 28),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7825 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z664,(R (R (R (R Z5302 u22 22) u63 63) u86 86) u127 127),Z664,Z664⟩,⟨(R u65 Z1689 65),Z6104,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2477 u64 64),(R (R (R Z7252 u28 28) u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3355⟩,⟨⟨(R u65 Z851 65),(R (R Z5583 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u67 67),Z6460,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2662,(R Z7452 u28 28),Z2662,Z2662⟩,Z3649⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4970,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5741,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2119 121),(R (R Z6834 u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2855,(R Z7745 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5235 u22 22) u86 86),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1510 62),Z5857,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u76 Z2278 76),Z7061,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z710 7),(R (R Z5430 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1727,Z6192,Z1727,Z1727⟩,⟨(R u57 Z2518 57),Z7288,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3422⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5623,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1848,(R Z6536 u28 28),Z1848,Z1848⟩,⟨(R u20 Z2679 20),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1070 u69 69) u86 86),Z5667,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z1900,Z6644,Z1900,Z1900⟩,⟨(R Z2716 u84 84),Z7639,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),Z5006,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5772,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,(R (R Z6875 u40 40) u104 104),Z2194,Z2194⟩,⟨Z2917,Z7769,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5259 u22 22) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1603 u127 127),Z5968,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 (R u45 Z2358 45) 62),Z7175,(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,(R u126 Z3197 126)⟩,⟨⟨Z758,Z5491,Z758,Z758⟩,⟨Z1758,Z6284,Z1758,Z1758⟩,⟨(R u82 Z2599 82),(R Z7361 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3515⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3876,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1158 71),Z5696,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,(R Z6721 u28 28),Z1968,Z1968⟩,⟨Z2766,(R (R (R Z7692 u28 28) u40 40) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5037,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1389,Z5798,Z1389,Z1389⟩,⟨Z2233,Z6928,Z2233,Z2233⟩,⟨(R u121 Z2955 121),Z7796,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5281 u22 22) u86 86),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1650,Z6040,Z1650,Z1650⟩,⟨(R u45 Z2405 45),Z7227,(R u45 Z2405 45),(R u45 Z2405 45)⟩,Z3321⟩,⟨⟨Z800,Z5530,Z800,Z800⟩,⟨(R Z1791 u3 3),Z6408,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2646,Z7423,Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R (R Z4934 u22 22) u86 86),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1217,Z5714,Z1217,Z1217⟩,⟨(R u71 Z2019 71),Z6806,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2812 126),(R Z7733 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R (R Z5221 u22 22) u63 63) u86 86) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1449,(R (R Z5842 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2253,(R Z6993 u28 28),Z2253,Z2253⟩,⟨(R u57 Z3022 57),Z7830,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,(R (R Z5307 u22 22) u86 86),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6124,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R Z7256 u28 28),Z2487,Z2487⟩,Z3376⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5591,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1820,(R (R Z6476 u40 40) u104 104),Z1820,Z1820⟩,⟨Z2666,Z7466,Z2666,Z2666⟩,Z3675⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4977,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5746 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2141,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2141,Z2141⟩,⟨Z2864,(R Z7751 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5241 u22 22) u86 86),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1554,(R (R Z5862 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u76 Z2284 76),Z7073,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3102⟩,⟨⟨(R u7 Z719 7),(R (R Z5442 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z6208,Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3430⟩,⟨⟨(R Z969 u67 67),(R (R Z5642 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1858,(R Z6560 u28 28),Z1858,Z1858⟩,⟨Z2683,Z7597,Z2683,Z2683⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3858,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1075 u69 69),(R (R Z5671 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1920 u69 69),Z6664,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2723,(R Z7650 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5776,Z1373,Z1373⟩,⟨Z2210,(R Z6891 u28 28),Z2210,Z2210⟩,⟨(R Z2927 u104 104),(R (R Z7777 u40 40) u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5264 u22 22) u86 86),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1609,Z5988,Z1609,Z1609⟩,⟨(R u62 Z2365 62),Z7185,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z783 u12 12),Z5500,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1762,Z6304,Z1762,Z1762⟩,⟨Z2613,Z7368,Z2613,Z2613⟩,Z3572⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3881,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1167 71),Z5700,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u104 104),Z6749,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2771,Z7699,Z2771,Z2771⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z5046 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1393,Z5803,Z1393,Z1393⟩,⟨Z2237,Z6939,Z2237,Z2237⟩,⟨(R u121 Z2959 121),(R (R Z7808 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z652,(R (R Z5292 u22 22) u86 86),Z652,Z652⟩,⟨(R Z1654 u94 94),Z6060,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2449 u109 109),(R Z7238 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3328⟩,⟨⟨Z804,Z5544,Z804,Z804⟩,⟨Z1796,Z6424,Z1796,Z1796⟩,⟨Z2652,Z7443,Z2652,Z2652⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4953,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5719,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2024 u104 104),Z6814,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2828,(R Z7737 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5225 u22 22) u86 86),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1472 u61 61),Z5848,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2269,(R (R Z7004 u40 40) u104 104),Z2269,Z2269⟩,⟨(R u121 Z3046 121),(R (R Z7843 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z696,(R (R (R (R Z5311 u22 22) u63 63) u86 86) u127 127),Z696,Z696⟩,⟨(R u65 Z1704 65),Z6148,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2502 u104 104),Z7262,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3385⟩,⟨⟨(R u20 Z919 20),Z5601,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1827,Z6504,Z1827,Z1827⟩,⟨Z2671,(R (R Z7481 u40 40) u104 104),Z2671,Z2671⟩,Z3712⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5751 u63 63) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2159,(R Z6847 u28 28),Z2159,Z2159⟩,⟨(R Z2875 u127 127),(R Z7756 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5245 u22 22) u86 86),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1578 u63 63),(R (R Z5867 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u76 Z2288 76),Z7105,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u7 Z725 7),Z5452,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z6224,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z7323,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3446⟩,⟨⟨(R u20 Z989 20),Z5650,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1865 u104 104),Z6580,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2693,(R (R Z7607 u40 40) u104 104),Z2693,Z2693⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1044 u5 5) u22 22),Z5656,(R (R Z1044 u5 5) u22 22),(R (R Z1044 u5 5) u22 22)⟩,⟨Z1871,Z6608,Z1871,Z1871⟩,⟨Z2700,(R (R Z7625 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z365 71),Z4992,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,Z5758,Z1352,Z1352⟩,⟨Z2177,(R (R Z6858 u40 40) u104 104),Z2177,Z2177⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R (R Z7762 u28 28) u40 40) u104 104),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5251 u22 22) u86 86),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1584,(R (R Z5872 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R u45 Z2316 45) u61 61),(R (R (R Z7132 u28 28) u40 40) u104 104),(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z742 71),Z5468,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨Z2581,(R Z7353 u28 28),Z2581,Z2581⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R (R Z6684 u40 40) u104 104),Z1931,Z1931⟩,⟨Z2738,(R (R Z7673 u40 40) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),Z5017,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5782 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2222,Z6901,Z2222,Z2222⟩,⟨(R u57 Z2940 57),(R (R Z7782 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u45 Z618 45),(R (R Z5270 u22 22) u86 86),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z6012 u40 40) u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z7195,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z791 76),Z5509,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1773,Z6328,Z1773,Z1773⟩,⟨Z2635,Z7411,Z2635,Z2635⟩,Z3591⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4926 u22 22) u86 86),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1175 71),Z5705,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6764,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),(R (R Z7713 u40 40) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z5053 u63 63) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1427,(R (R Z5813 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2242,(R (R Z6966 u40 40) u104 104),Z2242,Z2242⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7818 u40 40) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z657,(R (R Z5299 u22 22) u86 86),Z657,Z657⟩,⟨(R u1 Z1663 1),(R (R Z6084 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z7249 u28 28),Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5576 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1808,Z6448,Z1808,Z1808⟩,⟨Z2659,(R Z7449 u28 28),Z2659,Z2659⟩,Z3644⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4967,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),(R (R Z5737 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6828,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z2849 u63 63),(R Z7742 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z535,(R (R Z5231 u22 22) u86 86),Z535,Z535⟩,⟨(R Z1497 u94 94),Z5854,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u76 Z2275 76),(R (R Z7048 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z3060 121),Z7851,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z704 u94 94),Z5426,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1723,Z6176,Z1723,Z1723⟩,⟨Z2507,(R (R Z7284 u40 40) u104 104),Z2507,Z2507⟩,Z3413⟩,⟨⟨Z954,(R (R Z5616 u63 63) u127 127),Z954,Z954⟩,⟨Z1838,Z6524,Z1838,Z1838⟩,⟨(R u20 Z2676 20),(R Z7589 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3827,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1062,(R (R Z5662 u63 63) u127 127),Z1062,Z1062⟩,⟨(R u45 Z1888 45),Z6628,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨Z2709,(R Z7633 u28 28),Z2709,Z2709⟩⟩,⟨⟨Z387,Z5002,Z387,Z387⟩,⟨Z1359,Z5769,Z1359,Z1359⟩,⟨(R Z2187 u122 122),(R (R Z6869 u40 40) u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2909,(R Z7766 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5256 u22 22) u86 86),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1600,Z5950,Z1600,Z1600⟩,⟨(R u62 (R u45 Z2351 45) 62),(R (R Z7166 u40 40) u104 104),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z749 71),(R (R Z5480 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z6268,Z1754,Z1754⟩,⟨(R Z2586 u18 18),(R Z7358 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3505⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3873,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1146 7),Z5693,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1949,Z6708,Z1949,Z1949⟩,⟨Z2758,(R Z7689 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5023,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1386,(R (R Z5787 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2228,Z6923,Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R (R Z7790 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,(R (R (R (R Z5276 u22 22) u63 63) u86 86) u127 127),Z631,Z631⟩,⟨Z1641,Z6028,Z1641,Z1641⟩,⟨(R Z2396 u109 109),(R Z7217 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3317⟩,⟨⟨(R u76 Z797 76),(R (R Z5520 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1788 u3 3),Z6344,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2643,Z7420,Z2643,Z2643⟩,Z3610⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4931 u22 22) u86 86),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u20 Z1199 20),Z5711,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1997 7),(R Z6783 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),(R (R Z7725 u40 40) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z5213 u22 22) u86 86),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5838,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2247,(R (R Z6987 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3018,(R (R Z7826 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z679,(R (R Z5303 u22 22) u86 86),Z679,Z679⟩,⟨(R u65 Z1692 65),Z6108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7253 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3372⟩,⟨⟨(R u65 Z853 65),(R (R Z5585 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u67 67),Z6464,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2663,Z7454,Z2663,Z2663⟩,Z3651⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4972,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5742 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2123 121),(R Z6839 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2857,(R Z7747 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5236 u22 22) u86 86),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1516 62),Z5858,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2279,(R (R Z7063 u40 40) u104 104),Z2279,Z2279⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z713 7),Z5431,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z6196 u28 28),Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z7294,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3424⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5624 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1852,(R Z6544 u28 28),Z1852,Z1852⟩,⟨Z2680,(R Z7593 u28 28),Z2680,Z2680⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1072 u69 69) u86 86),Z5668,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1903,Z6652,Z1903,Z1903⟩,⟨(R Z2717 u84 84),(R (R (R Z7647 u28 28) u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u65 Z415 65),Z5007,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5773 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,(R (R Z6876 u40 40) u104 104),Z2196,Z2196⟩,⟨Z2922,(R (R Z7771 u40 40) u104 104),Z2922,Z2922⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5261 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1604 u127 127),Z5972,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2360 62),(R Z7178 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 Z3198 126)⟩,⟨⟨Z774,(R (R Z5493 u63 63) u127 127),Z774,Z774⟩,⟨Z1759,Z6288,Z1759,Z1759⟩,⟨(R u82 Z2602 82),Z7363,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u104 104),(R (R Z6726 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2767,(R Z7693 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z467 76),Z5038,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1390,Z5799,Z1390,Z1390⟩,⟨Z2234,Z6933,Z2234,Z2234⟩,⟨(R u121 Z2956 121),(R (R Z7798 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z5282 u22 22) u86 86),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1651,Z6044,Z1651,Z1651⟩,⟨Z2432,(R (R Z7233 u40 40) u104 104),Z2432,Z2432⟩,Z3322⟩,⟨⟨(R u76 Z801 76),(R (R Z5531 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1792,(R Z6412 u28 28),Z1792,Z1792⟩,⟨Z2647,(R Z7424 u28 28),Z2647,Z2647⟩,Z3615⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4935 u22 22) u86 86),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1228,Z5715,Z1228,Z1228⟩,⟨(R u71 Z2021 71),(R Z6808 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2815 126),(R Z7734 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5222 u22 22) u86 86),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1461,Z5843,Z1461,Z1461⟩,⟨Z2254,(R Z6994 u28 28),Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z7831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z685,(R (R Z5308 u22 22) u86 86),Z685,Z685⟩,⟨(R u65 Z1700 65),Z6128,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z7258,Z2493,Z2493⟩,Z3378⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5596,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1821,Z6484,Z1821,Z1821⟩,⟨Z2667,(R (R Z7469 u40 40) u104 104),Z2667,Z2667⟩,Z3707⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4978 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z5747,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2147,(R Z6844 u28 28),Z2147,Z2147⟩,⟨(R Z2872 u127 127),(R Z7752 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5242 u22 22) u86 86),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1559,Z5864,Z1559,Z1559⟩,⟨Z2285,Z7075,Z2285,Z2285⟩,Z3105⟩,⟨⟨(R u7 Z720 7),Z5444,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,Z6212,Z1736,Z1736⟩,⟨(R u121 Z2542 121),(R (R Z7302 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3441⟩,⟨⟨(R u20 Z976 20),Z5644,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1859,(R Z6568 u28 28),Z1859,Z1859⟩,⟨(R u20 Z2684 20),Z7598,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1129,Z5673,Z1129,Z1129⟩,⟨(R (R Z1921 u69 69) u109 109),Z6668,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2726,(R Z7651 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5011 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R (R Z5778 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2213,Z6892,Z2213,Z2213⟩,⟨(R Z2928 u104 104),Z7778,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z599,(R (R Z5265 u22 22) u86 86),Z599,Z599⟩,⟨Z1614,(R Z5992 u28 28),Z1614,Z1614⟩,⟨(R u62 Z2367 62),Z7186,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u76 Z785 76),(R (R Z5502 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1763,Z6308,Z1763,Z1763⟩,⟨Z2619,(R (R Z7378 u40 40) u104 104),Z2619,Z2619⟩,Z3574⟩⟩,⟨⟨⟨Z141,(R (R Z4922 u22 22) u86 86),Z141,Z141⟩,⟨(R u71 Z1169 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1975,Z6751,Z1975,Z1975⟩,⟨Z2772,(R (R Z7700 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z473,Z5047,Z473,Z473⟩,⟨(R u90 Z1421 90),Z5804,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2238,(R (R Z6941 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u121 Z2960 121),(R (R Z7809 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z653,(R (R Z5293 u22 22) u86 86),Z653,Z653⟩,⟨(R Z1655 u94 94),(R Z6064 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z7243 u40 40) u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3333⟩,⟨⟨Z808,(R (R Z5550 u63 63) u127 127),Z808,Z808⟩,⟨Z1797,Z6428,Z1797,Z1797⟩,⟨Z2655,(R Z7444 u28 28),Z2655,Z2655⟩,Z3632⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4959,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u86 86),Z5732,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2083,Z6816,Z2083,Z2083⟩,⟨Z2829,(R Z7738 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5226 u22 22) u86 86),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1485,(R (R Z5849 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2270,(R (R Z7017 u40 40) u104 104),Z2270,Z2270⟩,⟨(R u121 Z3047 121),(R (R Z7844 u40 40) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5312 u22 22) u63 63) u86 86) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R (R Z6152 u40 40) u104 104),Z1706,Z1706⟩,⟨Z2503,Z7263,Z2503,Z2503⟩,Z3386⟩,⟨⟨(R u20 Z922 20),Z5606,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1828,Z6508,Z1828,Z1828⟩,⟨Z2672,(R (R Z7482 u40 40) u104 104),Z2672,Z2672⟩,Z3713⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4987,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5752 u63 63) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2161,Z6848,Z2161,Z2161⟩,⟨(R Z2876 u127 127),(R Z7757 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R (R Z5246 u22 22) u63 63) u86 86) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1579 u63 63),(R (R Z5868 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2289,Z7107,Z2289,Z2289⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z733 71),(R (R Z5453 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6232,Z1743,Z1743⟩,⟨(R u121 Z2550 121),(R (R Z7327 u40 40) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3447⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R Z5651 u63 63) u127 127),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R Z1866 u104 104),(R (R Z6584 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2694,(R (R Z7613 u40 40) u104 104),Z2694,Z2694⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1046 u5 5) u22 22),Z5659,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,⟨Z1877,(R (R Z6612 u40 40) u104 104),Z1877,Z1877⟩,⟨Z2703,Z7628,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z366 71),Z4998,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1353,Z5759,Z1353,Z1353⟩,⟨(R Z2183 u122 122),Z6859,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2900 u64 64),(R Z7763 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5252 u22 22) u86 86),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1585,Z5890,Z1585,Z1585⟩,⟨(R (R u45 Z2318 45) u61 61),(R (R Z7140 u40 40) u104 104),(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z745 71),Z5470,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R Z6256 u28 28),Z1751,Z1751⟩,⟨(R Z2582 u18 18),(R Z7354 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5689,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1934,(R (R Z6688 u40 40) u104 104),Z1934,Z1934⟩,⟨(R Z2740 u61 61),(R (R Z7678 u40 40) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z436,Z5018,Z436,Z436⟩,⟨Z1381,Z5784,Z1381,Z1381⟩,⟨Z2223,(R Z6907 u28 28),Z2223,Z2223⟩,⟨(R u57 Z2941 57),(R (R Z7787 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5271 u22 22) u86 86),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1637,Z6016,Z1637,Z1637⟩,⟨(R u126 Z2391 126),(R (R Z7197 u40 40) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3305 126)⟩,⟨⟨Z794,Z5512,Z794,Z794⟩,⟨Z1779,(R (R Z6332 u40 40) u104 104),Z1779,Z1779⟩,⟨Z2637,(R Z7413 u28 28),Z2637,Z2637⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4927 u22 22) u86 86),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1177,(R (R Z5706 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1993 7),Z6766,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),Z7717,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5055 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),Z5814,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2243,Z6971,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7823 u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z658,(R (R Z5300 u22 22) u86 86),Z658,Z658⟩,⟨(R u1 Z1666 1),Z6092,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z7250 u28 28),Z2461,Z2461⟩,Z3352⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5577,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1813 u67 67),Z6452,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2660,(R Z7450 u28 28),Z2660,Z2660⟩,Z3645⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4968,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),Z5739,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2112 121),(R Z6829 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2852,(R (R (R Z7743 u28 28) u40 40) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z538,(R (R Z5232 u22 22) u86 86),Z538,Z538⟩,⟨(R Z1498 u94 94),Z5855,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2276,(R Z7058 u28 28),Z2276,Z2276⟩,⟨(R Z3069 u127 127),Z7852,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z705,Z5427,Z705,Z705⟩,⟨Z1724,Z6184,Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R (R Z7285 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3415⟩,⟨⟨Z958,Z5618,Z958,Z958⟩,⟨Z1846,Z6528,Z1846,Z1846⟩,⟨Z2677,(R Z7590 u28 28),Z2677,Z2677⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5663,Z1064,Z1064⟩,⟨(R Z1894 u5 5),Z6632,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2714 u84 84),Z7634,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z389 1),Z5003,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1360,Z5770,Z1360,Z1360⟩,⟨(R Z2188 u122 122),Z6870,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2911,(R Z7767 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R (R Z5257 u22 22) u63 63) u86 86) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1601 u127 127),Z5960,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 (R u45 Z2354 45) 62),Z7168,(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z751 71),Z5488,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z6272,Z1755,Z1755⟩,⟨(R u82 Z2590 82),(R Z7359 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z5694,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1950 u40 40),Z6712,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2761,(R Z7690 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z462 u12 12),Z5027,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1387,(R (R Z5788 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2230,Z6925,Z2230,Z2230⟩,⟨(R (R u57 Z2948 57) u61 61),Z7791,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z637,(R (R Z5278 u22 22) u86 86),Z637,Z637⟩,⟨Z1642,Z6032,Z1642,Z1642⟩,⟨Z2401,(R (R Z7222 u40 40) u104 104),Z2401,Z2401⟩,Z3318⟩,⟨⟨Z798,Z5527,Z798,Z798⟩,⟨(R Z1789 u3 3),Z6348,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2644,Z7421,Z2644,Z2644⟩,Z3611⟩⟩,⟨⟨⟨Z288,(R (R Z4932 u22 22) u86 86),Z288,Z288⟩,⟨(R u20 Z1200 20),Z5712,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2806 126),Z7728,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,(R (R Z5215 u22 22) u86 86),Z493,Z493⟩,⟨(R u76 Z1439 76),Z5839,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2248,Z6991,Z2248,Z2248⟩,⟨(R u57 Z3020 57),Z7827,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,(R (R Z5304 u22 22) u86 86),Z680,Z680⟩,⟨(R u65 Z1694 65),Z6112,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z7254 u28 28),Z2481,Z2481⟩,Z3373⟩,⟨⟨(R u65 Z854 65),(R (R Z5586 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u67 67),Z6468,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2664,(R (R Z7456 u40 40) u104 104),Z2664,Z2664⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4973,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5744,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2125 121),(R Z6841 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2858,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5237 u22 22) u86 86),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5860,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u76 Z2281 76),Z7064,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z714 7),Z5432,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,Z6200,Z1732,Z1732⟩,⟨(R u121 Z2535 121),(R Z7297 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3425⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5636,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1853,(R Z6548 u28 28),Z1853,Z1853⟩,⟨(R u20 Z2681 20),(R Z7594 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1073 u69 69) u86 86),Z5669,(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨Z1909,(R (R Z6656 u40 40) u104 104),Z1909,Z1909⟩,⟨(R Z2718 u84 84),(R Z7648 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u65 Z418 65),Z5008,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z5774,Z1369,Z1369⟩,⟨Z2198,Z6879,Z2198,Z2198⟩,⟨(R Z2925 u104 104),Z7772,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5262 u22 22) u86 86),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1605 u127 127),Z5980,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2362 62),Z7179,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z779 u12 12),Z5496,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1760,Z6292,Z1760,Z1760⟩,⟨(R u82 Z2605 82),(R (R Z7365 u40 40) u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3522⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3878,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1163 71),Z5698,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u104 104),Z6741,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2769,(R Z7695 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5039,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1391,Z5800,Z1391,Z1391⟩,⟨Z2235,(R Z6936 u28 28),Z2235,Z2235⟩,⟨(R u121 Z2957 121),Z7799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5283 u22 22) u86 86),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1652,Z6052,Z1652,Z1652⟩,⟨Z2434,Z7236,Z2434,Z2434⟩,Z3323⟩,⟨⟨(R u76 Z802 76),Z5535,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1793,Z6416,Z1793,Z1793⟩,⟨Z2648,Z7433,Z2648,Z2648⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R (R Z4936 u22 22) u63 63) u86 86) u127 127),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5716 u63 63) u127 127),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u71 Z2022 71),Z6812,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,(R Z7735 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5223 u22 22) u86 86),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1469 u61 61),Z5844,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2256,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2256,Z2256⟩,⟨(R u57 Z3033 57),(R (R Z7834 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z687,(R (R (R (R Z5309 u22 22) u63 63) u86 86) u127 127),Z687,Z687⟩,⟨(R u65 Z1701 65),Z6136,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2499,(R (R Z7260 u40 40) u104 104),Z2499,Z2499⟩,Z3382⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u86 86),(R (R Z5597 u63 63) u127 127),(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z1822,Z6492,Z1822,Z1822⟩,⟨Z2668,(R (R Z7479 u40 40) u104 104),Z2668,Z2668⟩,Z3708⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4980,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5748,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,(R Z6845 u28 28),Z2151,Z2151⟩,⟨(R Z2873 u127 127),(R Z7753 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5243 u22 22) u86 86),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1574,(R (R Z5865 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u76 Z2286 76),(R (R Z7077 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3107⟩,⟨⟨(R u7 Z722 7),Z5445,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,(R (R Z6216 u40 40) u104 104),Z1739,Z1739⟩,⟨(R u121 Z2544 121),Z7303,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3443⟩,⟨⟨(R u20 Z977 20),(R (R Z5646 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1860,Z6572,Z1860,Z1860⟩,⟨(R u20 Z2685 20),Z7603,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z5674,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6672,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2729,Z7659,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z427 65),Z5014,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5779,Z1375,Z1375⟩,⟨Z2217,Z6894,Z2217,Z2217⟩,⟨(R Z2929 u104 104),Z7779,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u45 Z606 45),(R (R Z5266 u22 22) u86 86),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1620,Z5996,Z1620,Z1620⟩,⟨(R u62 Z2368 62),Z7189,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3301 126)⟩,⟨⟨Z787,(R (R Z5505 u63 63) u127 127),Z787,Z787⟩,⟨Z1764,(R Z6312 u28 28),Z1764,Z1764⟩,⟨Z2620,(R (R Z7388 u40 40) u104 104),Z2620,Z2620⟩,Z3575⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4923 u22 22) u86 86),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1171 71),Z5702,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u104 104),(R Z6754 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2774 62),Z7702,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u90 Z476 90),Z5048,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5806 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2239,Z6942,Z2239,Z2239⟩,⟨(R u121 Z2961 121),(R (R Z7810 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,(R (R Z5294 u22 22) u86 86),Z654,Z654⟩,⟨(R Z1656 u94 94),Z6068,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7246,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3335⟩,⟨⟨(R u1 Z823 1),(R (R Z5558 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,(R (R Z6432 u40 40) u104 104),Z1799,Z1799⟩,⟨Z2656,(R Z7445 u28 28),Z2656,Z2656⟩,Z3633⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4961,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1233 u84 84),Z5734,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2086 57),Z6817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2837,(R Z7739 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5228 u22 22) u86 86),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1487,Z5850,Z1487,Z1487⟩,⟨(R u76 Z2272 76),(R (R Z7027 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3048 121),(R (R Z7845 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z701 u94 94),Z5418,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,Z6160,Z1712,Z1712⟩,⟨(R Z2504 u104 104),(R (R Z7267 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3388⟩,⟨⟨(R u20 Z926 20),(R (R Z5607 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1832,Z6512,Z1832,Z1832⟩,⟨(R u20 Z2673 20),(R Z7568 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4989,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5754,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2162,Z6849,Z2162,Z2162⟩,⟨(R Z2877 u127 127),(R (R (R Z7759 u28 28) u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5247 u22 22) u86 86),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1580,Z5869,Z1580,Z1580⟩,⟨(R u45 Z2299 45),Z7117,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z736 71),Z5461,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z6236,Z1744,Z1744⟩,⟨(R u121 Z2551 121),(R (R Z7338 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3469⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R Z5652 u63 63) u127 127),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R Z1867 u104 104),Z6592,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2695,Z7615,Z2695,Z2695⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1047 u5 5) u22 22),Z5660,(R (R Z1047 u5 5) u22 22),(R (R Z1047 u5 5) u22 22)⟩,⟨(R u45 Z1879 45),Z6616,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2704,Z7630,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z368 71),Z5000,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1355,(R (R Z5760 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2185 u122 122),(R (R Z6864 u40 40) u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z7764 u28 28),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5254 u22 22) u86 86),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1590,Z5918,Z1590,Z1590⟩,⟨(R (R u45 Z2320 45) u61 61),(R (R Z7153 u40 40) u104 104),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z746 71),(R (R Z5472 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z6260,Z1752,Z1752⟩,⟨(R Z2584 u18 18),(R Z7355 u28 28),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),Z5691,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1945 u40 40),Z6700,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2744 u61 61),Z7684,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨Z1384,(R (R Z5785 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2224,Z6919,Z2224,Z2224⟩,⟨(R u57 Z2945 57),(R (R Z7788 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z626,(R (R Z5273 u22 22) u86 86),Z626,Z626⟩,⟨Z1638,Z6020,Z1638,Z1638⟩,⟨(R u126 Z2393 126),Z7199,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z795 76),Z5517,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1782,Z6336,Z1782,Z1782⟩,⟨Z2640,Z7416,Z2640,Z2640⟩,Z3603⟩⟩,⟨⟨⟨Z247,(R (R Z4928 u22 22) u86 86),Z247,Z247⟩,⟨Z1182,(R (R Z5707 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),(R (R Z7723 u40 40) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5208 u22 22) u86 86),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5815 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2244,Z6981,Z2244,Z2244⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7824 u40 40) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z663,(R (R Z5301 u22 22) u86 86),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6100,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7251 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3353⟩,⟨⟨(R u65 Z849 65),(R (R Z5580 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u67 67),(R Z6456 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2661,(R Z7451 u28 28),Z2661,Z2661⟩,Z3647⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4969,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5740,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2117 121),Z6832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2854,(R Z7744 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z545 u67 67),(R (R (R (R Z5234 u22 22) u63 63) u86 86) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u62 Z1504 62),(R (R Z5856 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2277 76),Z7059,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3071⟩,⟨⟨(R u7 Z707 7),Z5428,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z6188,Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R (R Z7286 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3417⟩,⟨⟨Z961,Z5622,Z961,Z961⟩,⟨Z1847,Z6532,Z1847,Z1847⟩,⟨Z2678,(R Z7591 u28 28),Z2678,Z2678⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,Z5665,Z1067,Z1067⟩,⟨Z1898,(R (R Z6636 u40 40) u104 104),Z1898,Z1898⟩,⟨(R Z2715 u84 84),Z7636,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),Z5005,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5771,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R (R Z6874 u40 40) u104 104),Z2189,Z2189⟩,⟨Z2913,(R Z7768 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5258 u22 22) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1602 u127 127),Z5964,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 (R u45 Z2356 45) 62),Z7173,(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,(R u126 Z3195 126)⟩,⟨⟨Z754,Z5489,Z754,Z754⟩,⟨Z1756,(R (R Z6276 u40 40) u104 104),Z1756,Z1756⟩,⟨(R u82 Z2596 82),(R Z7360 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z5695,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6718,Z1957,Z1957⟩,⟨Z2764,(R Z7691 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5036,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1388,Z5796,Z1388,Z1388⟩,⟨Z2232,(R (R Z6927 u40 40) u104 104),Z2232,Z2232⟩,⟨(R u121 Z2954 121),Z7792,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5279 u22 22) u86 86),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1649,Z6036,Z1649,Z1649⟩,⟨(R u45 Z2402 45),Z7225,(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3319⟩,⟨⟨Z799,Z5528,Z799,Z799⟩,⟨(R Z1790 u3 3),Z6404,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2645,Z7422,Z2645,Z2645⟩,Z3613⟩⟩,⟨⟨⟨Z291,(R (R Z4933 u22 22) u86 86),Z291,Z291⟩,⟨(R u20 Z1201 20),Z5713,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2018 71),(R (R Z6788 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2809 126),Z7729,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5218 u22 22) u86 86),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1447,Z5840,Z1447,Z1447⟩,⟨Z2250,(R Z6992 u28 28),Z2250,Z2250⟩,⟨(R u57 Z3021 57),Z7828,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z682,(R (R (R (R Z5306 u22 22) u63 63) u86 86) u127 127),Z682,Z682⟩,⟨(R u65 Z1695 65),Z6120,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,(R Z7255 u28 28),Z2484,Z2484⟩,Z3375⟩,⟨⟨(R u65 Z856 65),Z5588,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨Z2665,(R (R Z7463 u40 40) u104 104),Z2665,Z2665⟩,Z3672⟩⟩,⟨⟨⟨Z334,Z4975,Z334,Z334⟩,⟨(R u121 Z1274 121),Z5745,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2131 u109 109),(R Z6842 u28 28),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2863,(R Z7750 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5240 u22 22) u86 86),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,(R (R Z5861 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u76 Z2283 76),(R Z7072 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z716 7),Z5434,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z6204,Z1734,Z1734⟩,⟨(R u121 Z2538 121),Z7298,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3427⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5637 u63 63) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1854,(R (R (R Z6552 u28 28) u40 40) u104 104),Z1854,Z1854⟩,⟨(R u20 Z2682 20),(R Z7595 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5670,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6660,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2719,(R Z7649 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),Z5009,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5775,Z1372,Z1372⟩,⟨Z2207,Z6880,Z2207,Z2207⟩,⟨Z2926,Z7775,Z2926,Z2926⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5263 u22 22) u86 86),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨(R u62 Z2364 62),(R (R Z7183 u40 40) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z780 u12 12),(R (R Z5498 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1761,Z6300,Z1761,Z1761⟩,⟨(R Z2607 u122 122),Z7367,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z5699,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u104 104),Z6748,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2770,(R Z7696 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5041 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1392,(R (R Z5801 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2236,Z6937,Z2236,Z2236⟩,⟨(R u121 Z2958 121),Z7801,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R (R (R Z5284 u22 22) u63 63) u86 86) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1653 u94 94),Z6056,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7237,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3324⟩,⟨⟨(R u76 Z803 76),(R (R Z5541 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,Z6420,Z1794,Z1794⟩,⟨Z2649,Z7437,Z2649,Z2649⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z4952,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R (R Z1230 u84 84) u86 86),Z5718,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u71 Z2023 71),(R (R Z6813 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2826,(R (R (R Z7736 u28 28) u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z5224 u22 22) u86 86),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1470 u61 61),(R (R Z5846 u63 63) u127 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2259,(R Z7000 u28 28),Z2259,Z2259⟩,⟨(R u57 Z3034 57),(R (R Z7836 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z689,(R (R Z5310 u22 22) u86 86),Z689,Z689⟩,⟨(R u65 Z1703 65),Z6144,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u104 104),Z7261,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3384⟩,⟨⟨Z917,Z5598,Z917,Z917⟩,⟨Z1826,Z6500,Z1826,Z1826⟩,⟨(R u20 Z2670 20),(R (R Z7480 u40 40) u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4982,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z5749 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,(R Z6846 u28 28),Z2157,Z2157⟩,⟨Z2874,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5244 u22 22) u86 86),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1577 u63 63),Z5866,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u76 Z2287 76),Z7078,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3117⟩,⟨⟨(R u7 Z723 7),Z5450,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z6220,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z7304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3445⟩,⟨⟨(R u20 Z980 20),(R (R Z5649 u63 63) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1864,Z6576,Z1864,Z1864⟩,⟨(R u20 Z2686 20),Z7604,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z5676,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1923 u69 69) u109 109),(R (R Z6676 u40 40) u104 104),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2732,(R (R Z7668 u40 40) u104 104),Z2732,Z2732⟩⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z5780,Z1376,Z1376⟩,⟨Z2220,(R (R Z6896 u40 40) u104 104),Z2220,Z2220⟩,⟨(R Z2930 u104 104),Z7780,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u45 Z609 45),(R (R (R (R Z5267 u22 22) u63 63) u86 86) u127 127),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6004,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),(R Z7192 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3302 126)⟩,⟨⟨Z788,(R (R Z5507 u63 63) u127 127),Z788,Z788⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,⟨Z2623,(R (R Z7390 u40 40) u104 104),Z2623,Z2623⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4924 u22 22) u86 86),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1172 71),Z5703,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,⟨(R u62 Z2777 62),(R (R Z7707 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5050 u63 63) u127 127),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1424 90),Z5808,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2240,(R Z6961 u28 28),Z2240,Z2240⟩,⟨(R u121 Z2962 121),(R (R Z7811 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z655,(R (R Z5295 u22 22) u86 86),Z655,Z655⟩,⟨(R Z1658 u94 94),Z6076,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2452 u127 127),Z7247,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3337⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5566,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1802,Z6436,Z1802,Z1802⟩,⟨Z2657,(R Z7446 u28 28),Z2657,Z2657⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4963,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1234 u84 84) u86 86),Z5735,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6819 u28 28),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2838,(R Z7740 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5229 u22 22) u86 86),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1495 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2273,(R (R Z7029 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u121 Z3058 121),(R (R Z7846 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z702 u94 94),Z5419,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1713,Z6168,Z1713,Z1713⟩,⟨(R Z2505 u104 104),(R (R Z7273 u40 40) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3390⟩,⟨⟨Z928,Z5610,Z928,Z928⟩,⟨Z1833,(R (R Z6516 u40 40) u104 104),Z1833,Z1833⟩,⟨Z2674,(R Z7578 u28 28),Z2674,Z2674⟩,Z3733⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z4990 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5755,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2164,(R (R Z6851 u40 40) u104 104),Z2164,Z2164⟩,⟨Z2878,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5248 u22 22) u86 86),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1581,(R (R Z5870 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u45 Z2308 45),(R (R Z7123 u40 40) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z739 71),(R (R Z5463 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z6244,Z1746,Z1746⟩,⟨Z2560,Z7344,Z2560,Z2560⟩,Z3470⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5653,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R Z1869 u104 104),Z6596,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2697,Z7616,Z2697,Z2697⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32996 ok32996)
