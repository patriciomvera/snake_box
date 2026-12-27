import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s27261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 29140078338083) (lf 8043735278220454035508) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 7674566191972782178324) (lf 125907840344261) (lf 125907840344261)) (lf 1892455)) (node (node (lf 106507) (lf 1117004866834595916) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1080973869248593992) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 891806191687614506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192090799)) (node (node (lf 11879456905) (lf 136351925076026) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8855473099850629562452) (lf 3557187603) (lf 3557187603)) (lf 132505178579089) (lf 16712122552)) (node (node (lf 18143888236565) (lf 8855337961075482624028) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244511) (lf 9150639029324633423974) (lf 35738356244511) (lf 35738356244511)) (lf 1843405) (lf 3162407))) (node (node (node (lf 1335429) (lf 15301959780) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 8412697181293080428596) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1071957876316946452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076870067985174806694)) (node (node (lf 95118293049477) (lf 139646433148939) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 9150620998433449492552) (lf 3288719399) (lf 3288719399)) (node (lf 13758980293) (lf 936856481612562500) (lf 13758980293) (lf 13758980293)) (lf 9372026984762097385646)) (node (node (lf 14161207443) (lf 123158993305676) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1080987063388209238) (lf 99517816152213) (lf 99517816152213)) (lf 14698569923) (lf 3162371)) (node (node (lf 2214846487) (lf 8486511165991677591580) (lf 2214846487) (lf 2214846487)) (node (lf 17114325179) (lf 7674728314962298044424) (lf 17114325179) (lf 17114325179)) (lf 105785658228184424395685918) (lf 3326257))) (node (node (node (lf 1409392645) (lf 1008900883859898412) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 9150639001836842729524) (lf 12416508041) (lf 12416508041)) (node (lf 7047028807) (lf 828759098794573850) (lf 7047028807) (lf 7047028807)) (lf 61030076604459)) (node (node (lf 647199) (lf 1080992562758418538) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 9150566957436944203852) (lf 12819226791) (lf 12819226791)) (lf 7449731143) (lf 974931)) (node (node (lf 117110136283269) (lf 15704342614) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259543) (lf 8634085152666482901082) (lf 12819259543) (lf 12819259543)) (lf 6510272585) (lf 3260685)) (node (node (lf 12819095703) (lf 9150485875051465343020) (lf 12819095703) (lf 12819095703)) (node (lf 106115624206496) (lf 7305577262904345001996) (lf 106115624206496) (lf 106115624206496)) (lf 15101321425) (lf 3162443))) (node (node (node (lf 188423) (lf 954865384912748602) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8634031095177303195712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 101166076461092) (lf 114912455598217) (lf 114912455598217)) (lf 62129856929895)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 1144030862041071700) (lf 12953460911) (lf 12953460911)) (lf 62128917192721) (lf 8121147479)) (node (node (lf 50031738724379) (lf 131956697071716) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 9371972933313251541088) (lf 16711622837) (lf 16711622837)) (lf 51683154018330) (lf 3227927)) (node (node (lf 1008911880453079196) (lf 9371999926323713490988) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8338874188302428700867) (lf 828755799320117260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772442819) (lf 3162463)))) (node (node (node (node (lf 548869) (lf 11543863340) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 8634031088580233429044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 7305649324896429572116) (lf 125908377247941) (lf 125908377247941)) (lf 65428391780423)) (node (node (lf 1155211) (lf 1008922873824018516) (lf 1155211) (lf 1155211)) (node (lf 26391299260428) (lf 8634058121173113978952) (lf 26391299260428) (lf 26391299260428)) (node (lf 8634058124478159274122) (lf 104465953521726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203907735759)) (node (node (lf 14027202705) (lf 136352327729216) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 9150639019429028773972) (lf 12148170899) (lf 12148170899)) (lf 132506252353681) (lf 69826438225983)) (node (node (lf 17594132414484) (lf 954848888681562140) (lf 17594132414484) (lf 17594132414484)) (node (lf 11732696719620923834398) (lf 9150666053121420951658) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1679517) (lf 3309863))) (node (node (node (lf 1204363) (lf 16643981319) (lf 1204363) (lf 1204363)) (node (lf 1324114368157466630) (lf 8412724202890844700724) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8486430125394151096454) (lf 882786897804951572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642343)) (node (node (lf 7527046286980976582794) (lf 1080983766665396314) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 9371999941716876279880) (lf 4228243499) (lf 4228243499)) (node (lf 14027432077) (lf 8781650092559614853200) (lf 14027432077) (lf 14027432077)) (lf 62129856913457)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 1117018059967332438) (lf 828761849185206420) (lf 828761849185206420)) (lf 5704933397) (lf 3252619)) (node (node (lf 4228112411) (lf 8486529180390187106332) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 936823496263729160) (lf 1581121) (lf 1581121)) (lf 1144037465621479630) (lf 3350935))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 8634031091878768312378) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 828753601639006240) (lf 57729796874309) (lf 57729796874309)) (lf 58830449360938)) (node (node (lf 1187975) (lf 94568469331996) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 9150611993433217990732) (lf 1450033) (lf 1450033)) (lf 14966989007) (lf 679987)) (node (node (lf 954862087049461892) (lf 123159932829786) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577257623) (lf 8855464095949909688410) (lf 16577257623) (lf 16577257623)) (lf 8120967253) (lf 3211535)) (node (node (lf 53328528777233) (lf 1008900880974135340) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 666609717644263436) (lf 4765294659) (lf 4765294659)) (lf 123709957996704) (lf 3342667))) (node (node (node (lf 1237127) (lf 1035930178205564986) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 9150503904843137646664) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362699792520) (lf 855785095410728998) (lf 114362699792520) (lf 114362699792520)) (lf 62129856897071)) (node (node (lf 5435957261) (lf 102266661453876) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 9150566961834990714964) (lf 16174686381) (lf 16174686381)) (lf 101553901350691461164236816) (lf 17114800375)) (node (node (lf 85232590957989897410068490) (lf 136354877866086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 9371999954911015813216) (lf 34088820293674) (lf 34088820293674)) (lf 14698569931) (lf 3162395)) (node (node (lf 1335331) (lf 8633913994989921583156) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 999900281742016524) (lf 55530505183301) (lf 55530505183301)) (lf 55531981545509) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 981883680853770292) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 828755799856988180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383)) (node (node (lf 1155085) (lf 1053958868151468039) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9150593976835685220424) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 999910180299456586) (lf 42336231399437) (lf 42336231399437)) (lf 131407411994799)) (node (node (lf 1812111379) (lf 119860189937736) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 9372062998708729348180) (lf 12550824099) (lf 12550824099)) (lf 8855446076609906933904) (lf 69826371108926)) (node (node (lf 88521223397517) (lf 9150539909450900865052) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405471) (lf 5460866824533992112136) (lf 106115691405471) (lf 106115691405471)) (lf 69825498701915) (lf 3244331))) (node (node (node (lf 1597587) (lf 17046790270) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 9150593965840568942644) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 8781650059574266019860) (lf 1646665) (lf 1646665)) (lf 62129454227529)) (node (node (lf 253969) (lf 1053965467167572064) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 8412670172889455689804) (lf 7449600047) (lf 7449600047)) (lf 5436465227) (lf 62129789796400)) (node (node (lf 10182836931262867980292) (lf 128657088397396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416606375) (lf 1117019159478976598) (lf 12416606375) (lf 12416606375)) (lf 6376054855) (lf 3211529)) (node (node (lf 6375858207) (lf 9371981903129110954012) (lf 6375858207) (lf 6375858207)) (node (lf 35738289045536) (lf 5903624713299868942348) (lf 35738289045536) (lf 35738289045536)) (lf 1144037465621381278) (lf 3260741))) (node (node (node (lf 13221568645) (lf 981883684142137396) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 8634058113476532584506) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 7453367399271520305184) (lf 57729259970569) (lf 57729259970569)) (lf 131407411765419)) (node (node (lf 1302667) (lf 123155772080156) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 9372062994310682837068) (lf 62126769446957) (lf 62126769446957)) (lf 16040714443) (lf 2023603)) (node (node (lf 1252017190627065862) (lf 125359358771296) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107986675349635222) (lf 8855491117547673960538) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1549304248285167688) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 1144008871808516140) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 828747003226963980) (lf 13624713411) (lf 13624713411)) (lf 7181492323) (lf 3260753))) (node (node (node (lf 1188959098322862084) (lf 1026926277485690944) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 8486457146985404858440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829174317131) (lf 936849888703545382) (lf 58829174317131) (lf 58829174317131)) (lf 110621361578709332567834670)) (node (node (lf 3288604689) (lf 123157382692916) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 8855446078252865290324) (lf 12953460881) (lf 12953460881)) (lf 123709085573321) (lf 2089207)) (node (node (lf 120407194820755) (lf 136355548954736) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 9150621013826612281444) (lf 105015911211163) (lf 105015911211163)) (lf 122610245001371) (lf 3293467)) (node (node (lf 11208532131) (lf 8855337974269622157364) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 828744804740546580) (lf 55531042021381) (lf 55531042021381)) (lf 55531914428452) (lf 3342697)))) (node (node (node (node (lf 548899) (lf 1138774) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 1053941275965440052) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 909828289731313684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846502)) (node (node (lf 81000834017446539126980612) (lf 123154362794070) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119165653132) (lf 9150611991234194735176) (lf 95119165653132) (lf 95119165653132)) (node (lf 42336164282380) (lf 1071978769453793374) (lf 42336164282380) (lf 42336164282380)) (lf 9372026984762366017742)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (node (lf 3557179428) (lf 1144034160575987798) (lf 3557179428) (lf 3557179428)) (lf 6107586627) (lf 140204243271902)) (node (node (lf 10537312397) (lf 1116978477548617756) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117039) (lf 999900281473581064) (lf 140200686117039) (lf 140200686117039)) (lf 69825364451415) (lf 3211569))) (node (node (node (lf 872488965) (lf 1080949681804935196) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 9371972909123995729972) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 6272613645666841002010) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860044872)) (node (node (lf 385035) (lf 1053968765970890854) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 9371900864724097204300) (lf 16040468655) (lf 16040468655)) (lf 5302214727) (lf 132507124760752)) (node (node (lf 117108525670547) (lf 14630469718) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416508055) (lf 1117024657037197398) (lf 12416508055) (lf 12416508055)) (lf 4353854987594686316566) (lf 3326217)) (node (node (lf 14966595743) (lf 9372062967922403770396) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 6493920523659648335884) (lf 106115691323553) (lf 106115691323553)) (lf 6510338081) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1035926879670681652) (lf 11074183301) (lf 11074183301)) (node (lf 25841543503907) (lf 9371972912422530613306) (lf 25841543503907) (lf 25841543503907)) (node (lf 7047028745) (lf 8781650066171335786528) (lf 7047028745) (lf 7047028745)) (lf 130857655943338)) (node (node (lf 1433759) (lf 136349911810076) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 1035944469373567060) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1712209) (lf 135255098540210)) (node (node (lf 10256777031044682629126) (lf 136354475212896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515701) (lf 8486529217773582450784) (lf 1515701) (lf 1515701)) (lf 52232909840411) (lf 3277077)) (node (node (lf 123708011454621) (lf 9150593961442522431532) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 7453205258689818394636) (lf 14161600707) (lf 14161600707)) (lf 15369789603) (lf 3211609))) (node (node (node (lf 1188989885118226438) (lf 1035937874518523976) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8633913991695749628042) (lf 9371900862525073948744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385855918090) (lf 828759099868315690) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 110621361574202983892762670)) (node (node (lf 10805715085) (lf 139650057355316) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 8855464092651374805076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 132505178579145) (lf 8121139304)) (node (node (lf 8043618172539944263818) (lf 8633886960198017777692) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466155389082) (lf 9371999957110039068772) (lf 104466155389082) (lf 104466155389082)) (lf 1794261) (lf 3244321)) (node (node (lf 11476983971) (lf 8265060178308352278580) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 8781343814799604269076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15369781412) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 8265096207105371308084) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 8781370836397368541204) (lf 125908377215173) (lf 125908377215173)) (lf 61029942616135)) (node (node (lf 221195) (lf 1117004867103031372) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1117002666804428872) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 909828291610361904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735783)) (node (node (lf 14026940553) (lf 116561118134336) (lf 14026940553) (lf 14026940553)) (node (lf 1482931) (lf 9150621005030519259220) (lf 1482931) (lf 1482931)) (lf 132506252353737) (lf 2039992)) (node (node (lf 18143888236557) (lf 9150485866255372320796) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 9150666050922397696102) (lf 69823350956091) (lf 69823350956091)) (lf 1843357) (lf 3211559))) (node (node (node (lf 1597573) (lf 15436177510) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 8634058110177997701172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 7453367392674450538516) (lf 127007083520195) (lf 127007083520195)) (lf 62129454243941)) (node (node (lf 6346382602072256233604) (lf 1008926172627337306) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 9371981927318366765128) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 909835983359918150) (lf 112713566560397) (lf 112713566560397)) (lf 9372022478413690945710)) (node (node (lf 12013756563) (lf 126457528238156) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 1117015860944044118) (lf 101716973625493) (lf 101716973625493)) (lf 14698569875) (lf 3187075)) (node (node (lf 4228128799) (lf 8634085118581622439964) (lf 4228128799) (lf 4228128799)) (node (lf 17114325167) (lf 882780300735184904) (lf 17114325167) (lf 17114325167)) (lf 140202833862875) (lf 3244351))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 9371999930721760002100) (lf 12416589989) (lf 12416589989)) (node (lf 4899528713) (lf 999900282681540634) (lf 4899528713) (lf 4899528713)) (lf 60480320979018)) (node (node (lf 647215) (lf 1117021359777448042) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 9150593979034708475980) (lf 16040452263) (lf 16040452263)) (lf 7449862223) (lf 974899)) (node (node (lf 810733704834072708) (lf 16107044950) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819161239) (lf 9150593986731289870426) (lf 12819161239) (lf 12819161239)) (lf 8120967255) (lf 3293453)) (node (node (lf 14966579351) (lf 9371846803936382615596) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 7453151215494289850380) (lf 869299194036617376) (lf 869299194036617376)) (lf 15101321377) (lf 3195211))) (node (node (node (lf 319495) (lf 981886982677020730) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 9150611986836148224064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699792580) (lf 828755801064947750) (lf 114362699792580) (lf 114362699792580)) (lf 69826572574827)) (node (node (lf 1140957193) (lf 11543429164) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 8265123246295321624660) (lf 16174686383) (lf 16174686383)) (lf 101553310987325458780586000) (lf 8523800679)) (node (node (lf 50031738740763) (lf 136354743648356) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 8634112177562782056544) (lf 16711688377) (lf 16711688377)) (lf 50033282596890) (lf 3277079)) (node (node (lf 8265006124671624773776) (lf 9150666019036560490540) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1613893) (lf 7453250294686092181516) (lf 1613893) (lf 1613893)) (lf 15772442787) (lf 3211615)))) (node (node (node (node (lf 155655) (lf 12080734260) (lf 155655) (lf 155655)) (node (lf 11611185315) (lf 8855392017465150701620) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 7674584206371291693076) (lf 125908377182341) (lf 125908377182341)) (lf 61029808136231)) (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 9150566955237920948296) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 107764488405060) (lf 1679437) (lf 1679437)) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 112163608428616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532083) (lf 9371999948313946046548) (lf 1532083) (lf 1532083)) (lf 8265082710607389065360) (lf 69826908110942)) (node (node (lf 15944663597068) (lf 8265096193911231774748) (lf 15944663597068) (lf 15944663597068)) (node (lf 11732696719070832476190) (lf 9372026982006338224234) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 1008926177527169180) (lf 3326247))) (node (node (node (lf 1335435) (lf 16644104312) (lf 1335435) (lf 1335435)) (node (lf 1324114368627269638) (lf 8486511179185817124916) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1035937878814244998) (lf 7674755343157132083220) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129454243913)) (node (node (lf 7527046286980775231620) (lf 1117012563415990362) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 9150666034429723279432) (lf 7449468971) (lf 7449468971)) (lf 13758931085) (lf 62129856716849)) (node (node (lf 29139004465171) (lf 123159530176596) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517749035156) (lf 1144039658134208598) (lf 99517749035156) (lf 99517749035156)) (lf 5704818709) (lf 3260675)) (node (node (lf 6375596059) (lf 8855464061865049227292) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 999873891047030792) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926708908190) (lf 3178821))) (node (node (node (lf 9463472261) (lf 900818890849321012) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 9150539925943575281722) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 7674593220167616217120) (lf 44535120437257) (lf 44535120437257)) (lf 495454789460115498)) (node (node (lf 1302673) (lf 102265050841116) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 9150621000632472748108) (lf 35737416622125) (lf 35737416622125)) (lf 16040730831) (lf 64877763379250)) (node (node (lf 7822230220957683957892) (lf 126458467762266) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855785096216887446) (lf 9150612001129799385178) (lf 855785096216887446) (lf 855785096216887446)) (lf 8120868937) (lf 3244303)) (node (node (lf 53330676293661) (lf 1035922479141011500) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 8781316788803793485836) (lf 5033730115) (lf 5033730115)) (lf 1859683) (lf 3178833))) (node (node (node (lf 1368199) (lf 1053944576715079738) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 954873077937373256) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362699776136) (lf 882806693175001126) (lf 114362699776136) (lf 114362699776136)) (lf 69826572574767)) (node (node (lf 2214731785) (lf 112162266251316) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 8412724220483030745172) (lf 106114751766673) (lf 106114751766673)) (lf 114912858317001) (lf 16712130791)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (node (lf 32438948806682) (lf 9150666047623862812768) (lf 32438948806682) (lf 32438948806682)) (lf 14698504347) (lf 3195163)) (node (node (lf 2617548835) (lf 8043681235024925491252) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 101164465848332) (lf 55531042054213) (lf 55531042054213)) (lf 57731139018789) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 14228185172) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 1008905279020646452) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167501956) (lf 828759098391920660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143297191)) (node (node (lf 42334217805837) (lf 1053958868151468043) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634470564) (lf 9371954905720602493000) (lf 96768634470564) (lf 96768634470564)) (node (lf 44535388872717) (lf 111063023288394) (lf 44535388872717) (lf 44535388872717)) (lf 140203773485263)) (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1008926169741606998) (lf 12550824083) (lf 12550824083)) (lf 5839167571) (lf 140204310388959)) (node (node (lf 10537361557) (lf 1008892084881113116) (lf 10537361557) (lf 10537361557)) (node (lf 12953575599) (lf 828743704423596040) (lf 12953575599) (lf 12953575599)) (lf 69825498701911) (lf 3260715))) (node (node (node (lf 1597603) (lf 810733704162213916) (lf 1597603) (lf 1597603)) (node (lf 1892519) (lf 9371954894725486215220) (lf 1892519) (lf 1892519)) (node (lf 44535120453701) (lf 1071938082557460500) (lf 44535120453701) (lf 44535120453701)) (lf 66527500738633)) (node (node (lf 385041) (lf 1080987065200279648) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 8486457149184428113996) (lf 11879702699) (lf 11879702699)) (lf 5436465223) (lf 132507191877809)) (node (node (lf 10182981046450943836164) (lf 131955623329876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819308711) (lf 1080992560946430038) (lf 12819308711) (lf 12819308711)) (lf 6376054807) (lf 3227913)) (node (node (lf 10805829787) (lf 8855491083462813499420) (lf 10805829787) (lf 10805829787)) (node (lf 4362469408) (lf 6051198665889813790732) (lf 4362469408) (lf 4362469408)) (lf 1144036915530023070) (lf 3342661))) (node (node (node (lf 10000375941) (lf 1008905281637974068) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 8486529196882861523002) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047094345) (lf 8191237162221244547104) (lf 7047094345) (lf 7047094345)) (lf 129207851638955)) (node (node (lf 1433739) (lf 125354795368476) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 981901273039814740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14966972615) (lf 1859795)) (node (node (lf 10256777031044682629126) (lf 126458870415456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287171734) (lf 9150639022727563657306) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1549304248956272712) (lf 3178773)) (node (node (lf 10625756967207516225552) (lf 9150566939844758159404) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 7453178237092054122508) (lf 14161584323) (lf 14161584323)) (lf 15504023779) (lf 3293521))) (node (node (node (lf 9740205138888510980100) (lf 1035933476740448320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 8634031099575349706824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 999900283486847014) (lf 58829979623499) (lf 58829979623499)) (lf 110620845065368920025317422)) (node (node (lf 5436088337) (lf 125356405981236) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 9150593983432754987092) (lf 16174817457) (lf 16174817457)) (lf 132505178595529) (lf 2023655)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 9371981942711529554020) (lf 102816351084699) (lf 102816351084699)) (lf 120410684874907) (lf 3326235)) (node (node (lf 11476967587) (lf 9150485879449511854132) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 6272586620770541846548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 57181383196708) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1116991671688151092) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 936849887495585812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071983720075411622)) (node (node (lf 81000834017453136398098442) (lf 126450683002891) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634421388) (lf 9371972920119112007752) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082885) (lf 130854232637544) (lf 114912724082885) (lf 114912724082885)) (lf 9372026984762366017710)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (node (lf 3557179412) (lf 1026943867054456918) (lf 3557179412) (lf 3557179412)) (lf 6107586579) (lf 140204243271870)) (node (node (lf 720662262378037388) (lf 1144000075715493916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117023) (lf 101164197412872) (lf 140200686117023) (lf 140200686117023)) (lf 69825364418591) (lf 3244337))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 8634112153373526245428) (lf 11208532105) (lf 11208532105)) (node (lf 5436416071) (lf 828750302701420570) (lf 5436416071) (lf 5436416071)) (lf 13282196226605860028488)) (node (node (lf 647179) (lf 1117019159478976523) (lf 647179) (lf 647179)) (node (lf 11745452199) (lf 1008918473160179788) (lf 11745452199) (lf 11745452199)) (lf 6375989323) (lf 132507124760752)) (node (node (lf 117110136283283) (lf 15033172054) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405095) (lf 1144046255204073558) (lf 16577405095) (lf 16577405095)) (lf 6510272597) (lf 3178765)) (node (node (lf 10671579287) (lf 9150395803058917769260) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 828743704692031500) (lf 106115288670369) (lf 106115288670369)) (lf 53332689952801) (lf 3260743))) (node (node (node (lf 13221666949) (lf 1053941278180196404) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 9150639005135377612858) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912455614661) (lf 828753601907441700) (lf 114912455614661) (lf 114912455614661)) (lf 129207784521898)) (node (node (lf 1695903) (lf 139648446742556) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333661712) (lf 1053958868151484500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 62128917192783) (lf 2023543)) (node (node (lf 10671546515) (lf 139653010145376) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 8634103170363527299168) (lf 16711622837) (lf 16711622837)) (lf 50033349713947) (lf 3326229)) (node (node (lf 123708011454609) (lf 8634103141776224976940) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 8191075021639542636556) (lf 15235342531) (lf 15235342531)) (lf 15772475619) (lf 3227993))) (node (node (node (lf 13490004101) (lf 1117002668079775816) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 1008916274136924232) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 909828291207708714) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507192090855)) (node (node (lf 11879456909) (lf 116560715481146) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9150611997831264501844) (lf 1466419) (lf 1466419)) (lf 114912724066449) (lf 2040054)) (node (node (lf 8043618171440365453450) (lf 9150395794262824747036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816283967642) (lf 9150666049822886068324) (lf 102816283967642) (lf 102816283967642)) (lf 1794253) (lf 3277089)) (node (node (lf 12013887651) (lf 9150503893848021368884) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 6272613642368306118676) (lf 125907571876035) (lf 125907571876035)) (lf 125909249589412) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 85771235328007) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 8412670159695316156468) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 828752501322055700) (lf 117111478853765) (lf 117111478853765)) (lf 61029942616103)) (node (node (lf 352267) (lf 116557292945492) (lf 352267) (lf 352267)) (node (lf 26391299309604) (lf 1144024264971305032) (lf 26391299309604) (lf 26391299309604)) (node (lf 8634058124478226456714) (lf 999900284157935664) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192058063)) (node (node (lf 11879587985) (lf 12885606464) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 9371981933915436531796) (lf 12550840499) (lf 12550840499)) (lf 123709085524113) (lf 2089087)) (node (node (lf 15944730714125) (lf 9371846795140289593372) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 9372026979807314968678) (lf 69823350956063) (lf 69823350956063)) (lf 1745101) (lf 3227943))) (node (node (node (lf 1204359) (lf 15704612970) (lf 1204359) (lf 1204359)) (node (lf 1324083581831888902) (lf 9150566944242804670516) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 127007486189767) (lf 7674728321559367811092) (lf 127007486189767) (lf 127007486189767)) (lf 66527500755045)) (node (node (lf 7526974222789667537028) (lf 1035947770391609434) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8855491107652069310536) (lf 7449485359) (lf 7449485359)) (node (lf 13758980237) (lf 936857581124190278) (lf 13758980237) (lf 13758980237)) (lf 1974385)) (node (node (lf 14161240211) (lf 136353133035596) (lf 14161240211) (lf 14161240211)) (node (lf 101167217918116) (lf 1053967664244621398) (lf 101167217918116) (lf 101167217918116)) (lf 981901281160872082) (lf 3195139)) (node (node (lf 6375612447) (lf 8855446047466539712540) (lf 6375612447) (lf 6375612447)) (node (lf 17114325151) (lf 7674737322161552801800) (lf 17114325151) (lf 17114325151)) (lf 140202833862863) (lf 3277119))) (node (node (node (lf 4630618117) (lf 1053936880133685292) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 9150666023434607001652) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 101165405372442) (lf 57729259986953) (lf 57729259986953)) (lf 60480320978986)) (node (node (lf 81605370723245044590002182) (lf 1144050653854679160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 9371954907919625748556) (lf 16040583343) (lf 16040583343)) (lf 14027448523) (lf 811091)) (node (node (lf 954848892909928580) (lf 16643981398) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577454247) (lf 9371954915616207143002) (lf 16577454247) (lf 16577454247)) (lf 8120885321) (lf 3326221)) (node (node (lf 14966841503) (lf 8633995055385167888428) (lf 14966841503) (lf 14966841503)) (node (lf 106115221553312) (lf 7674512144379207122956) (lf 106115221553312) (lf 106115221553312)) (lf 123710025113761) (lf 3244363))) (node (node (node (lf 581639) (lf 1008908580441292858) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 9371999937318829768768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 828759099599880230) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856929871)) (node (node (lf 2214731789) (lf 131952938975276) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 8486484175180238897236) (lf 132504104607919) (lf 132504104607919)) (lf 101553901283135817486237712) (lf 8523800663)) (node (node (lf 85231410240267290920763402) (lf 128658296356966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 8855491120846208843872) (lf 1531963) (lf 1531963)) (lf 14967070923) (lf 3293463)) (node (node (lf 1008911880453079184) (lf 9372062976718496792620) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505150531) (lf 828759097855049740) (lf 55530505150531) (lf 55530505150531)) (lf 8634112179769926238370) (lf 3244383)))) (node (node (node (node (lf 548871) (lf 12483387450) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 9150539922645040398388) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 8191093040436098662420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407143526599)) (node (node (lf 1400971) (lf 1035944469373550603) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8634085142770878251080) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 108864000032838) (lf 44535388921925) (lf 44535388921925)) (lf 140203773485287)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9150666041026793046100) (lf 1466531) (lf 1466531)) (lf 8855378520966094717072) (lf 69826908110910)) (node (node (lf 17594132365324) (lf 8486457122796149047324) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953575611) (lf 9372063010803357253738) (lf 12953575611) (lf 12953575611)) (lf 1826911) (lf 3162411))) (node (node (node (lf 1597579) (lf 16643981323) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 8634085131775761973300) (lf 1368227) (lf 1368227)) (node (lf 1035941177416278150) (lf 936830093333495828) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 66527500755017)) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 954875276960628812) (lf 4228243495) (lf 4228243495)) (lf 936861435992506508) (lf 62129454063665)) (node (node (lf 46732801122323) (lf 125358553464916) (lf 46732801122323) (lf 46732801122323)) (node (lf 101167217803412) (lf 1053968763756265558) (lf 101167217803412) (lf 101167217803412)) (lf 46734747664404) (lf 3318163)) (node (node (lf 4228112407) (lf 9371972895929856196636) (lf 4228112407) (lf 4228112407)) (node (lf 4362584112) (lf 5534689831825006821388) (lf 4362584112) (lf 4362584112)) (lf 1144037465621479582) (lf 3195205))) (node (node (node (lf 10000343173) (lf 918833289358835764) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 1035930175722405946) (lf 101166882275492) (lf 101166882275492)) (node (lf 7047028805) (lf 999900283084193824) (lf 7047028805) (lf 7047028805)) (lf 131407411962059)) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 9150639015030982262860) (lf 62126769446959) (lf 62126769446959)) (lf 13893198023) (lf 2023651)) (node (node (lf 954862087519248516) (lf 136354072559706) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107989974287270054) (lf 9371972930014716657754) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 8120967241) (lf 3260687)) (node (node (lf 10625612834976808796176) (lf 1053936877918928940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 6125012663782550487052) (lf 5033746499) (lf 5033746499)) (lf 6913040483) (lf 3211601))) (node (node (node (lf 1630343) (lf 1080966174479351866) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 8265096218100487585864) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 891813892429758502) (lf 1663051) (lf 1663051)) (lf 69826438324327)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 8486511196778003169364) (lf 132504104607917) (lf 132504104607917)) (lf 123709085573325) (lf 2040055)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 9372063005305799114848) (lf 105015911276715) (lf 105015911276715)) (lf 122610245066955) (lf 3244315)) (node (node (lf 2885984291) (lf 8265042163909842763828) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 909804097522712588) (lf 55531042086981) (lf 55531042086981)) (lf 57181383442500) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 14228217940) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 1026919677798563892) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 855785094202769428) (lf 1630279) (lf 1630279)) (lf 135805189808295)) (node (node (lf 80999653353768227677749252) (lf 1080980468130512980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 8486529204579442917448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 43985633099844) (lf 114361558171728) (lf 43985633099844) (lf 43985633099844)) (lf 140203773485231)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1035947767908483158) (lf 1482805) (lf 1482805)) (lf 6107603027) (lf 140204310388927)) (node (node (lf 10805813397) (lf 1035913683047989276) (lf 10805813397) (lf 10805813397)) (node (lf 12953575583) (lf 7305577260705321746440) (lf 12953575583) (lf 12953575583)) (lf 53332690001951) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 900805696709787676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 8855464075059188760628) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 828753600967917590) (lf 4899528773) (lf 4899528773)) (lf 66528037642313)) (node (node (lf 647185) (lf 1117015861950873696) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8634031101774372962380) (lf 11879702695) (lf 11879702695)) (lf 6376005711) (lf 16175186128)) (node (node (lf 10182981059645083369476) (lf 136353669906516) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819308695) (lf 1117021358502264918) (lf 12819308695) (lf 12819308695)) (lf 5839052823) (lf 3260681)) (node (node (lf 10805829783) (lf 9371999917527620468764) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 6124985642184786214924) (lf 106115691389105) (lf 106115691389105)) (lf 1843297) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1008905281906409524) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 8855464078357723643962) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416009) (lf 8191291205416773091360) (lf 5436416009) (lf 5436416009)) (lf 130857656139978)) (node (node (lf 1695883) (lf 128653330300956) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1008922871206690900) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16040714439) (lf 1859763)) (node (node (lf 1252047976952643590) (lf 128657893703776) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107989973884518550) (lf 9371999951612480929882) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1549304248956256328) (lf 3195157)) (node (node (lf 123708011454623) (lf 8486511174787770613804) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 6272613637970259607564) (lf 15235326147) (lf 15235326147)) (lf 15772459235) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 954873077803057159) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 8855392028460266979400) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 101166210678822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361578709332567638062)) (node (node (lf 5436219409) (lf 131953475846196) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 9371954912317672259668) (lf 16174686353) (lf 16174686353)) (lf 132506252353743) (lf 2039929)) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 8855491123045232099428) (lf 104466155454634) (lf 104466155454634)) (lf 999919527894007962) (lf 3178785)) (node (node (lf 12013838499) (lf 9371846808334429126708) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 828747003763834900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 125909316706469) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 1144013269855027252) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 999900282278887444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108012517094375590)) (node (node (lf 81000834017453136196747268) (lf 136348770959446) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 8634112164368642523208) (lf 1433647) (lf 1433647)) (node (lf 14027432139) (lf 7674737355146901635140) (lf 14027432139) (lf 14027432139)) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 116561923440716) (lf 10403111059) (lf 10403111059)) (node (lf 29140413874196) (lf 1035951066443415638) (lf 29140413874196) (lf 29140413874196)) (lf 14295916739) (lf 140204243140798)) (node (node (lf 1302559) (lf 8634058096983858167836) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1071957875511640072) (lf 12819325103) (lf 12819325103)) (lf 105784551419033653416149022) (lf 3260721))) (node (node (node (lf 2483101701) (lf 810742500255236140) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 9150620987438333214772) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 7453205266386399789082) (lf 57729796874311) (lf 57729796874311)) (lf 1925227)) (node (node (lf 385031) (lf 1117019160754192486) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 1117004865827684428) (lf 12819226795) (lf 12819226795)) (lf 7449731147) (lf 16174940336)) (node (node (lf 99516339626117) (lf 15301640278) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577405079) (lf 1144050653250650198) (lf 16577405079) (lf 16577405079)) (lf 5839167561) (lf 3195149)) (node (node (lf 12819095707) (lf 9150422824656682041388) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 7010429357724455305228) (lf 106115624272048) (lf 106115624272048)) (lf 6510223393) (lf 3293511))) (node (node (node (lf 13221798021) (lf 1080962875944468532) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 9371999934020294885434) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 828755800930730020) (lf 110514274869385) (lf 110514274869385)) (lf 1071985919098699946)) (node (node (lf 1695919) (lf 98967589650476) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 1080980466318360660) (lf 11879702701) (lf 11879702701)) (lf 62128917192781) (lf 8523817079)) (node (node (lf 86871553228934) (lf 126459138850916) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581241) (lf 8855464099248444571744) (lf 1581241) (lf 1581241)) (lf 51683154083914) (lf 3162391)) (node (node (lf 864779649745649808) (lf 9150620983040286703660) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161633475) (lf 7231862344203410636812) (lf 14161633475) (lf 14161633475)) (lf 15504007363) (lf 3277145))) (node (node (node (lf 13490069641) (lf 954875280248963148) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 1035937872303800392) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 999900283755282474) (lf 129207314784459) (lf 129207314784459)) (lf 140203907735787)) (node (node (lf 14026940557) (lf 12482953274) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 9371972926716181774420) (lf 3959857203) (lf 3959857203)) (lf 132506252353741) (lf 16712122552)) (node (node (lf 8043618172539877081226) (lf 7822257242551085383708) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 9372026978707803340900) (lf 855786745484361882) (lf 855786745484361882)) (lf 1794205) (lf 3326241)) (node (node (lf 15235113123) (lf 9371864822732938641460) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 828750302298767380) (lf 125908377182403) (lf 125908377182403)) (lf 125909249589412) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 8486457135990288580660) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 7231862348601457147924) (lf 125907571875973) (lf 125907571875973)) (lf 57731273252903)) (node (node (lf 614411) (lf 981901276328181844) (lf 614411) (lf 614411)) (node (lf 24741830492172) (lf 8265123239698251857992) (lf 24741830492172) (lf 24741830492172)) (node (lf 8634058123378647646346) (lf 101166881767472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192058031)) (node (node (lf 14027071633) (lf 123158187999296) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 8855491114249139077204) (lf 12148170915) (lf 12148170915)) (lf 132505178546321) (lf 69826975227999)) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 9372063008604333998182) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1745053) (lf 3260711))) (node (node (node (lf 1597575) (lf 16107266160) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 9371927873127721943092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927851487757353094) (lf 8191237155624174780436) (lf 927851487757353094) (lf 927851487757353094)) (lf 57731273498697)) (node (node (lf 7527046280383705464964) (lf 1053962166686400523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 9150639012831959007304) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 1071965570348154950) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913489)) (node (node (lf 7748434236364146507923) (lf 14227783764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167217918100) (lf 1080989262411497558) (lf 101167217918100) (lf 101167217918100)) (lf 1744981) (lf 3227907)) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751483038) (lf 891787499989942280) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140202833862815) (lf 3309887))) (node (node (node (lf 4630683653) (lf 1080958477897957420) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 9372062981116543303732) (lf 12416491657) (lf 12416491657)) (node (lf 5436416069) (lf 999883786651680794) (lf 5436416069) (lf 5436416069)) (lf 60480320782378)) (node (node (lf 1187979) (lf 1144050654123114616) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 8634103159368411021388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448519) (lf 811059)) (node (node (lf 954862087519248530) (lf 17046683734) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16577454231) (lf 8486529214475047567450) (lf 16577454231) (lf 16577454231)) (lf 6510256201) (lf 3162383)) (node (node (lf 1318945) (lf 8634031084182186917932) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8191020978444014092300) (lf 1597507) (lf 1597507)) (lf 15101206689) (lf 3260747))) (node (node (node (lf 1122439) (lf 1026922978950807610) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 7822338331533634011208) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514207752328) (lf 8781442903887011250214) (lf 110514207752328) (lf 110514207752328)) (lf 69826572574823)) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 8634058127770183745620) (lf 12953460909) (lf 12953460909)) (lf 101553901350691461298454544) (lf 7986798679)) (node (node (lf 85232590831888008332066826) (lf 131956831289446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 9150639026026098540640) (lf 34638576050203) (lf 34638576050203)) (lf 14967070875) (lf 3326231)) (node (node (lf 1008911880453062800) (lf 8412553066105004310580) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412161093) (lf 936849886958714892) (lf 46734412161093) (lf 46734412161093)) (lf 1876069) (lf 3277151)))) (node (node (node (node (lf 155659) (lf 13422911560) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 9371900851529957670964) (lf 15369281699) (lf 15369281699)) (node (lf 7822338331541218279556) (lf 828753600833699860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 127008828350631)) (node (node (lf 1663115) (lf 1035944471856726100) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8855446071655795523656) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1071965575314260038) (lf 44535388921869) (lf 44535388921869)) (lf 131407411994831)) (node (node (lf 1543675923) (lf 13422477384) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 9372026969911710318676) (lf 1466515) (lf 1466515)) (lf 8855446076609906966672) (lf 69826907979838)) (node (node (lf 88521223397525) (lf 8634031075386093895708) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405487) (lf 9372063014101892137072) (lf 106115691405487) (lf 106115691405487)) (lf 53332690034775) (lf 3195179))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 8855446060660679245876) (lf 1433767) (lf 1433767)) (node (lf 1035941177349128326) (lf 8781587009179482718228) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66528037642341)) (node (node (lf 139271) (lf 1035951066443415563) (lf 139271) (lf 139271)) (node (lf 7449468967) (lf 8265096220299510841420) (lf 7449468967) (lf 7449468967)) (lf 1695823) (lf 62129789796432)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308723) (lf 1080990361923141718) (lf 12819308723) (lf 12819308723)) (lf 117112082825364) (lf 3178761)) (node (node (lf 6375596055) (lf 9150620974244193681436) (lf 6375596055) (lf 6375596055)) (node (lf 4362584096) (lf 5682263784414951669772) (lf 4362584096) (lf 4362584096)) (lf 9371954918371161129118) (lf 3227973))) (node (node (node (lf 11074084997) (lf 954862086377865268) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 1053944574500323386) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899512329) (lf 101165808025632) (lf 4899512329) (lf 4899512329)) (lf 131407411962027)) (node (node (lf 1695889) (lf 10469687324) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 9150666036628746534988) (lf 35737416605713) (lf 35737416605713)) (lf 14966972619) (lf 2023635)) (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270038) (lf 9150621008329054142554) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1549291054145634376) (lf 3293455)) (node (node (lf 10625756950164884652048) (lf 1116987273641639980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (lf 7181475939) (lf 3244369))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 8412670170690432434248) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081294923) (lf 909828290939273254) (lf 50033081294923) (lf 50033081294923)) (lf 61030076833839)) (node (node (lf 5435957257) (lf 12080300084) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 8634085149367948017748) (lf 132503030833297) (lf 132503030833297)) (lf 132505178595533) (lf 17114783975)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 8855473108646722584676) (lf 105015911276699) (lf 105015911276699)) (lf 122610245066907) (lf 3277083)) (node (node (lf 2886000675) (lf 8633977045384704884788) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150469) (lf 999876090070286348) (lf 55530505150469) (lf 55530505150469)) (lf 57181383442468) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 1106006) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 1035926877187522612) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 891813891221798932) (lf 56630687899719) (lf 56630687899719)) (lf 1108016365720846534)) (node (node (lf 81000833945388945089052676) (lf 1117009264881107028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634470540) (lf 8855464086054305038408) (lf 96768634470540) (lf 96768634470540)) (node (lf 43985633099788) (lf 122058139566174) (lf 43985633099788) (lf 43985633099788)) (lf 140203773452463)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1117012562409111638) (lf 29140480991253) (lf 29140480991253)) (lf 6107619411) (lf 140203773386943)) (node (node (lf 10805813389) (lf 1053928081825906716) (lf 10805813389) (lf 10805813389)) (node (lf 17114341567) (lf 828753600028393480) (lf 17114341567) (lf 17114341567)) (lf 69825498701855) (lf 3178801))) (node (node (node (lf 1089541) (lf 1035913685531148316) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 9150611980239078457396) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 101165136936982) (lf 57729259987013) (lf 57729259987013)) (lf 13282160193960349040712)) (node (node (lf 253963) (lf 1144039659006836836) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 9150539935839179931724) (lf 12819243183) (lf 12819243183)) (lf 7449747535) (lf 16175186096)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577454265) (lf 1144042956669141078) (lf 16577454265) (lf 16577454265)) (lf 52232641372183) (lf 3293449)) (node (node (lf 12819112095) (lf 9150666010240467468316) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 6272559594774731063308) (lf 106115691389089) (lf 106115691389089)) (lf 6510338129) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9150611983537613340730) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 999887085186564128) (lf 57729796874249) (lf 57729796874249)) (lf 130857656139946)) (node (node (lf 1695879) (lf 131951865233436) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 1026937269984608340) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16040845519) (lf 1728691)) (node (node (lf 1252047977422446598) (lf 131956428636256) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12953526453) (lf 9372063002007264231514) (lf 12953526453) (lf 12953526453)) (lf 1794139) (lf 3227925)) (node (node (lf 123705863938193) (lf 8634085127377715462188) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 828750301761896460) (lf 13624729795) (lf 13624729795)) (lf 15369789635) (lf 3178841))) (node (node (node (lf 1188989884648439812) (lf 954873081225707592) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 9150539933640156676168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 1071957877524906022) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110621361578709332299202606)) (node (node (lf 9731940489) (lf 136351522422836) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8634103163766457532500) (lf 132504104607889) (lf 132504104607889)) (lf 123709085556937) (lf 8121147497)) (node (node (lf 8043492070650799079562) (lf 8412526031313100505116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466155454618) (lf 9150639028225121796196) (lf 104466155454618) (lf 104466155454618)) (lf 1843419) (lf 3211553)) (node (node (lf 15235063971) (lf 7822338320538517733428) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 7453178241490100633620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369781444) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 8265123228703135580212) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 101165002719252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1108016365720617126)) (node (node (lf 95118293082253) (lf 139646433148935) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 8855473093253559795784) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 891820485338775620) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762365821102)) (node (node (lf 12013723795) (lf 13690912844) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 1053965465221333078) (lf 3557064724) (lf 3557064724)) (lf 14295916691) (lf 140203706269886)) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 7305793433487435923464) (lf 12819325087) (lf 12819325087)) (lf 105785658228184424664121374) (lf 3309873))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 8855491096656953032756) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 828753601236353050) (lf 44535120453641) (lf 44535120453641)) (lf 61030076801099)) (node (node (lf 385055) (lf 1144040758518464614) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 8265123241897275113548) (lf 16040452267) (lf 16040452267)) (lf 6375989319) (lf 974947)) (node (node (lf 117110136348821) (lf 15435874390) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819259559) (lf 8412724223781565628506) (lf 12819259559) (lf 12819259559)) (lf 8120885333) (lf 3244301)) (node (node (lf 14966579355) (lf 8486403088396713525292) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272032) (lf 7231790286609372577804) (lf 106115624272032) (lf 106115624272032)) (lf 53332622835744) (lf 3342663))) (node (node (node (lf 73735) (lf 918836587893719098) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 9372062984415078187066) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 999900283352629284) (lf 114912455614601) (lf 114912455614601)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 112161729380396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 1117009263874195540) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192777) (lf 8121147495)) (node (node (lf 1269787) (lf 128658162139236) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 9150612004428334268512) (lf 12953526453) (lf 12953526453)) (lf 51683154083866) (lf 3211543)) (node (node (lf 1008894837821505680) (lf 9150638997438796218412) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (lf 15504007331) (lf 3342681))) (node (node (node (lf 900799099506311300) (lf 954875280517398604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1053952271081717832) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 101166479114282) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090831)) (node (node (lf 10805715081) (lf 123157785346106) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 8634112170965712289876) (lf 3557187619) (lf 3557187619)) (lf 123709085556881) (lf 16712122552)) (node (node (lf 1286173) (lf 8633913981795782049820) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 9372063007504822370404) (lf 1564735) (lf 1564735)) (lf 1843413) (lf 3195173)) (node (node (lf 1351717) (lf 954862082821095476) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 7453205263087864905748) (lf 117111747322053) (lf 117111747322053)) (lf 15369535652) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e363c682629b2b36540384dfb810604440c081649bf3178401a4bff97fe060c0c08bc297ff2f640c28bfe9a9b0a8c07883ab05a51e3e6a6878e9b1f06a40318d8e99a71714669442f80da10ba6d8c1b90b61366e67785b09a4335443d3c7e90f4d1e161568063035236c43c28d208f13366c3c4438b855a06a41b38d2107161e163c287ff0f451f263d487c88ed320043b44d419a4209746a04df7806210426fac08b037e37a26f9c1b501bd37c601984109a7334e41324cb1811a32c265cc051197137be15f86a28e9b1674372870c8ab7156c365422780c6089a062c74d01891ca603187289bdb042426380de9bd7145c6594de98212379e26480de9a8b351404c4de585c2037a6f1c2e301bd1d663fc87589bc31aac2724ddf875607326eec08502b1376e3da872e9b0b36140e94dd9879a36f26ebc2a71a41375608487469ba71edc3e1c8030f851d1e04682b301bd1216047848480eb017c062874710021cbc03a80071a450bbe17780de8f7304140ef474b818a1d1c3a588010ffe1cbc3dc807300121062244c08f0911374603582b501bd373e22584e29b9706a40418dca9b9b13242d94dcb822605626e4c0390131357e07684b91abd371e258805f079a10fc20d4dc581da12fc3038d5e9b871f2c27247518ea203126e0c0c50e8e200439780749b7f017c0a94dbd8c8211ea6ddc5bb198936e639987ce9abf111402f8d5e9b6f1d1c0624db586ce0e2a691cd23044d36b602f8dac9b670ab46994db186ce0e1a6d7c0eb00f3017c03c4dad807a01c26d5c0eb054234ca6d4c05f007e11440394da787560b626d2c5bb09cd34ce02f8d510fd21e241128015000e34ca6a8c05f0e6e1d946a847a58ff21e926d1c7610ed91e563f487949b4304546ce4d9f85721a8a6cec069038605723d7c7ff0f5d1efe3d487be9b371fa43b84d459a8a03123a4c749018934ee1b380c51a760592662c0c509ce33143a34d9985721ad26cbc3fb042136566a481cc9b27017c071809500e63646399873e9b1f044c0a8426186ce09826c6c5170b1e157a6c5c2b7074d362604282609b0f017c07581a1039a05446c2c7610ef1360e3ea87a90e8936063ca87e90e8535a604480fb052235a246ac931025e23526bfc65f0c311d3e3a780c499eb0bf418d478d8f1a33d41694d7d86ba0ef26bdc237069935e611e83549aef1b942c9870e8eab1d5440187309aeb132c06f4d7389ae16ba396c0f70e5935c617e83189a73031469c878e9adf20043c64d6d8ffe1e126a4c7790e671ffc399415980c203146a481589ad71e3c6a682d48e7b200c39e4d1f9a3e0b526b4c05501451ca6062874b0e521e141154d6790061e3a6b2c1d90789355e0318d569ac7067c0c180c5012e35163a388010e751e06073828305a91cb6044804b01451c8e3c087890e461cb439787bd1a8935863a580c49abf03143a3874b0e461ca439787b91a8b351403a4d5d818a106c3a58d5b8ffe1ee26acc7890fd21ef26abc1ef044d35561e685370841354e06f802902b93546038800502a1353e39e8d4d90061e626a5c08f098a037a6a3cd4701891d863ff87609a931d843ff874a9a8f1d3467281508f3f1cb43cf4d458012106a3aec8010eb9350e0388d1d818a3474397476f8ff21dba6a0ccf705a534a60318d29018934be69787809a7f069c0a84d3d90021e023b5c8030ed51ed640087b49a771dac69cc8030e9134de1dc83a69a6b1dd40e74d299a521d3a0bcc08b02f11d8e3b187f90f0d34ce0a880711a631d74697c8010e5d34b63bb8d2b90061d5266fc08f19bd34a61128d278e5a1e22692c5cf0c85348e3c480c50e5a1d3a0bec08b02f934860f7822482fb04740be4d1f818a1e5c68ec8010e8d346e371870c9a33022c0be4d178dba1be268ac6830e3506260b081889a271b743874d1185920eb2687c303064d34263768d089a1b07dc01a4d0b83960eba684c3630dfd0bde08383c485cb0bdc17280de9a0f00bc01885e49a0b07f415f82729a070af41384d01857609ca28dc5150a360fcc00d87ab10021c8267fc1f503e60dea67ec37706f602340f982bd04e533ee2698cd099db15fc0f081df036e0ef2660c3d719812ea604784cd07ae12225d2cced175211045d24cf985aa33de3c08cf590021e5a679c0cb019e16aa678c06d0db2183c2174cef819e036c0ef4ced88a610ec5d3442780da109a675c06701fe01fa674c009000a0004259843b0a6a10640a98ce78f7633963fc876299c70c1419240d781aa035c01a41f783ea07dc36c4ce180da13342134cdf899e122266ec06d0df61bac2174cdb81fe06d40ee4cd98d6a1af415c8cd789ae037a66ac11b0a49334e2648cd1837216aa380c6eb0e01333e2c885be999b03fc0da81de8fc320043f041e7822a05120f0c1e701960782665c6e90dfd33262e284c90a21331e27187b5198b20043e54cc385721a82660c08f099a120265fc21b0bfd32de04783d1196d16b6263806d08b60f3c21445a98b5a036c2d44cbd8372171426485ae9977019c263845f085132e6033810308c201fa65bc49b098a120265ac4c708be109a108c221042200d2659c4730ab932c615f8274995f07e4138450588e6158a278c4f10a0a037a590c12502ed147e28f8af10a7e2c8228fc5430a922b7228ec51d0a3e00d2656c58f0a2e1572655c2d10509) (q (ReplayFast.packedGroup 6 0x3c2e35f870a9e1303ec0534f07871a0c2c1ba4f058b9a17ba781c21306493c0637686fc829b045c0ba4147829a007c0a348bb8cc61c32177c2ef11763bfe37686fa88270f5c214440d881a008c20948af87a2103a44dc6fb111b1b342fc42ef913622342bf82ef115d3bf6182837a9df70bcc35b43d38da617e42fb805d07a6103a44dc53f11350ca618183289df309b41bd4ef78cc6191a77ac5d50ca93bce0ec83be9de3100c2fb45618b221582777c2f307893bb615e83a69dd717642eb803485df150c44d42df85be0bba774c68b01bd3b9e378871c9dcb086c1924ee384da195a770c5d50bf13b7e13683749dbb0bf41b54edb83e609ca76cc087010a3b4a76bc2e707793b56264850901bd3b4e2e786489da314542b14ecf80c61ef46ad8d271ac200441134ecd810e12f43f94ecb811203e406f4ec980ae0292763c581090939fe0838e7e9d8b1cf43db4eaf879a111475b41d789a606cc757856f03ae16aa761c1b9020e379a676c0610a6e33b467381529d83061c04a438785460eac1c34ebf807e03b422880729d7b176c32a4ebb85460eac3a787a7070d3ae601f84391d6f106c628cddb00e52f665ec849318a13ad602580a49d67022c2d285a301be00940bb4eb1837604740ba4eaf8ade2c82756c6a70c0619ca734c0951cd2073a755c1ad02a13aa608b81b3031e05d2753c0e9008a124c04c4d6b84fa07b46b54ea59d0e336a751c53302a537e60e0815c8c23178c6fc460d8c1a184436c4ea187b60f6436c4d3b810a0aa469d4d39810a0aa41b38d389d3f34bc1134d8f9b1e1d8c112419980a6066274ec01f02b93a6e34487189ab335641144e9986060c9274bc4b50fe53a5603481c101bd3a4e2e281e49d2300e4225849300e63a3e6c880969d1b1a4c38c4d358eba34d2745c5d50bed3a2633e86589a530a9c0f780851a513a1e173872c9be701a46f94e8581b20772741c5cd0be13a061558d609cff17140f14e018752380273ec3670352059273dc30b06f50e461c880de9cf30adc0e28de89cef071466b4e758d421a7c2ed865a9ce716f42714e7187921062737c67f01bd37f60e080691bf939b630084289cd7057401884269cd31cf43bb4e678072060c6ca4e3d89ae38f2732c4d3085d398e15086050d5219ca66bc2c519ad3986269842c9cbf175432d4d599ab2107a72ec7570e7d396e03c8db909c539661e78e5789a6109a71ec7171c7939563b481669c0f1ccc3ab87611c0e01ca729c2fd06d139462638e429c9f124c04b4e4d898e109a725cd3d1bad39262de81ce9c8f054c672801a9c8b131c285419981fa066425480a49c870f3c2134cf9854218143548cf9044d390629b81529c7f1fcc69a4dc38fe6370a71ec2c50d4138ee01782229c7314ac0994e378e2e16cc71ac5770b6138ce0e285aa9c630f3c2174e2f8c0210ba716c36502c907de0fb82229c5734bc6eb4e298b060772713c73300e5389626a83cf0851373e07684551b9d388e0ee858303c938863978d3d0449387e38b83a69c3b0f2420d4e1b898e10ba70cc5030d79385e1628e1589aa037a709c4f90d7935ae14f8d6b04c538463e584e29c1f00bc08f8327044538360cf818100763652705c0fd094e029a704c08504fa07b43c64e07826614f40a94e05820e077a701c3d507a61b626f6c1ab0fe537660388d311a7d373e35584b709c9372e2c381489b9304540ae4dc58f2235b46eb435385520d9c0f782650f2235b4112434b86961b441a94dbf8456358e6ac841a9a83018c6a0478d853e1e326a2c0811a89348e0318d228a3703946b145198a32146a6afc0871abd36f61508dc48e470194391438b80c60e2a130c08504c136de0778dce9b4b12d46d24da78546369a6d5c0871b79364e0438dd89aab0ab46e54ced89763552401c0811b2520062c38cec8fff01b46f647fd834236fa3fdc1a11b551fe60408dc880e3017c038407780be01da039c05f00e505960418164844b018c11240998102026204ec0810139098e042826282cf020c0b34169810605a220ec0650839106e032841a812b020404a4477810e11da20cc065083110860328420883f019420f422980c608a2115c0630455054e030815282ab01840aa415780c2055a0a8c06102a111d6043847488f3021c23c40978102025a04dc08101350996042826488f7021c23d47278ffe1c9a3f6c7ff0fd91f6e3ff87da8eaf1ffc3ab47f3900236da390c8010e411fc640087f28f8320043e047a98f521ff23f7c7a90fe11fae3d487ea8fbf1ea43ef47d58f521f523d9c7a90f651fa63f487fa8fcf1fa43f747dd8ff21f9a3d6c7f90fb91dee3fc877a8e4b200c392477f90061eb2395c8030efd006e395801a8e4f1c9c00d47258e4a006a390c72100353656075805f1b2938061b381a905520e1a6ebc0631bad34fe08980611a7d37ee0cf8dfa9a0b02346824d01811a3402681c08d1a0532d60368cb49993041c6644481811e1202055c0890155029e04480a68907023c2414487811e121a13cc08d04f109c6046827084e702341394275811a09d2657c08d195d09de0468276885301b4214407f80ce01fa052c0890149028e04480a281530224054415d80d20572590c08b164105de045817682eb022c0ba417b811605ea215c06d085510b6036842c9bff1bac37d4ce187ae33826fec2c51ae9) (ReplayFast.packedGroup 6 0x3efe0778fbe8f8b0f2c3e24f1181ea3c427aac0631ea9411e07581ce9ea712d47a94f3381de3cca676c1af19d936d61548db49d5b13047564eb3837e3aca6c7c2ad1b1d335e0448cd69fe304447f84fed80863fb25d0c44517413f862218fe09f4706ac7d14ea3835e3a8a7acc4c11eb12a7e3128a9e9c9f03a47274f4f856e3d3a6d1c1131b453b060208ec09d2303a47484261855209826d2c0f31b49369e0788da69b5712f46d54d938972364a401c0391005402625890088d3706fc34d5045837e40027f9c0411fe5410e0da815c9f7704747dd50418c463c1273fc1b91cfd1fe607187f88adf06fc2b74d058c9e3412657c2bb195d40fe13982bf05661aea81ec60b0e4540ee3628562a073020c0428edca06f033406782730066120a81ac4d7057e037a819c5d10c9140c61f68498a05f0c2c1a6502d872e3e92815c37f1f491d2e3a580030026314275bceb7045140a636a861ca04f03b439150258dae0d42811c3c90839408607e80a8a03f09f46a6501d89a20afc328869c8e473adc391501b89ae071438b85ae9927324c64d864118fd40661f68f3a903320bc40a853f10311b9e37386e10dca2e1a80bc109020a172280ac6310c5618d45b84fdb8cce198c54e4ba59fb62e92809c37b051633f27edc4431fb5404658183ed15952a8631186310c5e2a8279fca991e7e2a522b7c1250add335e03380f719ad403e0f582ad04493ad607b8eb4a01b01340f3500b8bbe00d2804c3cb091a11d2680c1f91a010fd602484490bd60fd234dc4cf0ae216ba34cc69901ba1a6a803c26d05252e4e6098b93048a3012802c2a301ea33163568cc491331b7c37c4885913222242a188849133152429f88989f6b182c7da500383220292800c57102ed3ffe0d080f102b13d7e6c487951ebd324664c8c910c8231f27fec1af1c813fee24d8cb71ff315e42074ff785a20eca7efcfdf089611446524ff5848617e27f9c18701ca025a7f8c041030a04ca7f7c7570ed9397602080e51cb92e8621e8ba09fdb0a0c04c4fdf9fbe32727f5c59d0fd61d9a7f4c1eb044916863b387eb0b413f9e0ca81de9fcb15fc0a24fe381da0a843f981590e5e00140384b9f888211345cf4fe1889e116464f4d5783de348a5d3c2a71aad1e66395879897472e9c21a8ba29fbf115c64f4fdd8d860c6a7edc45508b232925d0c43717413f662e985f88a37020c28d461f834234ca30dc61f0d9a186a72ec1871cb93f5e36e870a9fab07ac7de4fc78dde3f1a7e9c3831a253f461e684749cbb025c72e81329d6f00640038eb69f9f00fc03983f51f9b1dfc3984ec59d8a025a75cc3c91d713f2e113876302a53f2635982529f8f01b403586830c3d3f162c481de9f8701b40358fc18ba618727dfc7350f7610fc20c800900e50e1e0d183869f7b0a8469147238e46089a7ddc1bb02b93ee61e4843508313ede0f58fb5855e089a7d9c4e31c4f389c3e74fb1809603dc03f4faf8046009c01680330a3a14ba3e2c4b1091a11d41f987af0f893eb626a84289f57128c7d4c3d109013e9e088818502cd3e96378871a8adf15bc68c4f2b86ce09fc7d28165000a00547954fa58ee21dbc3ca874104c2001c04a4fa38ab205a2795c29f1e553e860d3811302a53e7e03081af0e9d3e761ef86d89f3715c46604f9989a219341ef848291e7076c1ae83be91a723cc469812f1259354e0348d529f2f024c0c64f958dd21bea7c9c6831f231bbc38c4e1b88ce386c2354f8f87d6173c2f64f8d8de20e5c38e4f8b836e3c927c4c5d30bed22be2fc85f700ba22ba7c3c5910ab93e1633085d10c853e0e1fd8407006937de00f8df69f03015c0554f7f972e31ac21c8c6c9efb318c637864118ed087e044808d043e0a6274fce9f00e53dee63f8beb04fe321a68ac6ef1a292f861418be09ccf067c7334f7987da17b27bbc2051ae13dd610d85f897fb2ff45fa818317753dce10b829497f7022404682ed052d2fce12e8bd5811a2fcc5ea8183030a2fea5eacbf3011202345db818117a93dc623986429edf201c405812f1029372e2e7825d08e6192261cc089005200740458dcb03352fce044808d01162f3c61c818717e53db601c8eaf89723aba7b5c08f011a3a227b4c21305313d9e2c8855e9b2300e40398d910ff13d9669881509ec7015c053436984ba0da27b0c1fb03fa1b627afc085053e1d3a6e9c4b9079a10846e9847a9ebb04242874f5b897a0f3430584209eb3182c20f4f57810e12ec3f94f55855a06c46b04f538b6e16827a8c0fb051a029a7a7c1051e9b06dc06f4f4b820a3d260dc80de9e8f13542164f4585660a2c7a1c1f304e13d06027807e953f18cc3178a9e9e7f18a43168625152d3cf628a855e9e77173c2f84f39891e12345df4f3785a20eb2628cc5108313cd608380f917893cce259843f18a2107a798c6411ad53cbe01c848f012d3cb62ac84749e5709fc04a8d811b113ca66dc84e49c73011c71c4f278c8219d2792c08d057a037a791c52b0a9d1d56227852b0eaa01ca790c10f02262eba3aac75502653c7e0918d189b47069c0b28da302a53c7613f81ef1b113c6e02e80349e33177437986d89e2f033c06687170d3d1e3e14f82d30f1e362278ac29f03da09f41314f138982180c20d4f118d560b62209c4cd08251bfe1b88d0286b70d6c37f4f0f8c8a3c361bf825706e9))) (q (q (ReplayFast.packedGroup 6 0x192c4bf89af1da61ba44d68ef71362058452c497f8c9626cc82b8ba904ae11b44d78ed30dd226c432386490cc2172c3108a5302c226a2374caf913561ba452a464b84ae11b432589af1da62d2477b8b4c8c9726cc82b8ba904ae11b44d78ed31692191c32486610b9618845a3436b8af6078c1b584df08da27a4325897f131e26d428a89970ab925fe26f864b04ae11b45178a5d149214542ae8599149d192e325825712fe0dfc82a464b8c96095c5028a2f82c23b72502ca4914b614fc52749e98af6078c1b58a51133a2b9c4f3c12f19e9137e4d986b70d6a0acc26284de9367134415f84de936340ec324436b8af6078c4d7836a8c431bbc31049af92ee09e406e8489130b0f7c51f4979856641624bbc1fd20f50dae12b846d140a25e4769836b13ce28840b0897692f327a451186e912f1224632f902a8dd30584768464b8dd2414c38c82bd09a2137e13c80330911078e841857b03c6137c448825708da261432589af13623bdc5828649136e1afc53c86350df126c65858ae71362160457749b18b22153453989b713662bfa4d7cb091dee2c42325c25708da2c1c5878b0d0c962c044db89a594ea151456e4985934a420c2bd81e309be224412b846d135e28bc5308ef70c8e192433086c70a9626c44db906b130926c683589b094c341d453089b70a7e152c53f49978b32265a530c53f165a28f63148d1686c70bec1b14a2f88da29845178a3d136e291629f854b150128f629f864b165d28be29f8b3a935f095c23689af145e3bdc32489b90b961b14363812f152d28be5c68b532116282e2c08b66935f11b45c48b8f0c962e0c4db8aab0a7a2ce24d2c57b2106078c26f889104ae11b44d28a09141e3bdc50549a588da095c84181e30af6137c4488a45134a16044d749b788023e224d7c9af1dee152451949af8a9228ba4d2c581210d26860dd811d02ed224644885811752095c23689a1134a26bc32386490cbe19842e58a8915da2b946568ad8935f2bc42a18adc934b2c3432386490cbe19842e58a891605268644885811752095c23689af147a269432386490cbe19842e58a890a9226824d2c549134926be4488ba904ae11b451e89b70c8e192432f86610b962a244d74a3d88da095c4488a3d025e19242e586c50d8e2a5e18e852d03fe0f8c2fe4a3d91222ea412b846d147a2a5c50586470c92197c33085cb1512281a54bc5810a92284e29f8a12947b192432385cb0ba2197c51e8a898dde185a448c581112216045448549163d2a262c08a47a0d22d9a51fc3d10bed137e0f190830af6095c23684df147e2c9c8304a3f94c228fc5238a890c5e345c83a4a8996f214fc83b4a61960e2e2429f8b32935b3b4c77b89ac948f2e345a985150aba166459a4a3f961641e45844a3b971a422c5a948d58a922822448caef1612150c56d44e19fba1be226fc3a120a90ec6200906286c7057c1bb418d839606320f1c4df09a2131425780db019e15ec8429083175211b42458581094a12841b1906304ae078c8308b5d16a23b4c46a85471535078e0f1827b147e28ec5838aef15ce263c53088910b22072c62a8c5918a62f6c270866b0d5601146a28385076128ee12b8a3b147e2d445238a8d16b6268c5a083eb14cb04bc28a852c948f422c2a38a88947f2d545b48cad166d28ee8258a051486422c511436389be036c0678362946b0b9c82d49b38dc6199c38543638b020b9c1b181df0789235677b8ed30a8e2a5a318d08b1511137e2bd84890062008c0a583d107be42148418a471752095c2368581094a127468485f716a22dd451a8a3b09be2a345b18b5b15de268c5b48b650c62199c0978c3289bf1c0c55281e111aa299451f89b31fb62e5426f8c2c96eb1bac30b4b5188ca3c04552c24704920a6a51aca3520fe2d7476990611dee2d245b789ab0b2219b40978c3093672dd45528b0716a2309c4d9812f160d29965c58a65136a072c6004a3f947e300a5cacba11fbe2e5251fcc310b7630ba46dc12f11b528ee51f8a431476288c51689ef0cce164426f8ca8a10b1ba438c84d109120f741ef9084a11714547c3508985d21aea843ca2d0a92290258fc53f163d421637486d906da1c726e1c0f51b85420e1749082984f16441f58c26a107127435e4a539da6191c52a866114a542061c1870c960b3bdc32386611609192e2e8866d0c9541fe7698b7d16e61984323507d8dc2287251aced3146a191a7edcfdb15492e2e5c584df155125fe729897ea0f707cc2fc5079a0da2bda593cb270a7e3b4c5bf8ef716f541de59a8b2520da2cca83acb370a7e2e32593ced3164e3bdc5954a359472198c51a4c21982a30843848c1ca0e71b1c18d50718cce346a837c1b301bd2d767698b5d1dee2d82836c62f1a2d267e769864915d6267c363906b825e0c6a834c53b1669419e097831ea0cb085c2fe5063842e17fa830ced315fa3bdc57c505f8a8e15244c1505d842e17e282dc2170535416615f86b6a0af07e415d8278a0ab1c7c38e86ef2039414e374871ca0a3151c2a4853b1505413e2a3853b121d41362a18926a09728a47698a2c940b28147698a08a0931b2418d4a47857e1a7a1b5c6490d8e173c1b589e6948b291c5228ef714813ece0778fb29e570a8c7954e6981ca39a269dc1a91a7534e60d48d389c1f0454707478d810a1e3244cc6251131) (ReplayFast.packedGroup 6 0xc406d8a3e8abb114c2268441193912562bc812c83c7176410785f8825b15a451085690d9604b424a8af703c62824584855d0ad21b1c52d8b0a8d8f271c1028ba90dba0c6437c86c70c6617c453984f9160915762b48487130a04b424a8569090e0f7c1ee8af70dd2157458446e9892a04b42b48487090a0f442628ba911322bfc7c98b0b1a2e118c3198a72892b12542b486cb94c212241ee83df0abb0c2c37686d889df1574507449594b615a451086cb0ad213bc24a846d161d12562b486cb09de04b457e8afb0b021b745d4846d090e2ac41e88463158e29bc24a84531a2d1b2e09685690dd21b2c23686fd15d22bcc3b8ccad15bd0df6185837c8dfb11b449486fd09f21dc457a8b551a2d1dc63838cad1a2e18cc53546fd88da2ea437e85cf0c92349412b865f0ee22bd468b8b550d76186c11f84688ee31c1c2c885611a26057c38fc37f06f11c1e6568ae08dfb2264576854315b11ba60968afb12fe2baa365cba9090a121c26284d107a21b2c3748ae916222bcc55b85911966145c56f46e989be226457684630a9a29c2365cafb15d6118c2a68a6e8c6332b44ff455d95ba281a096ca5b02590fc63f487bc825b15a45058569025a0fc423686310aba268c845899c8c6326d42aec589174104b60968569174212745d486b50d7a2d4426886a309121bac1ef86fd047a1872277c4c509dd04b6096858117f104b62b48a21025914a656e8a2a862f19b4371870a82cb08cc54d412d87e215a4236812d02ca14a428a83171386173c6928ed304ae1574768870702be2e5436543178a2a1b744cb85cf062e2cb2294cba908da14a44e18d250cbe19b426f8b4e8a531b744c785cf165a14a418bc6cb0a560c5c79d416582ca18c48458a308c63145436e85491452173c32486cb04ae0bec3744165943e1524512412d88da224c4e6812d0c621c7a096c5150d4a0d945738d251da62cb4155812d0aba3b4426181ab02ca1dc43f488990ced27365a2854916ad26a63618318912728e45138ed30c63095c18586e88a270bec1ba43f18ad228841f844ef89fa12121f8c17f09de11b42b4889303c626a409789e10a261bd45308489090a00cc018802307a2088c0a583f109fa13e459d89cd040a301c1f5863115190fc6530848907a20f1c37a812f1752282c59d89cd040a302c6048c07181a12d403283f1063a0c0417f87250a621edc7dc49cd93ae14ec4e64a0b94c23b1a289c46d0a26277c5bb8b1b1476282c5664513825e144c50a858115ca15244eb4a158b022852289c12f08da295428949e196f22b944f049a988da288c5218515135215720f1c56903c62e8250ac54916b5267e1f6852c8c87057c1bc44ef8ad228844cf8bf903c628542b484ef0b0204bc23686431a4a197c3368ae517522cbc5308b2509120f7c5ba89bf0a8e2752321cba908da270c530848907be2b7454a865f20e6190a54acb2516ea2d642a38a9493872d7c8458b4a89df267c5fc81e3142a15a42778581165513be097817f175211b4692865f09de1224019803100460f740a5822313861ad427c8b33040a3cec18e8c0907d60bec3018f191545270e4538f8f040a2c944e144ef88da349432f84ef0d692cae5b0853b1655267e2b4846d133e197c2688489006205fc6018646933f15a450a8bf9144205fc23686b5098a13f42448031133e300e12b8c01861628124cfc17f0a92267a5fcc569174128562b48ba1142a11b4692865f093a1ad25d0ca6109091ba6374837a972b0bec1bd4a158ad211b450a8a21930a29842444a15944228e428a855d0b322852289c12f0a252e2e3f387bc96d304bc1f68a5896cb1b3c38e4b0f961e34922b4c57b0ad12d8e1bf8d1096bb0bcc1de4b5595d618cc5364b519b321af25a6c6b51b3e1af25a4c6d519f92d1e29f854b14f52a263798a8896830bcc7094b3f840a419a59dceff16ed2cce77f8b2f964a27042a386b509fa2762596c31f06361b24361852d0bd61be2593c2f51bc52c9627c86b49637024c8184b0f8cbe1ad2583c7190cbe190a582c3e308c6345c2268a729603015405549db8cbe276a563c3e30df211342318a6e93b70b2435d449987da3b4c24c8281203127161ee8f9c8a2727144ed83ed0a5a144c4e64a55958e024c24c83ed14a92b1e5728ac695f33f6430d82370d752bc60ff8fd895cf15245b04ae5840a0c7a56ec5d10cda190a2b4c5690ad639ea56bc5030d692a96185838d06ed2a6e379902e8ad315a45308483006625e64bc8272850f024c1434a978126126253fc055014926262a1898894eb29fc18e45698af615f42b48a74951308cc30e4a7f8d9214b253ac2e905260a5c35e821501fa0292530c4c509a21ad252ecbf91806060c5e5409181220a6a2b4c56914b70e847734a59a09214b252acb770a7e2c922b4c57b0ad20ba435e84c509061adc6f78a5386163c62528c3d7099a120a524c217052526ce1e8906483c7078c25289b2947f05dc73d49938a7e264a50cc39f06e928161bd89e986ea06f40bb49b385d20a5a453c5cf0bdd224e04188a71da2224a4d7c6e50b321c3a4d6c5911a2526ae1ae834a83c716240f149a98b3228624cbc53f0a922c6a4c7c549167d13ee27d80de92ff150c56b471f9da62dfa374c15f1da1192e364831889bf08cc30d436b87421c7a0f1c57b03c6095c23684df06d6)) (q (ReplayFast.packedGroup 6 0x275c440858915822b2c2ec8ad50bf61bcc32f815f1a0218640fe84869103281c80c820514491dc66bb8b3484233bfc3b8887f042212662c4849884230c140b782108ee321fc0b58eff0afa25cc1828eff0ee22b540af821199fa084243fceff1612173c579816b162221fc77f816b162205bc584830b06f6121c4eb82571a0207f458185250de635fa43fcae90ac20d8c56f48779b06138a429c62f0df11ede3418f930d6e39e435a4711853e3d7a375cf3b0a560c7a325c2f50a0e1aea24ccb671686276424c8ac28c8714fc49d455b86fe26ba1b1c6e51aee36342ad837f06c51266239849886b71bb41ad45fb8b220dd41bd837f02be1c3c360855e8bb3164478585910e222b54322837f0c8514a62c88593127114962e7864489f7133c2d544eb89d613ea277c06d1c290d861b08cca862f3a8421741938afa064a188c0db0a1508461ac8ce2832705ac18886f5062e064c2c3888504210dae1ac83268623064c1b5831109de28b4458821089df0c4477f858720d22c22188c36b09de149450f83111685149627781930a4a0c5c45582108a4b161c1b58311140214ec50844ef8b1213bc0c98525062e22d410845258b0e064c1b583111406145442944ef8b12064c2c384ef0a4a231c4628b110c962bfa292c36b0b0e14941888a0e8a4b0dac28a831113fa287465944ef8326161c27783170a4a225c108452589de0c5c2c881930a2a0844659888089df0dac2c3831110fe22242924311860a14a2108c305156208442ec83110bee13bc2fc4547899e1212294c3611dc913be0b68d9687a7131424242219a561eda0c9c58714da16240c9836b0b0e08844fc8aaf158a2afc18285150bf62aec0af85990abd08862c38193209e14a453341938b0e064c495822107a62a1a110c51504420f4e29e893a84432a345498a7b0b3232ca0c9c48b0b0e0dac27783050bf605b4558822107a6064c294c541124d064e2458a7314f221dc2398add14e21bac0c943d38b0e122c1b584ef060a17ec0af822115ee265a110c5871252151c4884211827a0884195419383260f4c19586d90bae0842277c4ef146628b450f84731bfe14a2277c9a3133a28242398dff09dd26762a3899d13dd268e500854713d5267623985610a8e27d24cbcad50a8e2aa21b5c31506d523567c185f686d73bfc1b5488b9d42187243ec2d10d61149618586ed090e00cc29242cf859e0b2c0624631899e120a1b5c57d062f0c5c1b58a250b0e280429f8a1086d7161c18b836b141a16244fd8a310a2a290450d8cb286d7162418b888b10fa161c46a836b13ee11cc31849778b1a2c1a46ac58706d62822445c589062e161c43e88d50a9221fa444c15f148521fe4fb8a07141d21f62c38a131405214e429885514de192e0af831192ee271c18883131f050c5e2c38589062e192c5748b430ee314ec58b464b8c961454523877110fa26740af8a2a90fb1dc42c389a313c11dc63258a470a2a1dc429d8abd08e6422c59e477195862db43638cb28c97161c5798b09156e11cc3b84317862e192a383c1ed0e4e1e446c4464b8c9615242c389288c97161c571853f16250c5e2c48ae5062e1524325436b933a057c79e858d142a0daa325c30b163e145457e853f15750c5e18b87070c96161c4ce899702be095c6c689b115b51c1e18b864b0b0e21f423985610e0d21f61858b0b0dba1644387837f06ee057c6c68ada862f192c2c383171572161c4ce815f1b1a2ab218bc87f10fa2ad42c8831715663e2420383fb15463f62325c587155e192c57a899d132e057c12b8ae68c97161c57784731116222456e8aed1f123f6420383fb03fe28fc67f815f0c961412521cad51da227f42398a4293c32b0c4f08b430a0a2d9a2fdcac719fa121c0108033081e17ea57fcad51da22b442398b8c95fb14140af897695ef14542824aeb804200cc2074ae7955e2b8c57789b188e626c2572c58714d92b5628a8f66959b08742ff45d98bb2175c51f4ac78daa176424349e1968614545794525805e14944f04a9194760dd2536ca6d20a2295449a4a6d94da2d1c5484a6d95aa2bcc2a28a6c9563022c01584869547083c51f4a91952214f45914a9b82ba0d2a4bbc48712ee0dea513c5d10cc2191250dc58f1435287654d8a270b1e287254dc5930b222842478ca9511e10f061df824307812a562a188ee94df287c4fc8505145929ae1bb8379011a28ea530c08b011a0de252ac5430a9a243a51fca3b006a05b4243416b933a05b40b545699226151449d416b933a15a40b5815c94770c44189803494732504239891e945714146c68abc94530acc1394a23843a17ea2b4c30b07421bc42b4835486d70c2c1b583a10de20dd468286d8944304cc69681ce942b0e845b24a0b87a2120a503c4730ac1278618885d90db1275e2e8866d1e1e346a321c2570c85273637982330ba618624e3c5f7169217fa289c5130631270e2cc8fd6936b187430c871f89aa109a2b0c5910ac23e1c0af86c50d82192438782570e3d268e0af899d86160e841bb499786160e841ba498f8ba617ea4bfc5431281224e02980a28dfb0b8c12546e9847e186a365c6f30bbe1b62363c5990b222c8a2b4cd0106e91256600811706f5121e1bd8377057a09ca096c4950ad204b42c3848509a2131484484868ad316140964487890e00cc24280dd04e6) (ReplayFast.packedGroup 6 0xfb42c489209b6b06cc3dc4d9f9f760d52292c2c90a4936661d2815c9b2f08cc6c2c68d0bb636126c6c34d06a207044eb815c9b0b1bbc30c4d7f872e3b5a6bbc20516a50cae181832a9ac71a3430b4d4780a602aa09cc053006a04e4055439b89ae0e6a633c2ab054e0a7c6334d1b8b760742510c10f0342288261dc5770b0605da52fc04b14bd286e2ed8a1a97a3346c61d8bd09a830d6474c4d398cf63af269bc08d057e2a3268dc18717a12f360c381811799344683889729a0b0ab411549318d9e24c267fc60716b533f630382ad1b7d33c6260903c99af14d45574ca981c601ca64ec1a301e61d4262ec2bf04f13166263842c98ab0d74119824c97af0fa42f64bd197ae06045e84c3b830a30ea629c2c50d3d314601c80949867044c0b34c319ec209c2617c4cf0ae23ea2616c4cf1f51309e13f829f05a530367b08d029817116c7284c09879a12e420d4c07807201ca601c0cb01b61432600c535121d282e2628a0a97f3024c4734be18f3e369a5d0c76b0eed1e3e0f6827d0f1d2e565dc8bb31c122eda1a9cbbd175e2ed41a98bb696f306846c2815096ef0a7c16c4b758f661d125b3c0ff036a07925b2c0f31c912d8626683d7085d2d7e3028fb70f161fbc31b4b5b9d9e106c5acc0130032348a5aac43b1ce50fc61f886728cf3130c33c4b538df21afc2f74b4f80ba37c41114b4b896213925a4c4cf09011f8e2ce81670ed61f8a5a3c5db0c312d1633f865693270e541e1498b9326262a5a1c3571a1d173e1ab8e988a4b173c29285ee93fb01744fe4b3b8ab230fa59ac2a1204d2cce07a8de096630f2c024801a965f06dc69b4b2b80be3702594c0f505aa13943ea87a0964b00ec088818101d6059c516807287eb12341fa4b23835e14cc4fc4b1f897e3ee258dc4b30a6a3ee209ac75f1a5604d258bc10300ce07146f34b11811a0aec06f4b0f89720f3420c4b0b88b63962583c111033e059a0fec27504e207f432a4b058b7206948234aff823a41123aac03b0ea92bf60d3815295ef0f2421a8af58a560fca579c0fd098a127c052802309012bbe2ea865695db19f435b4ae98cfa195a571c0ed00e5204e29f8812903b3bfc40e882a956313040f58ab0903b2b8c40e4ae78ca2120a571c543102d2b7e07581cd1a9201ca3fec5370ff9149629281ff15bb095c1494ad585da1ada569c0a505352b2e2018f88958f0a947884ac5835236d2561c1c519ad2afe0738fec957b03947604abb822a410a55ccea119e12ad60308d469567068c75d425f84be3502558c60b1ac63ed2557c1a113f12ab6225803f00e51ff67df843f19ca1ff400b800518a113f627e867b09052aa60278d0c9547085c7ec4a95809a01fa549c5f703c63e0a546c1071ae91a263448ee887370ae47a5439987360e6406f4a878ba63dd2511c30f061a1bcc7e185d306c63e0c511899c94f70334067869e94e7036406d869e94e308ec1a84a6f85c61a1c35d4a6b8ba6299e37982331369297e07b80a694ab039c7954a478bfe17e42eb840e9487038c7b64a4188162b3251fc81f0a9a203a519c34b046e17e4518c6d50d9a0d3a516c76b0e611b8e36e86e29457161c2c18a6c943f00d40b68a6a867b0cf436c4a1d84ba0a1250dc67b0cad2856045808d06f5284e63c8be118b927f604789fc94230acc13a4a0f85660ae432b4a09856609c2188c0cb0621281e0228e4e940707cc13b4a01860a0c9a4fec3d1006927e6087815293ef0af413c49f58c82098a1eec3dd09011b9e1a88df906991b1e3638b170b262d0a276c0cb09d91b8e37386e293df0b1435149eb89a610a24d9c9b313c92786379899d0db1277e01d807293b309dc4d88ef48ad329542b449d786a2271e09086d893672e3412e8a5e9363196c3408270826f04dc01a4309860e0c2401a499d861a26724d7c0571c15268e06680cf0d4526761878034932f1324285494f80c63f8a44bc897121124c636b834c8a5314a44a485991275240e4a7858f128d1d2e032874a91c7070c1a548c78232046c36c48c5861e0d3245ac1ef1a7122c61c19070915735bc3ba43918afa162413685d50cb6195c26889b309010e3e1c78390912f240c29f8904911324a429f8938910b134c2344881926214fc4a0453d8a7a24d22a5c54b124d21fe470853f11c514f648c853d12891b8e3718b308ee3189c5c146eb86be3bba321c423064908461f6821089ff160c0b544ed819e16ca108c3eb14d1064e27f84ed01bd05ae0b582110326254231fc543127908462c382108bf7057c282416b861605aa2b0c5dd201505ae2c3816a82df0814375416b82de05ac24cc643125505ae0b78561093205ac2c885fb0c3b150c47145fb8dba0814387837f06ee0c640af86c90abd05ae2c3816a8ac305bc2b08a948bb30d745ae44998bb215e424c816e8bb305bc2be85430a922b4a0b7c58702dd15862b0821182de15241084561827e0daa24cc5431271108e106821900690d8e37982330bba108c30e4211a09a05ba0b5c16f02d6152449b416f8616084477f819302d62dfc5af8afb16ee05bc5a585610bb218fc1b18b2882df05bc1bb837f1aee2ca2108ceff042221fc2be849884233bfc0b5857d042227944ef89d30b9e15841b189ce84230c2c77f816b10fe15f41088b8d16a62b540af837706fe1dc2108ceff02d621fc108857d12e6)))) (q (q (ReplayFast.packedGroup 6 0x16f421d84e69047169474d482180ba104240fc0e31b21206e029814a9033123440a86410f9a1f0c23b4815891a2d2a408c2af00e9202e07784551c4e139a404cd8309c9201e1558f268c9319ec5a34617802e10622b3c1bf0ace05e22d7c8db11f112a607e84a9132d1456091817489f3283c250c6810d6d0de6457840c865712842b28c2c8647174c34186ef1eda185a10fc23304a500ae7888089011600ac1bc83230a2a3bdc27c85af043e214442e885b1eea18a40cd88591066174c5ea905d04ba20f210fc4f90a2a0c8c788821f1eea204445486291fb2229210fc515043e16bc1b28ef7064600ac1958f108b5f201c1bc880a89f300ac014801d0aae16bc27c8c39028516be2d7851506463c44460886d0c522a1c43445af8aae192440484f980560224045819b0a2a3bdc19183790b5e13e2404c02b0c920d9428a8ef706463c4410f832b865618a454380890116066c41b88b917e6210a324c32306f23c44324880910ba20e409f8583112a152445948098c9214541bc8f110052007431a8629101205140a4858310223f646f7888e9023086c28a480990122164565884a901304fc41a88370436100c4c7464982521454014801d02fe05840a18145043e16140c588110126202228ac323103d0cae044808b033620e44238bd486470c8c1958ef710490c8e191832b865600ac40c8f110112022c0cd8f75027e160c32480890b06022c0cd813f102a04a428a852d104215246df4323903223044068819043e2024195802b011220642c485830116066c09f8f751e22192419188108c93221c2a488a286470974015808f011a11cc044832b1032022c0cd86490b9617e41918c7a903300ac61c832b86f2202c1958f75101f0d64687480791822032195c02b0656201c40788191182208c40488111042206c4128dcb10191b2612e86c8904702240468f6890332304788808f011a3a2450d86591032197c36e86eb0e1a3c44411862510ce0e0c438482390d20e0c439480f900e0cac1bc802b1e2200a400e808d0286215c27c862514362162403c32b06f200ac014801d1dee201c0a184f8900f3bdc195821f1036201c40488c1101e203412e8824901f230440886c9811e0224046808b01262f8c5e7847302c221aa27cc8511066213442d8473101d0cae195858106f2215478885850a92213a195c581011e0224014801d09f212b42c283e3028a1b2420088211e22023431288231436209479d81ff06551b2651f8f1089f33c442c084f9147d0de641883790d920074014831502fe050c015880f0af21614788808d1036204423988251dee209a407c08f0112022c5ff880f187a061c5e94831862a00ac61c88068d930c5400e802902921b2401580890116066c7b78f1110420c6c17e8b2d1cf62182413c8211436189441148199e2222fc31288b68d9300ac18a801d0052052477b80890116066c7b78825100e203c5ea8ef701aa034c044808b0c82297418d86c905fa0c7c0ff8fd90bfe1a8c1f1852d1e1e2182407c08f0112022c5ff8bf686f33c4437a88191e22209c31788210afe28fc20180d5018e00b42c2850f1f1210bc231402b8056209c1bc8f110c5e18d4410880f01a2031c7b984f71f8916be788885d0c5e18d43148857109626dc42c43798b5e03440638e290b5e076441883791c4615fc7b74379803a00a471185af03b2050c7c78ef7011e0234045835d17ea304460c883f07720de460a836710c6217c239886a907f02245dd808f183202346088ef718263d9c13f8845107e11cc46f48318056207e4138f110c5e20822d7cf8f0056034406381e5038e207c413881b102213742df8ccf0b1a3e34418402b9c460344063802b03ca077c42085af101521065fd8a1502d61b5478545af8b5e0b2406880c7005607945fd8f8f1e220224046835d077a0dfc1cb89ad10ca21046b881ff04fa284a4d6c81b135a20c22d7c0d1018e00ac0f28bfb1f1e03540478089011a022c179835d16ba0e5c2d78c79190631046428be50ab220fc43182811ae100ae06880c71c520bcc00e8e231f3a00ac5fd8223018e386403f835d04a93e767ce8fbf05e63bdc06a80d3005a386435b8a6b0d453efe2e18f8c9f3b03440638e289c4703440638f9d1c453ede28a899e9f3b2d0c06880c7005200740ca8fe503bd3e3e06880c70afa3e1e2bb81de9eeb15e4014801d0afa05127b9c08f011210042564f6d81aa00b434186b50a06109a772c35906063b927b3c089011a3dca7afc6d120513cf613e8bb89e572ecc2f58bbe9e233bfc4174f0f811a022c1d0837c9cf702340458e7a9e17023c046865a9dfb060c0e748c1811a022c77e4847908e230412e886c9ac71bbc2ed8d6286f71754018826d06263b8c72f837b09a205cc2404ef7811a023c72f4ee984da401c773c29901f60292768c6290d613b1e146872c9d8b256426e89249d8303fc7a04ebb8ae233420aac10f02a908a60f582289d331ed43eb4e7387e2107a727c0771bb7376c5874e499bb601da70ac7b50f552bde233846915ee382e2538ec89c1303a4587848f1d8937fe0d689f8955b03bc5564df9891e3eca4b0c62912c137c647b820512c537be2a489528d171a2c35b4de783fe35c26f1c39b0d69378628386bc95ef03f407b84689207011c57b45298a52240c4ad4dc18de60d526dfc13f1256) (q (ReplayFast.packedGroup 6 0x7bc5f9822701da3ef43c586390f52115c7318bc50c82217c5e14597855e12bc26984c7099a19dc5e38bc51786115c07787e70b2e139a61ec603088a392420f4c3981de2caa615c61317ff13542174bfd85460ac45dc8bcb0212132c6e84bf7888a181c75b4bd3820a37ca31bcbbf079218da5afc23f112a2ee2451c353071709045dd435396be2ed45e4802b01fe019c5fe8bbf089a0e2c5e284cb11462f041e48353176e3e2c15f8bbd1d862f1c25f8cfc86a72ed45e488a31782181c5af838b178a2ff45df844d005603fc033835301b20b145de8bd3174e2eb43c587bf204614c47dd8bc7175e3a4c1d4878497a7375c3c587bf0a6a408a451c38b178a117c5ff4353976a07bc153825709962a347618df306a50e2e5fe8b5f176a2f2401580ff00ce228c5e084d517ee2edc15381ef1856037c6f981b906a706dc0d98bad178e2ef45d783530a662f4c1c5863d0c021c143514c2b96be2ed45e482b9177203d435688570f3307bc1538bbf17663cac024827d111e1e641044bff976a2d7c5fb8bb703de2f245fe80ff1e8201fc5d98f2b004600dc7d68601174e1e0c3958bbb0412092479e4b5f96be2ff60288bc901fe01fc65c845d178a228c5e04b5f97922ed45e58bbf17fa113442b8b5e97fb2f2435488ae96bf2ecc7958b5e97f710c42288429079e2efa5fbc4d501fe019c0468f8b057e2ef406f8df3055a06e40d98bad178e3c8475187651a4e3fa452e4bf38056181c3028bc11c2e2f2a5f2c36702d12f8e0d6806117c635840ac8d6d002a089a5f1c00f00223f2a42ec6ab01ea0a7416082bd176a2edc42e8bb3174e33dc4474bd5853a0ad45da81ef17a7089c3b18fa097a31aac6e14bcf83422f3a5c5cb8b1759271e08f89c6979f2eb40d18b8b86862ef25a5cd2f00e52d1e5e18b6117812cb62228bc8958f12d46dd4ab9886203845e28103150f01e45c8456f838a38da19fc3710ade134c19f83451571297642b8bb2947f019c08080de94370d9450ac17f02e9284e04282a91ac1282e697822a935b0a841538bb91baa2eda4c7c3d7196923e67018f1a91c301ac6d68071176600dc0f8803f006a380c5df48dd97760ce45d648db823a0572464c43d179122fe20d88b98c0e2f2245bc4b717950eee1dd8bba916703bc03948a3805603fc21d806709660194459801300320f345e188b71146134445c8607176a0b0c06f819d037206dc5e38bbd0b6e401445748b981fe10ec03384b3083e14d42988bad178e06d47dd8d53073639dc5d782c317722ef40d48bb501ea3ef2459c8b3116f2f2c2c988ae916703fc21d84b31146106c20c86070a6a14c45da8bad178e0b0c0da84d71aa5228e01580ff0876019c25987bd1ab6349c3e788b311522ee445188a49167356c3e7843b0966135c5e385b7114a22be5dc88a984922eea452c0f50d5a139a451c5b7178e06e406f829d057e0b0c5db8bb503de181c11348958b262f22447c27d05a9221e19c8bba8c6f180c5df8f2b086e3c4c5c5863690e70c5c5e0487183662ec2436c333177521ae6708bc090d3018c3a88d230f92006423d4867810a355a42ec85d10cb03d4157843f19e1218e24d8a0a90c3019c08188559cee1fbe0158bc88ce315c45d44639816218145d3878b0f5218e431e8641178621545d4463986fe1aa4302802b0542398c33884b709862f145e3863903de2edc15e8b171722216411546398d52181415082270f161fbc689863890b334f437fc72f00f109d6354860505421bfc042808300222edc5d78cf9044e0dc415e827b0f1609d43d4863d0ce51bfe15080631a461d3c68f81e903de1fa413d8bb70ce61bfc681863d06da121a408c6051096204242ac19d0182215426c885f1e6a2ec40cf81a510b1217e266806d0d5218141508f25176e07bc5d38cf90f1634f413e87a90e5e2ecc339863d14a2126c5df8ebf10bb2e4442bc247177521560608bc50b262f0442b885b10aa2ef242dc1b1035221665e38571175d215e1eb84cd0d523304244848b0c7a139473187e90fa5215642a8baf035615945e348558ae22f1c0d78bad10a30cd45dd484b8006004474f47e7810e12c403a4797835a3eec5d646e59a662eb22cac7050b61164e2c98ac70c0610f415286ab01ea12cc032859508361ef46ad87e70fd21f3c31b86391d5a19dc2738ed90dca35822cac6ab054a03d4301843d096601940098595083e1ef46ad87e70fd21f3c6b086390cee139c372c3850b2e344a2cac0130d560a9407a8603087a12cc03287970f9e1fd46b084e70cee165437283850e1d1e5e00c80090d560a9407a859305aa09ec301843d09661ccc6b687ed00e6089c31c8b91176a08ec5d9827d176e340431e8ead0fe21f2c42545938c0610f415286ab01ea12cc3cd87970f42356c3f887d51e26107c75686771666139c1e383cd0b2618f42458bc30c622f1a426cbb9054a03d421f8cf1176a2134427c239177521365dc8bc90c0610fc35584b301ea2ecc01e80731e661cdc39c87e70faa18e4425c54309cd211e7da8bc0908b182c1e484c10841210e17a86bd02060952420c3251a1e01640a2483f97a22ff241ec0eb039916be2d7893690732384464812f11b920de79c8c24906b20d46158491178920d6249848d178520ce0778e27102920c61e48f12904f40445b84157834214d40ab48258966) (ReplayFast.packedGroup 6 0x2ee4024806f02162eec1998bbd17fa0eac1c487a30e6608e463d4915834204340028f21142a365219ec7bf177e1074024890b178212cc4128b1b16aa1aac5d6848b17963e640ae8bbb061e048419e490b87ae133403684310b7a107426c8049179211ac35688a509d212dc2458bcb14a22ffc348807d01bd22a620e84d9178620d425884e290e3135402482b90fde28fa430c2b91ae91446075807288371e2c69e87bf0e5e106c004807686a70aac4fa4295820613241888bc111462ec40338049179200ac22080df11522ee4078829510c20b0c15f8bbd176a2edc0d183ab0c0e2e9c3c38d6d0ef61e6c0e98b770b6a1a94288429597922f045e586031772019c08180490056037c1a98b11047608c45db8295176609f44df435397922f045e586030c36245a188cbc91cae0f5c1e78bbf06222f1425688350892242a188ce570046040c03f41579a4e2e9a024c04917220c44218815717e62f02024c311009211545e2431180922f1420e8311096a2f1c1a98d9117210d4e0248bc5062212d45e381c5177a070c5d681b9176206fc790841d0b7a2d6c5bc431180922f1420e8871176a067418883531762245457e8bbd038206f40e28bad1e422f1c2dd853302b2054c15787670fbe1fac2a98f530dba1c325f9c0db01962fca57ec049178a10741888afc97e7109c011807e96b70eac4574afd90e22ed40248bc5083a24540ce82ad0e5124560248bc5083a21c45da808301722ebc0dd81bd037e2eb45de8bc70a662f8a1a9c049178a10741888871176a06741a981b3036e2e445d78bbd01060ab403a441d81de03cc68f43f591462ec2188c60102ae2f040248bc5083a2e444518bb1122a11745e48bbf0b7a0c440ab8bc116c201245e28871176a018c0ce80d9178620d41e584e30f9e1f343e587af0f861fcc1fa8477054e0a845d9863d176e2ee40f9828b04e524560ab8bc101b610b220ec41d10e22ed41568bbd1b76344a20ecbc915fa000c6ab4311810e348a0abc871176a055c5d681c1177a0ab40248bc5036a2ec40798311172210fc25987230c162f2c0248bc502ae2eb40da8bb101e612cc0dd8baf010606744388bb500c607045de82ad0fe61f2c0e18bc70b760c445c8843f09c6122c56386a5018a1f7406d80d90c021a84382859f0aae15645e18b2b1f5200fc5df431190e22ed40318049178a055c5d681b5176203cc25981bb175e020c0ce81c1177a0ab46b08d6d083a0c423ccc4331ce110760248bc50966055c5d681bb175e020c0ce8871176a018c0da8bb101e607045de82ad018a1f746b08d5b03862f1c06d80d908622b1c35285311ea6107c7ac87050c021a845e5431190e22ed40658f4117e5055e0248bc5096621c45da853502ae2ec41a981b3036e2e445d78bbd01de35520abc53500922f1421d84b310e22ed4031819d01e616f40ab87670ec21efc3ea87df0832107c7ac88250aa6004c6b082a11da101260248bb9062222a45c8404997920c445c888a3176221c45da819d054203c4024843108be11845e08bbf0c0e0f245ad8d53097e1e2c5e387bf03861074395c5351759012606d80cb009214442c08c0280930c445c88bc910ae012465c8f2b0bfe2452104c42d178101263528311172232e45e48f2b10e22ed45d981eb06222e444518bb101e20a845e480cb177e1e640248437176e2f0403f8021004632ec30082270f0635b4395879b0412369c13d8bbd073e340a5f9d00f17650c465e48871176a0c440758bb1036a06cc0db8bad175e2ef45f98d8f0eca33940038d270e6a31043008d0499071acc2884311862221c45da819d1a5e2f04303844516b60ab45de8c831b7734c403c4d2f9a5e2f0c043831115fb21c45da8d91178e116403c872f0e661d747aa8bbd038206f45d68baf0a663c8457e4d2f90e22ed4188819d19c210c422d8bbf007e20445e58d57054e2edc3288d2e9aaf21c45da8063033a350c0418baf03761b92408c2af102134be24e8a508dff3d8413c44fd8bb6194430c431181b6032c05a8d57179636445e384bf09762f045e183d70dfe10c42288413177e126c18884fd0a191bfe05a8d91178e12fc5e08d2f0dfd36464388bb5033a070c0e28bad1b662ef26abc0b5018621c45da819d09862f1c0e186e49aa7030c4388bb50c0e08aa697cd3d018621c45da8d2f0c0208aa697c0b510e22ed40ce8d53177a34bc5e381c31b662eb26a9c1c5178e34be25d8d2396c22f0a67bc45719ed348607880ed1a3f2ec44518b90990706740e081bd038a2eb47908e41178d217e152885e90e3213c4384c4180e201dc0778451088a2f145df85ad178121c65d9887119052fce0da81b3188121c61c58b91007a03b4038872f0eba344c5dd833917922eb46ec8bf310e22eba689c1c1037a31066208bac99fb21b45de4cf7896a2caa667c7670f7e107a642c38b1721320e63c8bb897e731e45f94c419a7e2eba5f9cc8317962e440758bbd033a036c06c8bb905460eac6208d510e0a1e9c3cf83871a9a0b641b2827b0d4a32bc350869f176e184c31e836717822e545d78bf3037e2f1a641cb9101d62ef463c8bb90d52369c3cd884f0e6631ee6d68bb298f308f45dd4c4181d60eac690838897e703ac0ce84450a6e12fc3a582a3046e2ee242fc6a905b118e6036802b01be3c9414e82c1056e2edc5da8bb9010a))) (q (q (ReplayFast.packedGroup 6 0x2f0403a8bb5039203740188231085d09d603a8bb504ea2e4402f811d175e07241608bbd05762edc6908793019a020c05c810d009213043a78d3b0f3e05fc3d283a9075607745d847a59a42217c5e44275823a2ebc0e48075176a0b045de82bb176e0d9c5de88a317620eac690878f04762eca03acd210f2604745d7808304ea2f1c261807517221a7c6908fd514b9183e4088bc884eb02e413a84b7098212f43078bc517822f0c3008b0b131e2efc5c88bc914163afa13ac0631a421e4c08e8baf010602e43a7879f04ea2ef403a8b9111462ec46d386a9179101d63c9811d175e020c05c81c901ba00c403a8bc10f3b182c3944075885e109c300843100e909d6690827517911e4e0e480dd019a04745d780b9004a00a405880c10356067c0d48bc717622ef473b88a305822f2c5c88bb50d3a2f045968cf08d3b012430ac639179115be5e1860116c1140621d8cf117210ed66eb8bb6839307244288bbc8393221c5da8063023a2ebc041811f01720434017837f035207241fa86150ede0ed425784d509ae13443a88bc1178e2f0c3e485591f460f341b3856f08f50ed630a876f03920fd408e8baf03520dfc4438bb50106048408f80b9005e012428086010c1a2f0438a8bb7076a1a7431e8651178e2f0c25f855910d11c560d480b9021a00c40f7836710ce2e9c0b484b90f06155c5e18d67091218f4132469d876a193c34686d91c6a1e72280c029004a012406f86150ede07241fa811d175e06a41bf8887176a048408f810d006200bc28087930d3a2f0c38a83b519be2edc2ab8be48d3b00c40e4879317fe2f041fa811d175e020c05c81a9110e2ed4031811f024200a4012804901be14043a887c90c2a1e941bf802f079a1a741da86a3176e1c14562469d80c6012431e847b0aae1e7436c864f0d391e7638985b28f2707241fa811d175e020c05c81a9110e2ed40318031023e048401480250092037c28087510f9218543b7837f021a00bc5e38793178615647d18367176e0ed431e847b079a19e23c9cbaf0e2a12242bd84828e2b018c31e86510d3b22d45db45018a022f1c25f867997fe2f02280c04917fe2f042598bc50a0212e45e145018d3a140428486310cfa16c230ac1c907ea04745d781a9110e2ed403180830242047c05c80c50c2a12cc2588bc1178618345b046158062047c09081c90e6a04745d781a9010602e44438bb500c60fd40628029004a012425780df0cf22f1c3ce878706fe00bc5e28f351bd22ec45dc83ab05b21a9430a8bc109722f0c34e8601174e2edc32883b48d3b1a74350864d0e261b6233cc4b5097e2f0430ac60d15723eb21fac02500520124070841d01be132c5e241c9823a2ebc0d4837f110e2ed408f80b9021a0094014802f00922f2c1fa80e1083a037c5e284c7099213145e08bc71786182c384855903921fdc3e386791b2615be31e83b5176d072620e8bc509922f1c2628bc30ab202d43b787dd02ce167c0bf85b5039233bc5d843f5979615bc08e8baf010602e40d48887176a018c307874f0fd218545e383f50d3f18145e443f58e1202e433c863d07e9185630780311cca2f044438bb50c1604745d78083017206a4394460f898212f45a3456f8de615ba1fac11d175e06a41bf8887176a018c08f80b9005e0fd22b7c601179604745d781a906fe221c5da80630242047c05c802f0db2176c1fac3b5176e07bc1b383f504ca19045e18867006200940148049095e12dc2608483178a2f042758e4c87eb020c05c810d0f26359c3b7874902d2130425e855717822ea45e143b586ee09e21a3c60317910bae30786150db102e605c8c7917720a8c67e42df806230aa145c15319ce2c3a05cc0b3053a0434018801f004a00a40178049176a0abc15682a1054e2f2c5de8bb9176e26b45e280b91e9e037c51f8bb117220a2c1b28a3b06e22ebc175827320260b7c5d98f170d3e1a7401e8bc70e2a16ec1a3852309122f0c6d68a2d1f450d1e30080c301661b643068bc1179210fc7578fb31786122c7cc42eb976a0ab45de80b9055e2f2c175856f178d0bae5da82a7176e0abc5e58651178618f41568bbd05160dc45d7836505422ee40248029053a02e451f8b91004a3d3c5d880c3021a00c42ac8fa30eda1dcc39987c908f600241e68bc10e3e10c4288428b976a0a845dc804900520a7405c8a3f17220ab45de80251e9e2ec406f89ad178a0a9c5db82af1796030c0598031005e09e468182eb1dda0c3c38b8afd0d1a2f1c0908bff175a1ff45e040b9804a2ed44d68bc5054e2edc1508bb9055a2ef41578bcb01660a74086802f0092135c5e380b905162cbc1d38279061e2ec41d483b50c9e16ec4eb834716f22eb2145c2af179613445e184d517820f3426b8bc7004a26b45e282a7176e0ab45de80c3021a0d941b88baf1f461db46ad88c9117d02e61578bcb09a22f0c26a8bc1079a135c5e38025135a2f141538bb705422ee41568bbd018602fc05e80b9053a043401787050d2609cc13c828b06ca0dc45d98baf03d615647d1876d0ee61c9c3f5803d0b3e2e442dd83f4935b0abc5e58049099626b257ec7150c9e1b6250ac7190d9a19524fac1af03562eb45d7811d137f01240ae4597834a2b1a1c4c605055e089c3c587d50f52165a199c4b7098212f45e28bc11786023c3ff42398e0a2ec40d080e1018e) (ReplayFast.packedGroup 6 0x5cc5da81d7178201d45d6810d016234845dc82b90566054c5e58bb70eca182c0ab43f5887201d45d680b9021a0b1415f8bbd176e06b46ee42418872004c5e38169175e01d45d680b9021a15c45e1808704820fd45e582c5177a06b40ac43f5848205a45d78013178e15c45e18557087205cc5da81d7178201d45d680b90c162f8c6e98bbd0c820af45db42418872004c5e38075175a04340588d2117720ae4159815317962edc3af87c304810ed615f83b4848305a45d781d71782155c2b88d93178505ce03a8bad03ae2f0429a8173056a2ee46908075175a0b045de81ad05762edc04280b9021a05620b9c013178e05a45d78075175a02e408680250052012411e843904822f2c1c584d701be05640d081ad17622ef438b84ed0b6205cc0ed83a6848309041fa8b9103ae2f0463c884c8873075c5e080750e550fd60eb8b5f17810d1e2678eba8483004c5e3823d03ae2f0403a8bad004a00a40248bc51d8613245d880df0342040c5c8853500262f1c0b48baf03ae2f0403a8bad017204340ac874b010e10e45e18bbf0ae232da11ec02500520124070841d01be13245e240138e2a2ed400982c100ea2eb40d781d7178214dc0b48baf024a048c05c810d047a05640428087176e2f0c1b890570ca60d1436c423d83ae2f041fa823c80271c545da81d71782009401480490026038420e8d21178a2ee443082b5047b2f2c1a3876280272ef400981d71782043403a8bad1ffa1d8438a8bb5035e14dc0b48baf0246018405c815914262edc15d838b17960d3c37887091141004e0eb8bc1021a01d45d68ffd0ece1efc38a8bb5035e14dc05c823d04822ee420c8d2100260562120c241179211145c847158f262ee40eb8bc10f4a2f2c305878903ae2f0403a8bad021a0acc5db87151ff91e263b187888f4b1e4c5dc8075175a06bc0eb8bc10a6e02e408682b907ea05641c5c169175e00c40178085010e2edc1c58bc28f3b194462e47939a421e2603a8bad035e075c5e085370172185645c81c887171344328827902e612220e4cecf16b210820b4c1690f122f2c03a8bad034e020c0eb8bc101720434012802900920ae41fa81c901be04245e284b3156907263c48bcb00ea2eb40d3808303ae2f0403080b9095e134426b84cb0ea22f0c5e38bc50f7e0f3429b88c9083105a65dc81691a420e2c5da861503ae2f0403a8bad004a00a402484af0966037c5e281031e6a2e443fd8bb082d334843c48bcb07162ed403a8bad034e075c5e080b9021a00c402480dd058a0afc5de8bb706ce072430a8169097e12e42ab8bc71786122434a85b28f131e245dc8d210f251e263c481d717820e2c5da860b00ea2eb41598bb70a6a2f523c9c1d71782130403a8bad034e02e4041838b0f3a2ed23c4c1d7178213041c58bb50c1601d45d681a7010602e4394876383ae2f0403a8bad021a0094014804901c2107406f8bc5099213145e38ced17850e2e0eb8bc100ea2eb40868025005201241c580e1083a34845e28bb9056a37444308de9098a2f2c5e38bc31792180c676438b810601d45d681a70172057c3b181d7178204341c5476383ae2f0403a8bad004a00a402484af098212fc2598bcb178e2f141618a8d1bd2037c1878103024e2e44291823909d919e638b84ec8c2b075c5e08075175a020c0d3810d01720e2e29a8158867b0e2c5da42df807e107441984e51786122c7cd422586e22eda0ebc075175a02e408681d7095e134c26684c7178e2f0c5e281af010e1074299815883af00c4213843103ae339439a833d172208945da82df1772348403c433388b62f246d48bbe85bf012433c82b506660b7a112c33d1722075c67287350eca349c21880b9045608945dc80b50cf10cf60eb87670faa10c401488a308be11745d88bc5177e16f4454833d177219e443888b6844b10c405c822500e508ae5718225800e08920ebc43100ea2eb401880490ec62ef43c480b1018206bc0d081a7178e2ec45d788a3024604945c881d7176a10bc115860d1e6a165630a8bca845719e45dc80b90062012421786010c1a08ac5e5878b0d561f543d484e70cee16d42ca41d78582075a3c4c075175a04340a8476380ea2eb40868eaa8cf301d45d6810d0cf20ae415a82b705662f2c5da8bbd176e2f243028ba71a4e1d9475547158ec62e9a33cc075175a02e408680250052012406f87ff147e03840828bc517222ec40d08151156a3394001873500e609d622b8bc883af00a4012804901be01d45d68031035e06840d38bc717622ebc0eb812304e90bae63c8bb485bf0b7c5e5427585d610ba0e4c76d1ada07bc1124075806201d45e587150cf2072403a8bcb05862ed415f8bb703de02e413a88b9044d09d60e4807517960b0c5da8063023a2ebc1628bbd057e2edc1b381ef05722ee4690879301ba020c05c810d00621e0c6b68d670ed635841328169097218f413a4715839201d45e582c3176a0afc5db81ef05722ee469082c5177a037408e8baf0242047c05c86010c1a2f0438a8789044d01d60e4807517720acc15a8bb7176a1e943c187c70c022e9a3e3c7a50f06072403a8bb9056a2ed41598bb703de211c0e480dd006210ba3d2c11d175e072403a8bb9056e2ef41598bb706ce0ad45da81ef0f26037405c810d0062359c3b5826502d218f432082758aae12245e1407584ea)) (q (ReplayFast.packedGroup 6 0x1cc39787371ade1e7c78a8d89052a0b4c1c086650fe5075e00282bb176e0b0c5e580691a4200445c88bc90d52213c5d98d6b052a18f4320879b17861ccc4318ebf177d05a60f8806900222e4400282bb176e0b0c5e5829d01ba034c0358013178619040b48ebf177e017401a83cf07aa2f0432e84450c0608c454e400580d601240028bc51a962f0c14581d717810a2e0028bc500d60124263828a83af00145e2806b0092075c5e384c905171fbc06f41d7800a2f140358bc900d200445c880490056037c2658bcb0c060a944fa8d5e800b01ac03482c900222e440248bc90056115c06f83391782164c5e584d709a22f1c5e1834911ba14dc1458b0f000a1efc39c81d6852b0a7c447406980d22ee211cc49b0a19075e21f88b280d32f24175806900560124302860717962f040e4c2b909dd01a60e48011172201b45e0844500d62ed403481d704722ecc1218bba847308a401e8b4a839308e45e5802b00222e4402482af176a0a543a380df176e07245d38d3d0e5e01e4008845917210abe11982eb04722f2c01580111722012415782950e8e037c5db81c9174e34f4397833d17821304188433d80222e445fd8011150d0a56157802b00222e4402480dd095e0a541888bc10ffe134c2668bc5178e2f0c35384570fce0e240d581b103de2ebc5de8bb706e23d140f58bb286231114391429580222e440e981d6847300ac0088b91009202e415c8bc501be107425784d509a22f045e18dc70f7a349c757803d176608dc5da801117ee2e42031c035079e0f5c5df8bc308922052008c8af10ae2f2411c8bcb0056019c0088bc50206012403184c701be2ecc19e8bc90d520a7469088a3176218140f5822719f235b413e879b176e369c15e8bbc84732f24015806700222f14081804900c6131c06f8d210592228c5d882c3057e0b145da8bb7177a0eac42b8bb3172a097c3c740bb852a05d2031c011178a040c5e4802b11462ec403380491782018c05d8bcb0996037c16182bf058a2ed45db8bbd174e35b43cd901f14b902ee5e08011178a2f243548857197218da031c103179200ac03380490c0e180c5da8bcb058635d2008c33d0026012411c82a11a422f244518bb1034200445e084b3087a33fa008c3870022228c5d881a10542018c5e486ad1a4200ac0338453158e2f1c188807d08ba02ec25b84b117962f0c73b890b177a2f843e940bb8542018c662401185422f2404380bb00222f0c1eb84cd08a622943e78d6d1c5e089a1c3c8a30b7a2ec21bec4b30866387219ccbb90d5a348426a84cd17962f0c19c81f103f22ecc7988bb6867313345e184d3178e13545e58d2100260d24642845706710d260d781b117150ce602f8087054a12bc5e88b2b1e7200dc1e780d6856b31e42698bb9085e0f3c5df803f07ae2f0c22a883305671ab45e4429586ca0e1a127cbcf17723484009804910da2ef41d58295049e2eec19c833b06622eb447089151ec90a565de8bb701162ebc1be83671019093e5e78d2100260d9418583870f461e9c3998d5111c20d245d6422b85421ccc6b6822a84832eb40d686e4847b17542fe423982ba2eb20ebcbad005634845dc841d178a012403781c90ffe2f0422280eb176203840eb8e9303ca2f1c29b881709e2243a0ebcd21177203ac1dd8bb083932e446908bb9016a0ae415a82b317962ed45db8605174e07245e08445083507265c881c903a7004c4df41c9975a34845dc82b5176a0ae45e5860505662edc5d38d3d0e5e1e1c672841d178a02c40a8800500ee10c42288e51177d064e68c8bae82e711147894169809201ac5888bb70e6e1e7c39787f100be00ac06f8dd105860b045dc8bcb177a348435484bd1d9a217c1c2880682af06947ab4125972202d422d8bbf007e10c4039872f1a7a2f240158049098612ec5e58bc3024a213c5da83b500922f24015806d09862f2c25d8bc3016a116c5df803f086201cc39784eb14a219447258bb6824b0f5c03680b91856093a05cc10910c100965c880b50182030c012806b00eb34cc5da40258fde012401282b91bd100965d88b911772009405a80c1095e012406f87fb176a01d45de83ab047202e42da8ed516f2074c35080050ef2184c3998bc10886144205cc4af009216c203acbb117221fec5da84af0092009438b85b1172201242788ed51c7a184c5e084431801009616187fb1769004e0248029004a00c403a8bad03ae2f040b48baf0246049400984af098212fc25c84b317962f1c5e18bc50ae21224240864d0db21c4c65e869b1762064c27b82c305722ed45dc82950ff62e42009c169175e01d45d680b9021a0094014804900262f1c21c815703922f2c1c584d701be05cc5e28f351bea2ec47ff8bb882e7055c0098bc7047a10e40b98bb503ae2f0403a8bad017209045d881a10c2909060eb8bc102e62ed421d8029004a07245e58013178e0e6c5dc88a3172222e459a41c982ae004c5e3802502d22ebc1208bb91bea2f140eb8bc102e62ed4305823d087201d45d680b9039206845d888a30a0109060eb8bc102e62ed43058013178e055c11e843900ea2eb405c8025005207240d08bb111463b0c5c888651789055e21c8173176a075c5e08075175a02e4120815707ea2f2c3058be3177a0adc15e8bb9176e21745d38bc50f161efc7ad8845178632dc5df41578872) (ReplayFast.packedGroup 6 0x1e7c5e480491796184c0128f47024a2f1a024c005006e2f140848bb91e6a2ec40138bc10d52130c6d38bc7067e2ef201bc027178200445c884b5096e2f1c5e586130569009e0e98bad000a004425984c1097e2f1479a8bcb004a2f1a009c013176a21b4013401380262ecc0f58e210091004e01381d3175a001407080111722017c00983a900921cbc39a80370ef62ec40d0883d0fe6020c0c54049800a03840088b9100e201b4001806a806f0edc5dd4013806e2ee401381d3175a0014066801117220124031806b034e06bc0d08baf178e2ec479a806d0e5e1ce469e87d500262f044328bcb0e2e0e9c6eb8224802700140e98bad03422ec479a81af178e069c5d780cf0192031c0088b91002602dc05d8bbf05660b7a05dc05d079e00d40f482270c0238c205bc00503a62eb40d08bb11e6a004422a8b9080db00140e98bad03422ec479a80e100222e4422a807880d700dc5dc81d3175a001407080cf00222e4402f87f31ac2350c4a7872f1ada001c03c82270862105c300820880c7074c5d6800501c200445c880b71a6500de0e98bad000a03840088b91020a187c5d84027977a009c5da803700c62efc0098085176e07e40438bc3000a03244fe8bb3001e074c5d681ad01c200445c8806982a234c46d64063806e003c00181d3175a06b400280e100222e440318bb902122f142258f6500e5018e01b8083175e021c5e18085176e003c0e98bad035a00140088b91002601240318f3517620eac0a88d870eca05fc3d380ba80c70b2400280e1019e00445c884d90896042c5dd83310676018c39b87390f3e1f545e486ad114a0b6427282d50b6a0ea4245827b03c240dc2be865307ba1b62031c011155a2e4201bc1d3175a06b400280e100222e4402f87f31ac21cbc3ba876100c600dc5568bbe80c7074c5d681ad000a03840088b9100be004c0248bc51e6a04245d88bb91a7e0eac5598baf143620f201bc1d3175a06b40088b91000a038406480c700262eec198833b006e2ecc01e8275165500de0f888f8804f074c5d68bbd035a001407080111b662e42002c0271782001401b84d313ea2f1a01bc027178200445c8800503a62eb40d68bbd006e01240d38baf011601b40d78bc71cee1652002c063178a00dc0138bc100d200145da82a100222e44690806b177e00fc2258b2b1096021c2b7406b82c62edc0468037004e2f040368069000a2ed415080111722348402f8049079e01ac6b080871786133406f82bf179605a4300884b032710c46704169800a2ed434f82ee80d7009c5e0806b084e01ac0138bc1099a2f0c043842b0c02075a0b1c03700d200145da8d211a5101ae0088b9100d200145da84310455018e01b8027178201b40348005176a0a840088b911a42017c02484c700c62f2401580df057e2edc042806b1ac2219c39986011d7e16b45df406b80c6009c5e0806d098e01245e4802b01be0b145de81a90f2e2eba031c06b004e2f04118806317862f2c0138bc1098e0124036806b046a05a47928bb70c8200145da81ef006e01a41508013174e1e0c3c58d670f861ea4132867306ca1a94286848b08f2155c0b18192846b018c5e1808703ae009c5e0806b0463180462c41d7806e01a40028bb5054234843944169977a131c02481b103462f1c5d88e611992171468a85b080d72f2c0138bc1098e00dc0348005176a0a840088b911a420124218822b0c1e2f243cd87f50d52181431c885f0cee0e145de4063804e2f045b080050092009c5e0806d1a9601a41648bcb00c60b1c5de8037176a00445c88d2100d610c430786f310b613f45d4406b804e21aa031c0271782131c01b80110d3a2e4201bc027178201b40348005176a0a840088b911a42012425781d304822ef47928bb7006e2f14031806b179616b45df803f00e21cbc5e48d3d0c0a2e9a01bc037178e01a40028bb5054234840088b9103a609045de8027178201b425b84b117962f0c0478e7680d701240138bc100da018c5e584bd178612bc0348005176a0a8469080111722074c1208bbd1e4a2edc3008ba719c234f4397833280c700dc5e38069000a2ed41508d2100222e440e98241177a009c5e0806d10a900de0348005176a0a8469080111722074c1208bbd004e2f040368049096a130c25d8bc517962f0c1628d4a804f004c024803701820574013403780222e440348d21000a2ed415088b906222f22013c037178a01a40028bb5054200445c88d21175a009c300806317962f241888d5f097e2f0c5e38025006e2f142b28cd280c700445c88069000a2ed41508d21088633c2013c069000a2ed41508d21004e2f2c30584c105de1ca2013cbad006e2f140348005176a0a840088b911a420b240248bc90c0e11141778b351abe36f45e18bc7004a009c5db8859174d009e69b901d0ca2009c43c8e130c6100de0348005176a0a840088b911a4210fc25988b90e45001603482c900222e4400282c31796075c5e28037109a2f0201bc037000a0b0c5e5806903ae2f141608bbd05762edc14e8d2100222e445e4845704fa08c45d9841302d100de00282c3179601a40eb8bc50d5612dc15d8bb7010a0b045de829d01a601ac6908011172210c413e8bb303e222545e08bc9006e2f1c11a82b4806f00445c8805f002606c467b87f3006e1f2c031427d810a017c01e827d03da))))) (q (q (q (ReplayFast.packedGroup 6 0xcce3ee8332844b1f7411248598fba2c9a16fc7dd05bd04963ee81248ac31f742b042098fba082242bc7dd1a9521563ee88f890a31f744fe40b98fba02e2427c7dd13c121363ee8eea90971f746f241398fba04e2423c7dd15211a263ee868887371f741cd42278fba089a422c7dd143d0e3e3ee838e86131f74184483d8fba2672275c7dd09d5108e3ee842290671f7451d48318fba3e2a3a3c7dd0e8d20ae3ee8f4a904b1f74792481d8fba3d3a40bc7dd1d9520563ee8ec290271f7473b48118fba39e2172c7dd05c920363ee8cd881bf1f7406f44f18fba13c201ac7dd006914763ee851c8b47168c52d43398de20ce2358ceff09dd0ce63ee839706710be637882f88a4b149435843dd857a07f41ee8c0c8ff73a243fd8ae8900f1f7433e86b515da3dac50a86551cf21b3411547fd9ac615b6660834887bb1b3c1ee856d1d19084653b821115310c4e1898305028518463ee86108c871f7432147fb8bc22d223fcc68d1f2109861b88178812b010c14081ed012a360413047f78de610ba305cdc50c1504de3ee813d026d1fd64e3815c8fbb3bfc415881d0afe1f723f7c3c907e51f9e1ae82528fbb204c40b47c982261ef23e3c4b308311ef62ab81668f6f086c77047a9816201ca3d2c1a5039d18862ed868d0c411e8e37086f88f371b641b98c3087330e6416a4613857a184a3ccc3a104551e5e24787f88f27160475a478f811641ba2c9c1830b251e3604980048f170f3c22e80cf084d1e2636c856d8ada133c1ee4787999e054a3c0c0d111820e9a3b8c4c1083d1d8e258848f09c6360c04c475580ca13046ae472b8a560afa291c52b008e0fda290c6d90a46148401a4729896e1aac273472389563b2238ac06b09a23b8a385c5090d71178e5b58b390a762c32135c5e304d6195a37fc26d052d1b9629f89328dc7134457346cb811a40d2357c0831bd90dbe0de836f0a2916462c8858f15091a7e02884108d3b278c4f2907113b91a2e2be80ff036e3e1a33bc27f0f1919b646b812f11e9199e5c38b8f0c462dfa332c6071ab1197601d80eb00e1194e042829f1ac10e062b4891886f70e041bd464d8da21b5430c4639819e036c0ee463789a23ea20c4c189129918ce0df81788c5b2afc6a787808c4f085c17485ff0d7a143414d461f8062008c0a542158416085401a42ad855a23a230ac93511b204bc47b42ad919604bc47d42a9855a0aa463146138da21b5c37f460f8d8e2d5a21bc19f086d012608380488c170a8478e45fd833e2c922efc0f3104916c60738c2680f303b403c45ad83723a4a2cac4b7166513f627e8d148b2706a452a456f89723f421b3c10906cd15962598798895317042544037821200da2afc35d1afd152e01c8ca88a8b14c458f453d83022c1a13ec7050dc5063e0c7827c82fb06ec0be450d81fa382a033c067155114060878e06861f0c3c4eb44fd9f8e1eda27dc01f1c1d13be19b853c89ab0c3436544999fd627e223ec0f91d9111e622d8e4488b303e480140c38ae2030a21cc0591a1910de0728efc886709fc6284239898a08e2215c1bd1e4910762b88cde883710dc41844098d9e4092200c4f30d0a109457c43f58cbe27321eac40920c50ce61ae82d4844b2b5419c8224877711ac7188468876f06e46cd43b582c2157a1c5c2331355012626580488713189c2e68bd6870f0b9c5244385840a3c121c0c381170619b45c443818cc6199c5c0437b970e2e3c3308b8c86cf132c641435781260a221a4c68d1d790cfe378834d1b320d4219ec0231c990cee2ed85df04f10ce62658b5d1dde041c0244337866e15142a54337921a14fc48743339bc61af218ec2fd06390cc6631836718d10c462e68f7885f30e5c0e942d585aa1c72177c04507e62dd404b42ed85e20f12175c1a1039d0b8e38b81c50b0615f46b942df8daa0c3c18688d485b310042ff42d5877e0ef41cd871a858f008401781448587033474242c181f202a205ac54f0fae1f6c3da87790832030405a81ce857f12fc2dc853108323a642a742bb8bd601dc7e683f6856b131424042b396ca34b471c42af82221d52153c4bb1e590a56136837b07222812145c11702ed09f608b81b302ed09d602980a4849f196c14c84d11f5509063638b6c8027004c80a82410c6618b45b74241a02a2dec2f390150ee108d6136829884631374357422b8cfa1c6a114c2e30d15089e54981e31dd63e0c566422585da1af2104c6811cdd07e62e78059168507c607d825283df322463f8367188906b637081ad1625075e1098d4083a70c0c2e783571af60ef20d6c57f1111062e2d383a50e3905a636c8dc1024205720b1c0310046050a0a8c4c5093e1212092c08f099e3d22085c0b712b2032649a853b1289030e0df84fa81770c2c78f40b7893215248264075854e219a036c757026501ae136865a80d311f432d40638d8e1c2a024c2c51e9900de15c86b305f1009e0798e96804b15ec5d440139e7e2a7c5508aaa80231a6435084d10cb5001601282eb1776004c5e48011172200140708027176636b43978d3d055a2ef406180cf066e0cbc1148bf70c0221ca013c0130542090c5dc40259772004c1518bbd054221b45da4013802603040e98bad000a03840088b9100ea009c5e080c103a62eb400280e100222e444278bb3006e2f1479a8109176201a46a8824f1e42) (q (ReplayFast.packedGroup 6 0x184a127c24f0cad0aee2588818807b00f415d484186062102426c4c118791f8e0d587e28a0300ec2804027834a009a341c68312d104e60448138908f12cc5aa4823834a346a2a4c08716610b7653088468537262c2a4898885330a6c14c82dd04f11e0602d84108d0f284412640d381a61e0219ec1150df10ce610b82e704a90cb65be862517090c3e1488f08841716346f540218042082c56942478c4a24f209ec36f037a05341934137827a08641068136827b0c94196813d061104de09b8309064d083e810868681fb03f453f415b80560c3a0a7c33d00fd04560a7833910d6100c0158823041e087428e852f029e208c10e802b111221342eb86d502b60ce4435820f10f2100c37881151c3608ec12383509113053c4358ef1067121e62e983630a2d208e0a7833910d6190e20185fe8673056c05b864306721a0c31486e58dca250a34bc6e10dbe285a321c18b0de200ac1148823061f0c3c06f46358572094a19cc15b029e273434b86f1046600ac2e986f5016e062c19c87f5066e288c2788dc106fe1c5c2e481c7075e225a290c693090113ae2e98fc1079e26d2204c2f51bc10c3e42c81698a121af20adc4090c520c3c0ad814f09d6100c7458169127e25ac31484031d16259433189c30af2252a275c4090c6a18a4187814f09d60ff4535891689d7102431a8629122e3e240a74409861e056c4a185430afe255a187c4eb0c521a0c0a784091dc208740ff81e30baa4174745830f09d5102627586290d06056c0a786f30ba608cc0b48fc114ce0f3c2fb430f80561bcc1198fc1079e102441e8a67061e14844db835d1982397c12b86f510fe32ac44b4169846600ac511816889d7056c499815b0a7e250a256c57d1d61102e1738d64881300ac7ec840183c6087401a41698ba61bcc7e08619084a05a217bc4eb095a119216fc0cd01ba143a0b4c6f314e6314c0b442279eba0bdc287415b829e3b940a7840b10d6386417a850315ae00ac11382df16a21004321857f10f23b841048243046e056c204834b037a213c0934879969a036c26b858303ba1722427c583028d100617a82270de63f6420082330486213c06f486b866e15fc205484f82b60d42321c02b06ba0bcc2eccefb0bb2190c35e440b816e161c05b8569029e00ac113801f03c61474201884f197e102c297484f816e15a40a7802b05be089c0188acb080617fc70d82470bee17fc70d86cd14e11c7e33f8fa88def2ffc35a46eb8dc22b82256cb610959102e08a814300b2102a31fc6310259102e01585ff0bf2102c426418b8de2062a0a7c63f0afe053c36ec87912791a1e7c08a5f08d51a0e341892e829f18940a7892f0c4a1a0e29f893e8c7f1a0c4a886830c7d1a1617490068d0718940a789530c4a053c325c543127d190e02483c48bbb2aec1a541fd83fa196219ac33506a1158633d86b48a73058428245178a3a213a19dc4f30a0e037a15ec2bd06750e761ce839f01bd10161a68351073a3a5219ac303066a057408a83268747170435a432f82822222112c3cf0e3d053e0a785170746089419786f5074f15fc277414f8a2e0e8c112832f074e053c2bf816f91da14fc477414f8a2e0e8c112832f0dea053c2bf8896829f145c1d18225065e13ec37982330afe21fc3248405029e249c4a0816f127913ee1748e18829f145c1d18225065e08cc2bf86dd0a7e13ec0a78577125113ee185864d11f6197c84044058a2e0e8c112832f0afe0e964a3853f126d089611986f300560d74179822518aa087c02783a50a723b043758222874b013c1ae82330de60d8c435853904450e8e11986f300561a0c7c98d15074a0e8c30c861b0bba134c213864b01bd0e9e11986f306060d642b08351074e0d32197c32f120a0cbc2a18906865f15a4119832f12761bd4085840506fe342c2c388ce880b137c37a810b0de6161c4678d0b070621b447e432f89be1bd408586f7080a150c321832f09be1bd40858543029e13ea321c6f30466190c43688fe8c87228c27dc5791291137e4a3854312b5101637a82330de6145c015810b080a0d341a881c102ba0454090852f09f601f422e846109be29bc3428e9489f708cc10f825105d213ea202c363046600ac326883d00f6101410f846b05d200da29cc02f061a0d343218350874f07046c583a7043e1a1c537845f09bd05ee08b817a8a2f21cc317894310e618bc447857f0dc9053e2cc85170466270c387865f06fe137c6e08415029e14e2451c5991fa522867c684d72059225626b82b901bd223e439862f12ae150c4a1488b9d42119a444c13b0069221e1c683be90f314fc49643b58a2e16641da4873927a14fc496857f084521c611986f306060d641a683510382057408a8d0e90db0c2c6cf83768c870e540ae4165871a0d740b2456199c608640eb830b00561bcc119835109f6190c2b0888a90d70c0c5a182ed022a0d42211c63f12a10bb621185ce83b7076c1764869822e0512348c38f108d1a3e347869101bd0d564d0835487bb072c7cb422b8cfa08ac1ee87fa90cf3e54432485f90be2aaa432c3810d6315fc35848618b1e16fa42fca8f0a862a0242ec5870d61216e09f880e90970bc442547dd81f602a2365c7dd0d951e3e3ee878e87331f741cc45218fba148221cc7dd087108563ee821480931f74024442b8fba10aa16ac7dd05a9) (ReplayFast.packedGroup 6 0x4208dc6ef0bb61fe43c4834880230d6c08d85ef0021046e2c2801081230b2404840dd8b06042a009c8850775004600980111dfe042a008c5830021004e42d80119dfe00442bb810b0af2004677f8337023604dc2c580dd00260c141ac8a01092a095c671820d1e06121c10c821b03fe0044434837706fe04ec1ed8e188277225c34e8cab12e1046e09b858b01ba004c1ac8ce3041a0c147818a01090e086419b8011092a21a40a2837702360dfc57e8ad7112e19244b84137866e0d6400983051e0600441978a0081bb13bc2bf832680273bfc00980d78aee15e408540139dfe0cdc00981d71a82086c17640d387ce0842009ceff0026004419b80d706b2075c3db80d3101e04a46a081ff01ba086410683eb060622240f381370476050206ec60f0456209c82082c680270d64780880f1a8207fc069835901ae075c3db8011066e004c06e833703ae083420683031112079c4b98141195e08ec09d854114622a0c2ad8a8a82830d441a586cd1a0604ee45482f88027004c2f988271e0a183a069c33706b2035c0eb8303101e050409d801101a6184419486ed065f04a42bf83dc8653363436c822d069d0b1e3638ace845717c436285cd0a5a2c0a06bc361101e035c0eb8129002215dc19b83dc81af0d6466583290de208ac18180d7058e222466a86d91dca179206bc3370456075c19a83290de20d64181813b02820cfc11680d7065e14744e28e0307c2175c1764335918620ec437884911061b24456432986b2075c11583370652086c66582ec864b105c19a422b86060d6466583250db608aa192c57904570d64781836b0c960b1c444822b0f6e332c1ac833712c625c4341904103fe0c92325c36b06b20cdc09d81410cce332c41742b5856a1ad21eec90911ce249446c83dd12b1192679b88e6866f075c19b45218526196c32b80230a410cde7728871066d104637982330c910cde2088115066e35040ff8881114e1b7219bc3370b0a0cdc37a85ef8b02042a2eec8b706ed0cde19b84119a8207fc2f74337866e0d646a084111402192c37a85dd07b7083412283db0f0237dc42885e10caa19fc35983ba87b70914008846708d6386c5b083db006e1952208c64b1a82083410c83eb0dea1ae4277824508ce104470d46b989de177670c810a826f386c23385dd026e222233ec2090cad10465b085dc87d737dc20888510bb908ae33e83eb04561ae43668a0915d10fae11582b507d5192e4388d4103fe1b942f7c1150bdd034e06880d31e16057451845ef8afe108c2f785cd0c96254a372c8710dc91c2e52289a48dcb1bd436e86e50d061b7c42946db8aee042a333c6f10c221b646c6822d0a3908ae33e822b0e31198e4d1870a890f121c14580d904e62862314c96f12e2198c4b9432d92e23cdc4844317865a236206ec41301ba00cc2ee40d79d42035c18b46238e06042a292c6230a4904de04783d7026d17ce2f9860e8bbb178417c42778ca209da2aec55d0bba328421d8c9e8bbb111c21a8ca485273b9c14943e78bba0f9c57d460f94ae2dec5318b7f11622dc21f5c6cd05f10f9e1f383eb159117761f483eb156d10a6122846a878325c4688896883a7074c333435f8c4625c21a7c6d31e161472196c9590396242206ec4291f5a104c06e81fc85f326c432a401185f20042176c96f129a24044b189251b96239a109ca291a02094a031c27d00c507e61bd8c9883a70cb4314862f16e504fe13888a280230e04008813f03130bcc70c413f968600442c180110b020d7c0e9884100520e0400885cf0642079c09e8393072a13c40ed80df1a12086c0fc81ff025237dc2bb846309a610942e481c7027e06220fcc57f03f1074e2bf8010831323640c48900827f1a0c37290410db900465a1838106be00441798eef16ba0e546f08fe680230044684813f021500466848011021504f61a5823707790046008838d069d00462c28d0902760d7c0e985cf0432086c109820d01560bb436686db069e0dfc1c98d03027a15e445180110782045433382410e1d0f062bc85a90b9e086c0ff835f106e22cc307434f8b9e0d7c1de83c1046e1772176c35f03a6173c1908381069e0e540ae835104760bb406380d50a1e0eea176c20d07020bb442a888a906f0ea412283b90b5214a45f78bab18ae399c623434f906e2aec1a746c787da2c32307c529192221e2120c6c70482183c2c78b3c906f0d3411b83c2812b060c04a45419fc22e7c2a04135821e04d44fc4835906a20dc61148b9954a0e3445bcfbb069522a65a28480887f10fc5cb4381915215fc1c048b5928a25342cc897287033424193c327070122ce2bc8585090a33bc1e243278ad20c9a457cc391656038c5f34605915e18143038c8e915f31b43018c7691533424277428197d2317c1408c7c887f31b421f8c709147004432b488f8b8e381243cc96d10f225920fccb4303f221a455248898062008c0a245419fc22e8a19acca719461904640432792b215044a241d386061bcc0e9839504660cd20f3c325064e01640f34879a082257a435c1151a2d1c1e2398ed91a4a3b4c1558706867b1b8419e484791a2150c467412d99be04b2336c66d1265208e4338a7886770cec35e481981e62882394c0f50e5110ce071843289fb03cc423426181e6208a0dec1bd04c10c8e19184fc8b5b041c2d6461386da))) (q (q (ReplayFast.packedGroup 6 0x32246278b9b18fe31845f58c4501d60252120c2f105ce224c68482e106ba07be2bc813f04620ffc17b413f8b520904140813e82c7058c179835d0f723aa467783b7157615e4661842f146200cc32b8115091207ba10acd09042a042a10dcdf111cd0856083835d042a161c10ccaa51b6a221a10ac10706ba0ea410a83950772161c19242158b0e041c0f3c2f31a12079c2bc835d0b5200cc08a8529192d00ce1ae81f90b0a00ca0f3c35d0531041e1ae810704a50536367821a820f3424085858706ba041c1a88d7d07020bb41c68345045a0e541bf8d090752058c0a68255043208544638d0703ce0a3c1e08115189e2e6c6228e6717d5079e14b81e715ed0d466be8107071a0e542c3835d07520c962bc8179064907e634c85a9048207e2083cd7d072a0e042c38cef03be041c1dd41ef991a325c61b81ef192614dc5274349847e0ef219dcc6d097e31ca192c5a90a522e646268c431c1a307216ac0d5005a10bc015808f011a230c45e889d064a21ea0edcec512e100861738387146a3b5c0ed80211d923a2c16a432f9026238c40643298afe0a4c11a858301b3342430a81470b0203644f289b915a2024c002827d8e5a1f74580825481b3160468480d906f609f4386837f11e60c7618e88e681b334247458ee107c607fc06c813d954a0e347dd813c81b3185406c8a7511ed0c9e1f181ff04790c7649281470c2a02a43c688d8861b2d74176c2f307260e5419d427785fa09741b488910c8908d63798a230466174c6c640638216100c74582ed15960dec11a857900c508d65c689b3046a2e1a0fec6f303fa3e2211ac5d10c8907f611984ea82db32c4327827713b102864508f8d072e0c3466881c31466264a04fc30b05d21bfc76f8ef904da027c1cf867d0bc205b43088215014208d209fc9d312ea27944de83b5139d0366506831d149500ce1ca8ed701b6036435081fd090200cc2f0813e855b0ab4186824105320dfc4b9827d0e1d0c3645085ab1f190a6614c83bc855b0c9c103807d05e2087a14cc3bf19de212a133c2230499086e36986d71b19081e2ed82068433016411142078de608cc3478618840738543f741d583aa264a0d6c0d901b61a8a0c5c02f061a08b4373411b85f607fc08d41618f8238420a1c0591c76050a0a0c73100ed02de18780b710e504ee23682570cb504ae10d8298816f02dc08a86f90dc2247a094c6f10f31046e76f8b63200d02de00880b7023604a41d0830b0af215fc095813b06ee057c2a181150afe15e437c86c1065e141449c413b822a0e8418586f906ee1b040d685fb065d04ae05b8115025615fc6bb811b066a18743d189c8825702dc2bf88f0816f04ac08a8d77023604a4382834907c60ca409d80b706160e841ba826706ee3c3c378818b0b4613c40bb8fa5043200c46158462827704541d2412b822a0daa094c11b022a0e141ac81151a2e0d946bb8b5309c20d2410383e50af20e2c19a86f90dc2266c44f8b37163204ac383411b8252046c08a85790afe1be436086e1065e04ec4238539127104a608a8b53071e046c1a483ed0bd21be43708adb016e1b0437885b50aee06b423989771965046e1c7836106a204541a484e107c60fb41f483e5025205842bc857f0236226437c86e10a5e1b4c0a08521132a2c5412b8a2e82370454270812906920f8c37c88990dc214bc36b811b1499058608a84e116a6080c103827b0c7a0ab437c889920720f0c09580b70dc216d42bb854f035a1f640b08d670e4a3b7405e82628787365c4c642ad822a1384156897c871f045468b83850afe137a1c2c11506920fb468b86eb0df10d861b0811506d61be42bc87fd0d2d0d4608a8385071e0f0c2bc857f02820d421e1c1151aee0e9641c84e0871f04541c5cd771a2e1be437089d0870b0d8408a86f91b2e1a5a1b5c3490df20fb437089fe86c304541accd1720fa1be21a4c6f90d7e17b2118c349061e08c4211434f812611cc5f6423186c208c41cb8f8d0dde0d3a118c3610abe04541b58361002240b432f838b071e08c4491838511bd08c61188358871f23d411888ea87170d241c58d77113227521b5c2f306c20d241b5438b86920044478436b86ba0e5c7c683c30372210c0ef4361822a345c1a484de86b708140498bdc86b3259c1c288e486ab1aac59443498afe0d221a8cd7711321be437089ca869f0d74119838b118a36721a4c1150b9e0c3c1a4855f067d0d2608a8d1707490cfe43f86dd1aee05ba0fbc01103ed0cde079859685770f2c15d42ad82fe0ab201ec45100790cd61368ee9003e008c2bc83350daa27a477c433580d61c54240432f92fe2552194c3ed07d2208a172c2e5071e0ef2187cfd904eb0c3c3218275016d0c3e2b482758b0609d2181c0e90ec509d61818275022a190c37c86e10dbe2c742a68a7c860715fc13a421b80a6086a17cc5d50cb61c7c57742758022045437c86e10dbe285c4ca827515b10bb6185838d1e0e34042ee42d5871a27da163c8c51b3a0d2a149c3970de20b5213cc40707f6211213ac12f09c1093e136824e84573ba402b823484370a4c13a80cd04f108661aa8376842306bc24c420d929a11cc49241e796c22ffc32c41d78d2a1a4c06f414580aa0c3a0a0c6ef0d1a1fe438d81411c6504ee09d88fe8283133c1a4413b8a8623f209bc9a7132214ec4cc401190e2) (ReplayFast.packedGroup 6 0xc7a0f5c1890aee15fc2c0865f03d6226c77085ff148e17e47ec8e2503dd07ae77f85830b02172435e82e9058206242bf840d0aee034c0f58cc1028e18546148c25106a114c53441ef80a2172c5d28a6915163dc455341eb8aba17fc4f98a9914d2260c4e080d306b506262c185c90312386417a82f308d6077466d823f049206dc1a541898b0617240f581890c7107ae2c1857f028e16040f780b70862172470c82f505e60b240ee81b503f211a4037823f04921c0c30a8c171726303c60e8c1f17e214d425f81eb0cc907e62c18e1905ea13ec2c0857f03de02dc1e78cdd063907be2c1857f0b02172470c901703de091423483cf1042062412181dd036a06dc51941ef885238620f3c571169107563a084bb010e039455e80c5039a080412c82cf050902160428e8083a710540e9823f048a18146308c751562326a0e9cb9d0c062e6a0b6c5590fc505ae008802082cb05944c085831dfe217a0b2c16502d63bfc555817f02da02dc0c5c1ff02f726a437c416d9dfe2aac2c2870a82d73bfc08a8aaa80d317541c8826d047a093c034822a82cb00444f841439dfe2a0c08a88671a2e2a1209fc6cd0daa35e45184137853604da09ec065010e12e46b04139822a2d4a027c589027a04e4027805d004621740f9813f0a0640fc2b08164827f04f409c857d10ba050c011804f00ba04fc69c8e1a82cb1bdc232413d8b0621740f9808d02863a2c0b2850709e604f41ce827882cb21740a18e8b03e602340b282791e8a05b435d41658286217404681f31a061ad433f84090739058e77f8ae4828705ac501413f8ca20ad209ec1f304e23d142508a02827307cc0088222820f198429240fd840a3a0a06ec8e704ba240206cc57d01f902562498cc706f901ee073865280eb12c42468db680c71f0480440338eba1ed429b84bf0c2e3ff2017c03f00e62ab40758c4a80430d740178033117203641c0843100c615fc11a802100ea045403d8275048a35940a3816280f70d7463a825304a22e6c7a28c7f1bae34f4397854b17d635a42c4814480430d7420583b1004101d61ae807a80c701d4218835d1172179c29384031596418c745809501ba018c08a827518ea322c63f8dd70f0634f43bf872f0272091403e81068273094c5cd803f0a960fe45f5848b02890376501868681b31bc41cb82c71f1902863038a42806700bc1ae8233006608fc11d838100fa0b6413a80a100ea0a4c0c48d6500420362050c35d020d00ce0178033070202840a38d0901b902861ae8339086208cc11685e70752149c2bf84031d16084c04a8063022a09d45cd8c7f191608dc01f8c8701da01cc39887370efe1e7c1fc83f70b62122c1e3813917d502561ae830c80c734241ae829300c500ce0178d0906ba0e0419c8033012a045460f810b0b060d746848115021608cc11788390b0209d411b813d1e862c047bd409586ba01d403dc189065101d6684810a806700bc1c08233045a100c0198275043a14742974033880615e4745857f046634241ae803305e60a4c0fc40338af208cc684835d0bb202840fc402f8066025442780330b0600bc1c0803306ba0a4c04a813f02860e4c1ca84f100fa037c03d83b9048a0b9c45c8d091d0e01d42c0823080eb0b2403e80df095e13c403784310c2a303c5c98c1b183e00140a681eb01d2059430086f3040e109461886e9182e30444098d5900ea26cc2cd8c1c82cb1724341881309a6181203dc4af06ba22e42da8d090862359403d811502c7307c68b85ae80f70d741d48615181e304c60d82a101ea01ec13d82d30f421f544528c1e80f70d746098c1b01ea303c1c983a90e5a0014126818b1e8607a4608860b04be19da017c14306ba04fc45c809500660a4c1c08d0907523bcc76b807b05e605ec1a58fbb1262307c0b18a09005e13540ae8d9d03a6036c6618c2080f701ec1ae8ed7069607540ae802f04cd050e0198583012a04fc0f382f306ba22e41498d09028604540b241e7827e1f9a0bdc61510d616ba0b1cc0f182a2fd43c28c10827f02540198381109e08bc116835d052616d46848431075204fc03e823f047607546b284f101be12bc0bd838d031618540b18b410461062e6098c1b183e03d435688a50fa61e7c16d8b7704f6340c608417b86ba0d2409f41438c2a240467a88f6827f08bc09f839509e20d741498343046616d468483a9028604540bd83b9183e2e6c61b8c95189e043c0778b7882f735940c48165983e058e46985af20da19b20a1c18906fe0f0209fc35d1dae04fc08a833e827f0d7476b8ef31a1218546be82370436301204ac57f00673424085835d05260e0404a807d00f634241ae80330de60d8c1198165031620f428b834d057a15e42c38585020e3a1c1738245027d00ce1c0809500fa3424019413f816e04fa019c35d0b0e16142bc810705e608fc12288b9016e00cc15681f8820f20041e2409586ba0a4c1c08d0906ba0254379823302ca087c0c582e705e60b8412882710446042c00f85790dce16147af864d084a330473a40959a12042c1ae80951172041c17381630b0e050c12841638b0e0d741d481e7072a0ee419240959a12042c08380950b0e0d7410c4095842a041c11b82e7070232bc2c382e105e20b9c684835d112602541ca81ee812b0bc417388931a120bcc0b182410af20d74019817b022a)) (q (ReplayFast.packedGroup 6 0x440a54003804a025406380cf0006033403e8c49105631940048b970462040c638854b103e1ce413d828304fe1f5462d8c631b9e3b6c63b865100f603162588c6e812b000c0818c71091e31bc249832b18d501f60048b970072000c118810318e216f428887310e6a1ce439e877b0faa10dc61f807d18d60314245848f01290316118810318e203840658ff3012e138c60784b1045501f60048b97007208c428887390faa1cc439e810318e216f400180cb0926281c03a8ff3045901e60848c0e8013000c118810318e2038406580f701fe2f7c62485bd001231ac249807902fe061c0c18c0f187e04241458c6f0aae12c40b0900880f303dc5ef810318e20024635849301fe31242de810118ca08c40708a070e8a1f5403c84e8801300243c58c6c801303dc5ef808101fe31240808c650006040c63880e103e631ac004848b091e31bc1e88c2d03ce155c61f8183033e01f40b3810d0226367461a407d896601942de87730ede1da43ea80c50eea177c16681d08013040c63884b301fe312407b8bdf000608c406584fd0f9e1f346ad87c30e7a3fcc607807d0012106429a8dc9186901f607b8bdf01fe31247f98c0f01c2032c04b807d02fe060c2ab823b851630fa0f9c0ff189203dc5ef8231020631c40708493008a13f43e787cd1ab61ebc39e8b1b0fde240c04b8c350a4e303c0bf900c817f30fc04acc2f18dd01f607080cb1fe6025c2b7822c804b00945ef407b8462040c63880e118ea152c3568f288007000c0818c7118e616ec62480ff020a094a001cc73000631b40128bdf017e312407f807b00fa31ba03dc0ff172e00e404a810318e212d41188fb3020a319407f8b97010201940818c71096a08c407080cf0196122c249821318d6318c1e8829f090618f403d8d670f2a1d247cf81ab186a236c61f407b84fe0a7c03282631e2a07a462d8851037a01ec0d581af187e047461a40bf810201940818c71096a08c407081a5017e0cdc6b0823f172e040403c8c64817f02540818c71096a08c405f8b9702023194151829f18d2318c11d87cf0f9a356c3e1873d03e631bc1e6848f161e0a9c23a8537187e155c61a837102f907ce0818c7101c203343288213157e316c0f98edb0f3a09ec1b882410135084e24584930dc60f4463540bf834a025432f810318e212d411880e1019e08fc3e787e509c6122c247849318de31ac1e88fa90dc6155c154874d0b3d02560818c71096a08c40708c77017e31940808b97012a31bc24784e3047e1f3a04acc77017e31940808b97020a31240328231020631c410980950492369204ac0bf18ca041462481a502022e5c0818c71096a08c407080cf0cd219ac04a8c6b047e1f3c3f284e30b3e122c2ab8fa8847f08c40de4213989202040818c710462009c3978212817f0204032810318e212d411880e1054a1ca43e587f30d5e06bc10e40798d5a31d2012c0fb01ee094a001c10318e231cc25a800300f231bc1eb802517be03dc07d8b9718ca0a9414f823b18ee318c3e786e30e66128c11f402598e6000c03c8c6f07ae02fc5cb810118ca0a9414f8c7718c61b8c3288024817f040c63884b5049a319408280be849b08c411d82498f9e06f6399854a817f01e463780bf020631c425a823101c231240de872f0e6a1ce43f0877b0faa138c273848b1982155c2cf866b16c231dc3068573160a09060c18c3e837b08c42a54079820631c425a8231046a1f3c3e687330f861cf403c8c6501f604041098bde80f308c40818c7105460a7c6348c6300f22f7c0de8c6b0a961e2c5cb41bda012281c2ab855902fe06f461f4079846203dc03c8b96847f2ab463542358462040c63880e109c6123c5ef80fb046a3192001c10318e231cc25a8231001a2f7c07b80fb01f2319411a8b971892040c638823101c2000a11ecfbb187d000e02f87cf0f961ccc013800300e508ee1188103046a31c2006c10318e231cc25a823101c202040068c3500c206bc3f987510f961fac271848b091e31bc66085570a661672006c10318e231cc25a823101c2033c06680c7001a312407f8bd3172e319401c80730e721f5411ac8a518e901f65cb8039020631c425a82311bf10036040810318e231cc25a8231019a08d43e0802700be00040068b970202319403e8c6f091e0c0c23b827b050609fc31e8c5b1db6318a03ec05f172e01f467042358462040c63880e10e5e1f2c2718493091e31ac6378ce108ba301c5cb4231820631c40678431088e10ec6358e4318d908be0308c34845b303c115c10918dd088e0c38d35155d087e6388c6d087a31d210ecc3f1f7630d210ccb9718da08562228c74822f114463a410982fe060c61f81172001040e081810904a5084e2a58b96840f176c54441278c720b0c3c78df3024d02460e583b301220632100ca59064e419a0fcc25706fe144a0f7cd7103fe0eb472982c915b907ae2fc85cb04ed062600880d381a61bd40c483a681a707ac06986bd04861c0a069c1890aee160c2bf858103de179c06981f90402261c5608a65156d08062bf8581031207bc2f380d303d607fc2c186150402267c36285f0840329dc79d8389161219ec58141f983de15dc2bf8581144a27ec50681f91f6d07be0f585830b0217240e381ef146e25ec4fd81f91f2e085c4dd41f98afe160c30a41ef8afe07ac2c1861503fe) (ReplayFast.packedGroup 6 0x25a2037c4430a6a376c2a54067888231d202dc93f048e251202cce9d00fd014e0088195111e07846778147036e16145ae8226809b05141284043832e3122017c81d04a5009628f87030bc500360748809012d00262248c74800f124c17740038022051a000c025000e31cc0018c49020631c42dd84b504620384040800d09c61f343e587d10e7a1dec0048261012e00040218039004e316c5cb824518ca0b2c04d4009805e303c0018c490012032c0bf8183047500360818c7109260034635402f820631c40038c73000631242dd84b5046203840208187009a31ac0068877012d0036004810318e2033c245848f1f5231ba001c00718e6000c06780cb019a205c0828bdf18ca0034607802f0eda014c13d827f00fa318c61f81ab03f609c40c281111c59014e017873f01960334067881717be03fc5cb80390012040c63880e11d4e1e5c04c8c6b18de122c7d4402f81960334067881717be03fc11f8b96801b00240038c73031e30fc0d58003001a07d406580cd019e205c5ef808101fe2e5c01c810518ca040c638800718e612d4118854b115e1cc415182a5053e1cf46348c7718c6184c1b682710ca209ec3cb8c6e801b032c06680cf102e2f7c04080ff172e00e40828c65020631c40038c73096a08c40708c5b0a9622bc1418731054a0a7c39e8c7718c61e5c04c821318dd00262ab800d005e30fc0298bdf030606146248c0f01fe04140048059049500260018557001a00bc61f805317be061460781190af20022029c00700061b5c2ab802f0af615e42ba8c3f001a05fc06380f918920604607811900a6351c40d8321060a0c24183847f025500be006817f0006032c091830b02e900360018231005e2f7c0068c4901fe2e5c02d8067186a01e4619806f187d01e60de876c80df041463280ff172e08c403e880280cf047c821405b800e31cc00181af03620582006c10318e2001c63984b5000603842dd81a5001a31a41a08c3500b616743f5877d039d016e003853318e501362498877140d00360038c73034a040c63885bb005e2f7c07081cf000e31cc0d2810318e216ec04084b5046203843ba877d0fc21f542cf8da509c61c1438486a5091e31dc53d8c6f0ca20aa400687f300ca31b2017c10318e2001c63984b50006038407b80fb01f22e5c6328c4900be00bc1a08c6907560a8c13087750d5e08f2017c10318e2001c63980f9189216ec07b80e1186a0bac3bc873300f5001e0018231020631c4070805b189207c40038c6b009a2e5c017803f0e5e1cc439a87690e7a1dec0338c3f00de281c56f81cf17be16d407d8cf318ca155c1d5816718d2044c084406f80de0092033c00718d608c4081805b009a2e5c017872f0f82019c0018c710196048c0bb9045012901be0038c6b0462040c02d804d172e00bc39787c100ce31240018c710196060c03c8c3f18de048c0bb855720110136033805b1892000c06580f717be01bc0c18187187e303c28a804d062501be0038c6b020631c407b8bdf0926040463280670006016c62481f10462281c39d87450ed21f542ca8c7700de0d041b78679186a1f2461f406f80061b441634067800e31ac001805b189207c4118810318e203840bf8067020203dc6328bdf0926281c3a087450ef61f542ca8c7705c631a41d585bd03a1019e0338c3f02fe001c635800300b631240f88231020631c40708b97005e00fc748872f0e6a2b7c5ef87690ef603ec0e78c650b6a0eac6798c690aae0d040b381131869019e0bf800718d6040c6388067172e3a44012406782fe001c635800300b631240f886d50da208c40818c7101c2032c08080f718ca2f7c0228493140e01f43a087430e8a1dec3cf87d50b2a31dc1718c6907560a8c0e882d709b61fd41178d44800f01bc5cb80f717be0404632800300b631240f88231020631c407080cb0b7a019c0bf818300f230fc637807d0a2a12c4181836506e60004003871118c5019e0378b9701ee2f7c001805b189207c40818c7116ca1df43ea814b00ce0f3c1e88c6d18de123c27e414b820631c402d8c49000607c45b287770e7a16f40378b9701ee2f7c0808c6501c239a404b814b091e0f4463741f1834606840b0cc6902130d0461a406781ee2f7c00186d10dae031c021804118b6303c08c806680df016c624810318e2032c0378109186a06842de807b0e6a1ce43bd87d5208e0584637807903e22f7a03cc18700f105860818c71096208d2086c5fd187d0426001811f1b39016e0848c6b018e033c066882b18ca032c40b8bdf01fe2e5c00186d10dae08c40818c710a961cbc6b7810d0916123c63783d103ce18c461f863d0296200c0c28c0f0232016c01a843903f6316c78a8c628297000c06680c704f60a0c13f8c5b18c607d402e883304e10436118854b0e621cf401c80030da21b5c07080cd018e207c55f809704f609fc03e8c5b02fe318c61f81f500ba07dc138818510660ff4182861f181d042606380cf019a20ac63280cb102e2f7c07f8b9700061b4436b8231020631c40708493021230fc748881f030a09ec1418c0f18b6046402c843903ee0f1c2f38fce8213032c06680cf102e2f7c0818c710926031c4158c6501fe2e5c118807d103d02562ab809480fb000c36a86d10dae033413d827f00f902568048c6e80fb1e6c631407b972e08c46d7400982fe)))) (q (q (ReplayFast.packedGroup 6 0x31c4003805100da000c607804118da0034245802502661d4c3ad87690fbe00e463985310b6e153a01cc3d10006303c0f38c2d187e155c29e8fa7189206a43458c68804b00342458c7118da12cc003805100da0f4404780390002149c34f85e718ea009404a85310a6a14fc6398c35099e18c40e185d501be283c63288a50d5a1f3c3f6863a812b31c401c8051000e0f44006848b0a4e009463a869f012a1a9c3568c7718ca134424182451dc102566388c6d0966014403680e909ce1f3c3ed81150aa5009629385b509ba0092006cc7118da12cc028806d01d2000c60780410002025c006873f0e8a356c3ab87d50266138c27e85b70a763124639841f024a31d4356860505723192036c43b032631b2028cc7101d2000c607804118de123c04b873f0eae04cc04a80070006303c0208c7118de123c0368b9700a2149c07480970e8a1f5425884e30b6e14ec6398e0918da0f3c22e89eb081e1c042c4905e80db1154067400798e231ac0048c7118d6000c0038c0e802f043c088821c800f281c39f875701d214ac71c8017000d00e663880e90006303c020803918d6111c2958a07000e1cfc00b806c80731a946388003181e010401c8c6f091e12c404a800c807306641e786a518e2000c6078041032600e463985b7096a0034405848b172e3304028845d1ff100e60cc819318e206f462485bd00722e5c0e4c45d19c106f60cc8193079e000409281ab172e117453784128357023c0018c0f0082152c067848b1982079c2ab80f9187d06663528c7101d2000c607804118da10ec259800d091e31bc04783d1033231241958c7118da12cc21d86a518e614c42db880b09ce2e5c3e787cb1ab600cc63a841f186a18140c48194833312cc0018c0f008210ec006848f18de122c07485bd0bbe1f443bd81cf086e069461f81e718e505660408003181e000408781af02b227e414e875f0f1e1cf47f98c4881f3000c607818502221cbc39887690e7a059c0018c0f030a00040d581a918e631a42678831103a03e20cac16b16cd063e2c489a0803706840018c0f021e01840c380e50082021c0008aaf04461d7c3b08ce50b6a1cf469587791fe604cc098848b0922149c635805108c2103c4cb83c718e6075400d41838006197460741538006303c0c0811102a638e45cb816118d505d60008857098a000c607876d1bf605d46328747056e0cc20bac003181e04440cf876d02ce155c07881cf0b6a13142dc85ab18e505ce15c82c518ca0464634416187a201442308ffa82a7000c607819f16ca31c40758b05055e31cc6358b0b196e31b42ab84430bf9051e0cf8003181e044461a8147172e03ac28082af0eda31ac0b3814b8aae32da0a3c003186a303c0888cb918d638e43a9875d19ae04ae4c78c6c823303c46ef4109821e14dc2d08ffc820315141108e3880930004046881318e6000c60780490996312421580f1034a30fc0c08559039e2e8429e40db8002040406d807f80a201fa06dc101079e16d46388003181e2e5c01d80ef0212109c06d84af18ea115c7138112821331c45cb80ef0006303c01d85b5000210c40398c750e5e1cd439c802b0eba1dec3ea8109022612bc25b80df0c6a31da089c02b0002139c45286a718ca072463b41098b6a000c607810518e6172459181b5186904160018c0f038606e40df8c35189230fc0c082ea80eb2ab46dc80748207045449a410181fe31aa04dc46b013503fe0018c0f0a561c0c03c893481c3113463a403f8b8631ca009c03f0a21000e009857f0005014e218845d172e03bc029400381c2000a07dccb9172d031624584a3018a138a01cc0e30a9600e439a8c730ef61e9207ccc630866319207bc1a105d614d402d877480ff117403f40e18b06004a067c54b01c63a3a05fc29d01bd004e009862280b71ed43ae8419002e054a029c48b094631bc2588e5a807303cc01c854b0e621cd439e877b012e3cbc21b848b017d004e0298c7100260254489805b18da033c1e7805318e2004c2db8e5718e5033e0678b9700a631c4009805b18da31ac2bc80cd01372ab439c87d500ea026a067c01300022a5204ac45318e9016e0298c710876004c0708142808b159402284930405004e63a802b00a631c40008585019e100c07b845d012a004c212805b0b7a16dc6248c73037207946d886ef0731016e08a8958802731d41dd801300b6036c6398dc90a6630d204acccb0af2025207bcc7518da0384381811512890386298853518e6368461a40cf98e231ac2bc8463198231bc2468921019b16f42db8c4919f631ca063c0c712c2258a063c62506bd026e6708c6e80f3045463a405380f2014c637857918d6161404a809b1996031c0cc8bdf092224842a18924818f28e449c409b812a332c0008c751d16201c6c2850f00b613242638c73013314c463640958b5214a463940538b0a0004262850b0a1e01e4293857909020f4c6608031078e0f7c63680530a6a14c461a8d9d18e5014e6368431098a023c63a846709f201ec0298c49057e31cc58b88e280f301e42bc8cb680f71a9431e802b18da000406f8209053a31dc30284c11ce501e62c2800108f231b463783cd00f631d42308b970862149c08a80790a1e13242658c7318ee14c40b9807d9d32154203ccfc900f101ee2c2800108f2142c265807998ea1c0c30d8605022a) (q (ReplayFast.packedGroup 6 0x316c2ab863d00be113c2fe8c49024a0a741348c6303da098c3c887330e4e2ab403983c918e201346364019865631ac01f8bdf000202940bf80430006303c0078c3f022238e43ab819f056631c402281c3028d003e01f8bdf011e000402c8c71001e31cc2678571037e037c7d5829d18d6111c00c817f208a05e400f803102460294051841d1dbe122c13d8813056e31dc63284b706a9006602c8c71007e2f7c0078c73099e15c47d58c6b088e000c607852b008e06fc000808f01be009c61a810f1c721d4c3ad8d6f0f6a1ecc58d8c6d198219c424583f3003200d43198191189216f440c40358c7a0a741b2826f04ca318a013c00f18e606fc2b884cf011e000408e817d073a2a6a007c05918e200fc5ef846d0006303c2db8081012a026c0c88c49034a017407981cf0ef21dd43be87610fb61f545918c35037604740078c6b094601b46d2807b011e000406f80350905003e07985b7034a073c3be87d50ef21f6c3ab8775011e11b40018c0f0002111c71c8da50016003c03d80bf004d026e04a803f17be11b402c8c710102000c6078eb5094631ac2c2852b1199025601f8bdf08da01646388081009616dc25a808f0006303c000817f1d6a122c2518c6b008e14ac223809509c61f3c6ad87610f5e151459183f318da30d41e384cd1d621fdc41e8404812b0164638803f17be05fc23680811d6a128c63584470006303c023848b0e5a16dc25a815f015e02b407980f51892319404d828d1ad230d46318c5b0a6607b410885190ac502065cb80ef005d01662b58058806b18f414e804b14be00d413d826903d209ac6318263115605ca02ec5b90006303c1e383d107ae31ac636852b086a14c405a4059800200fc5ef805918e6127c2628003181e2bcc7d58cc1090206446358c6d078e31242958435057d016624f808f0ae206fc0f381510062008c2f08d19014e3b8c2e081d71ae500fe0018c0f0002010401f8c4901ca061c04a800718e6016461f8571037e32dc42b8c6b0a56017461a8a210b6a030a02ec571098a2bfc0c7817d090a09bc2c1869b0ff60b7a02cc03f189202546398003181e061c0038111033e051c0e180450eae38e40a98c6b0eee32dc3b587bc808b1de40ba403f811e000c6078045172e038c02c8c6d0886152c01f8c3f030a0abc07c8007029631aa01fc04508da0174639857119a611b4022805d18e615c45cb805918da110c26780e318e2001c0bf8aff19a200fc61a405988da011402e8c730372000409284cf172e023c00183d700b230fc2b886710102001c0bf8b2102ee05e400f812304de1a4409340818b8a030a02cc3d70006303c0c281930355011602283d7196a01140e48c6b099a000c6078c71000e124c0bf8185187e026c61a805918e63e6c2b8858119a1016607484b50a660562022cc6d008a31ac0b08c710876033a022cc6d0206016461a85350006303c2958435008a020463a4059800206d402c410398da000c6078431019e13640b08c6b18ea14ac0408c35020631cc29885450f761eb408a85508207171466687030b0e040a040cc6d0792000c607852b00ca071c02080810002043c29a810918e606e40868fb92046030430281351c8e1b2c17f8c6303da0c62086c52b0f761eb42df854e82132c8c6738544819f31b40018c0f18e2001c074817f030a30fc04d8c35007e0d1c63985b7019d00fe0018c0f0b6a00fc067c535021e12cc0d780330f0e04243e587d709ce28f42a9409b8366333408e8c3a812b11b402e8003181e03940d281870b72001c0e781610ef231ac6ad8545025501765cb80e3005d013624f8ce108be2e5c076804d18c900be6378003181e2e5c01d802f18e211542db84b500e6202c39787350f6a1eb403d805d18d6151404d8c6c80f71ed42db8c6f099a13446368c770a621a9c3b886090df2154a02ec02f18e216dc5cb8455096a000c607803b00e61ce43ea84e309161cbc3ae8b23186a1cd43d6808f00be00047d485570af2014406f829d0d5e30fc08e805d081a2bac670885118da0c3c298855280bb2e5c63884550006303c01d80730e5e1d745918c3500a21ce43ea85b7096a11a40898c7480a3000c60781b503760434624402f8b1a000c6078b97007600042628051093a142c287843100e61cbc3da875d0fe22c8c61a802f10c611e4636833b18ea14c403d841f033a0704302874b18d21944154402f898a00042878003181e31ac295854518da29446608579005e31242dc892a805f18f4352808f000237cc14e868118ee130c33a8709005e31a2028c003181e2e5c02884f709361614635844f0a562432028c5b50006303c5cb803b00e21cbc39a875d0fc21eb45918c3500a231ac227852b00f21552028c5b5172e32dc431857900a2140c1bc85d50819014665b85570b1a023c0018c0f0076000411c8c7508b631b419d8531109a167463b81b11bfa31a201cc445002f302c636400d822208f2003c003181e005c0038c710006303c020805107a201b40068b97019e152c24587311a5604cc293803904a20174234840e8073000c607804118e2001c028806d001a2e5c2a587311a5604c418a81330a4e1cbc3b4880304f6033c24583d1011e13345288cc104a22d3c2fa82530aae000c6078001141e037c0ce84011f4e05c461f400d800e01440e4800c804b0f447fc8cc0801b) (ReplayFast.packedGroup 6 0x30425780010a560f2c1f9848b092211c42378bdf0bfa022461f81bf0d96037c05c8c6302e631940bf8f1514fe316a022cc73001e31bc00584b918da12c463880370006303c22f8e5918d614ac7308e4d0e023ebc63a8043822a29da01fc003181e14ac0078c6f186a043c7d8804d17bd00de2188e59002b0384635400b801610c4639801518d6396403d401581c2002e00a8c77007e31a40d18c73001e31bc0438003181e00040058b97007603ac28880810e621cd415182a90e7a1dec63286cb006e04140df8bdf0b7a30fc1468c7103020abc4d78c6a8017005463b803f18d231cc0078c6f0006303c00080450016010c15182a918ca1b2c12281bf18b630fc088818100b232e463a8c6b0bd60f2c71c85230f661d6a02cc003181e31cc00a8c77000200fc63480450016010c15486cb037e30fc0c08111038630d40d18c710b7a0acc07b8c6b00ba31b2005cc73001e31bc0018c0f00c2002c0328c3518da01f4638805d18d614ac246805880fb01946368003181e2c2c22f8e4d18d63ebc2958874808b31cc26b8003181e03cc0788c7118ca1acc63a82451972170462d85ff18d63d742f585850a5624b2021cc73002a31dc26b803f18d2068c0078c6f010e000c60780010e921d3c3f9873d0f3e1dd401b8bdf0112012c021817f0302028c61f827b037e037c15c8d4d18c9010e0d1800f18de021c3a4873d0fe61dd401b8bdf1ac21ebc71f811916ca16d46328c7106ce118463a804518d500de0d18003181e061c01a8abd0232073413d8c65075200da00ac03f18d2068c639800f18de021c0018c0f0cbe0ac400a8c6b00862f7c02080e5030e00d403e8081161631b403283cd0eaa3b340e9877502323192040c05f010101f60218bdf006a00546358c73161601ee0338c6c808700546358c73000201ec218804318e21324253807c80f700fc63482b10346003c63780870006303c03d8b9700be00ec07580819a3a144203dc01518d600fc63482b118e6000402e8c6d00ca01ec63884c9094e118403ec5c10a1501ee0d1800f18de021c00080f30b7a327471f87d500db05fc0628ec880bb117472c4015807e31a415881a3001e31bc0438003181e14ac0098b97002a01840058065186a31b40268bdf01c20164245848d1d6a31c42c3845f10e901660078c6f0796000c607804707e61eac3d887c10eb211d4099855702fe06044d08c3e809b124472e401581c2003c6378087007e31a40d182b100262e5c639801501e603940788c7117be319463a80450f561ed420d8c6d08be12a2022c00f18de0f2c0018c0f0a56011c29183f30bd6122c0a28c5a802b003c637808703460ac40098b970796000c607852b008e35843a48ecd0eae1ebc6b3877507e6122c2488bdf00963ad452f817f04f6046471c8c65002a3d441a98c628027017c22780eb1a3a004a01fcc73001e31bc0018c0f0002071401f84c9104a318c0228c6b008e14ac1e5804d172e017c22780eb00261cbc39887330f821dfc1f9849117be02244098c77010a36ac0cf81a10aae30fc61a839d02f901360018c0f008a31ac2958c73001e31bc000804d18ee2b0c4098bdf0116124472e8055822230fa026c003181e0114635804718e60714000803f0992209463181c7001e31bc155804d1022022c0448c3f033620fc5ef88050922146a026cc6518c60aac0078c6f0c82197c6358c75089a1aa40268c6d08be1adc0b2404d8836180c1f8404598e60714000803f09922094631800f18de2c2c63683cd18ea00ac2208813102231dc7be8c670c0a319478986a907e100fe639800f18de000c607800118e200d407985bd17be02244098c77007e2e5c01d807508aa14444058c6b0e5e1ce435580571ade1f5463280c5014e3d440a2827b18c6316c0f68352807f31c40008c73006a2f7c044881318ee010c07985bd007e31b40078c6f079a31d43538f131ab61f3c2ef403f800202244098c77038a003c63784d3007e037c412829d056e318c63287290d561f4c15d87e918d619cc1e7845d1cd9010e2188447087631ac72c8c6c807f003c0008ac3038a20947be40358006303c0c38006805f1f0c804855710ce16a2013c02b00021ab43538c65112a31da012cffd0a6e1d9c3df8e708033160c052400f807e2f7c013804b005e003c63584a308ba0092007c00f0b0e03fa007c02f007e2f7c013804b003231cc0078c3f0006303c00080a5093e128c2c28c7118d6111c2db852b006a153c2aa85330dea036c61a8137199a060462440358b6e12d4223804b000202942458003181e04443ec87d70fb634ac3ae87cf1c722c8c2718181186a03d46248ea518c900be01f8bdf004e012c00c8c730006303c0008c6d0a6200bc052848b093e128c6388c6b0aca3854481402f803231cc63685310676009c0018c0f001e30fc088803f17be05fc0808c6b0946058463885b70fc6155c63a86370c0a186c49f4027803231cc01f8bdf08da2e5c017808101da03ac6388c651892127c026814518da110c0cb85310006303c28680b718d614ac03e85448033006401f84a517bd00662678003181e003c61f8111007e2f7c000832b18d6006405480a714be05fc0118b971c720abc24087530162155c72a40198006303c1958c6b008e133c0078c3f0222020c01f8bdf000209ec00c8023009601542408631172e))) (q (q (ReplayFast.packedGroup 6 0x340058003181e30d4087800f18de31b41e684b900ca0024624808700262c3c00c875f0f861cf42b784770aae18f400d8c730ab230fc00f817f03222f7c020809701ce02743928c6504f607a412d8a2918c5007e0048c49036610c40bb801f19d5006e636800f18de0f3425c8c350016004c21080190ebe1f0c23b863d0ade155c3b287a70e7a1dac3008b0f0012312400081b9004a1b2c6318033003600d46348e01187e05dc319801f00620b7201ac4d70e2e27ba019c009189206e400086cb18c6000c607810f02fe00d461f8e7d006631a40ec901a806b05fc0048c490006303c045819107362f7c632804101ce025a019c009189206e400086cb18c6000c607810f1b4639f41b28c69058a387a012cc6d001e31bc1e684b9186a004c0268420803700246248e7f087631c200cc00f18de31b461a8013079a12e42108003181e043c0008ffd1f4237fc6398c3f18d2022c409804c8027000c60787bb19ca0552006cc3518da003c6378003181e2e5c01d800d04320064587400d986a14d4636400b8006303c61a810f001e31bc63684b900123124000848b001631c40068c6b09222f7c04480131efe009463984c90b8a20542878cd101b21bf200cc7bb0f7e339439c87a913f1004e0018c0f021e003c63784b9001231240258eb508b205fc61f81a7086a14d471c805b0ea5003661a800b18e2122c6368009189200040068bdf00262e5c230801b18e606bc00c401b8b8a265a00cc5350006303c0078c6f13f21d9c3df8067161d004e007806f18dd003661a800b18e2002462481970a19002e2458003181e043c0078c6f18da0f3403280091892021c000848f091a2f7c635805708fa3d8c22c817f187e069c00580f518ca0a341488c6318b614d467481ed1c8d002e0d38003181e043c63680091892003c637800b0ebe1d843b5813d02ce0a742ac8c730372205c26b8c77054a0aac632828d18c5002e0d38003181e31b429a89f88013003401a8bdf0032002402f80128013002c0068c710b7603cc0078c6f09760694043801b1c7e05fc006803517be002463580010e45006e0048c6b003200cc01b822518ee0a9400d8c64806f0064006803517be31b401b8fb1087d00de0078c6f079a356c0068c71006e1f1a019c00d006a2f7c0048c6b001631c42dd80f3034a00043bc81cf02fe1c8a00dc00d006a2f7c0048c6b00ae0aac63184ab1ea1002600c800d006a2f7c0058c710b76003c63784bb034a000c60783cb091a01d45cb80090022011c07984e30f9e1f443d7877b07e6073c097817f0f2627b200cc00b001a31c42dd80f3001e31bc25d8003181e10c400c8c6b008e0f2c24684e30f9e1ebc57a4019803631b4218800d006a2f7c0058c710b7606940018c0f000211745cb804500a6006200dc431001a00d45ef800b18e216ec07981a5001e31bc00083cd003631ac29887c70f76356c3bd87cf00da2d9200dc00f18de0f34005800d18e216ec07984bb091a138c3e780371ab61f1a00cc17f1d91005e00c8e4480273ec45cb400d801a003c637801718d6002c25d81a5010e000c6078013172e006c61f8039007e00cc07081428073003c6378087002e31ac00584bb034a00340098b970006303c29583cb0862117c15f8c6c806706ec2988c6d098e393421683d91e32294c25680ba803704440c085591c723fbc29e400d80362e5c005800d0066000401b814f18d900de298800a8067117c04c401b81660a740018c0f002e31ac023800f18de002c25d8037009210c4039872f00a231b475c8033186a00e400d8c7518ca00ac05c860480a310c40018c0f0002131c63a8b23005630d400d80de8093005c024404d8c0a31d200dc00f18de06ec59d8050801b02cc00b8c6b001a2e5c00d811702850126635800b0006303c2dc852b089e244c2bf890c8037000c607801718d6011c005843100e61cd43d685b91e4500360078c6f002e31ac1e5800b0006303c006843108be1cac636400d803630d40018c0f001a006c61a803918ca091462d80bd0166005c635800b034a003c6378003181e00040248c6305520aac0f68c6918ee15246fe83670ef6022c04485b5179a073a024c01b186a00e4632829d002e31ac0058003181e02340248c77056231a40e087ff18da04040018c0f02fe061c7638bde8093003c637800b0976000c60780b906ce06ec2da8c3f030205b201cc00105460a7c1528c6918c631dc0468dfc803702f414e800f18de005c63583cb0006303c023800b09760694043810f155e391c3af87c3006e2e5c00d8bdf009200e46324049809607a40078c6f048a316c0f68c63051a3d44139848b0c7a11da01cc00b001e31bc151829f054a31a46318c770b72012201bcce50e6a060a00bc01719722e5c01c8c74802f00dc0268c3f0116005c0dd80fb001e31bc00584bb034a000c607800100be00ec07580730e5e1cd43da87c102ae1dec14e81cf01be132c2638c7718da0f345878c090b1e19bc23d40178016000c6078c3519722e5c01d80eb00e61cbc0198016809b002c0078c6f0006303c2ac85fd01f5011601d85111a92411a01bc003181e05fc0c3850d17bd002e0078c6f18e6002c25c84b118da31c401b8b0b18d500de639800f18de002c25c8c6d096231c425e8c77006e000c6078045172e00ec28887350ef61cc43bf872f1ade) (ReplayFast.packedGroup 6 0x4400280d7005e002c4b88019003a0ea42f38207198201ac473821b00270cb40fc8caa801710444b48019003a00bc4928011000a0ea4417801300161a144b181ff07120c6448c82fb09f63b7c04f837f0051004e01580d7005e004c01388e70022001449280d7075220a44b1821b071203f418c831f12320f941f683ef06020bfc39089350ea615fc0998587041e22d42d489590126072c0f08bda8027239c49285d51dc217dc0ff83e305f2004c02788d880570064094801c8033004400280191ae2086c01b803512e200ac1748aed12e500de00880050032035c0178d71043607bc1c1823312e615b431040358d4a035c01789250032258c4a683a912d2008c18889350afe25142c38959062e076c430402f805e007c2c488d9002200144f380308067161430a402f8b1200bc018c585126900be46c8011000a00bc4b18b3f11ce41ac08d9066805f0044002812f040100660088019000900b6551896880570e0c00881ef000900a64848317075d00364ac80c912b225bc0068944801326140044027800e3bfc4164025800a33d400f4007800e15fc0038115002223c4012817b03fe161405b40258b0e001e01286dd0dea042c09c81ff000d009608a8011061e062c0b74023818e259c4ae862f12d1007e77f801d92020cf447e401b9dfe2192004c0090c7d00666f38ee0802f04bc8338a5903fe0f8c2ff4013850e04ec54b400f840a0b44144831f030e3fda006c5790c7a25340018cac801315ec0964005801204543d188ee800315dc77f8001074d000e106896e8003000428180188003004c0008ad71c32140c20484d70572000c3518fd9046e090c00780d1065d000e0008e1905922b5c15c84d70812000c2bf80110b02004c2a3858d0646169c389868902b61bec045801d005200b40448149002e39940cd823703fe090c7b7800518e900062c080130a8e007c2d285a71f2a160c3138001001a21643ee8243061e006a006c5c10d7900060f180130b02007c2c1862712f216942d3822902b60c8c001827d00021af435b8509006a3acc00640018b02004c2a3801f0b06189c13e81e312f216942d3822902b63e5442c801b061e08dc12285c10001007e009800f03fa06b41d1400f801e03542d9400f89da37344064003801e007c2e283330d7a0234044802b048608dc1228001992a2e6c5f58c7f00021154001401f8b8e006200dc02b109220ec4618883069e22b200cc1890d69003e77f800e802f004c3448581061e230c44188ad1bd62272007c0170022003a00bc019002e3f64009850309ea1acc18785f914560b54161881d17a604fa007c00f0d6900661798017802e38641c040178d6e160c0b48fd9002e07742d381b7111a1c7200bce19002628ac33181ad03b9004e2c080131c321ac200ac92517f22362009c5d50026005456b85f70aee18da00ac0130baa17dc2bf837880273bdc77a867f10b23bd42ea8ee1046e1acc0088ff5002500160028c1f172630640508c168027032c77b832f01a5003e2e180d2801b32246228c4f18fe321c2c98bea8017085c03440099dfe23da003c5810b0602da001ce2b0a9500060048c490006122c0008c6b000e003422d8c71001e31bc2478bdf032e11f2001c00b172e00342188003181e00ec003800118d6116c63880ef00e61ce43ea800f18de12c463a80091892138c27285b718e606e40134001801a10c40018c0f00162e5c01d81410006303c295800b172e003c63783cb001a00ec2188c75007a316c0048c4900021dfc69583f3091612445ef8a7f02fe064402a8e38801b00246248001003231c4006801318e606e42e2816303bd003600680148027000c607800b172e00ec03b8143001e31bc25d8013001a31ac1e5872f0f8211d42cc88671235004e00c8c71000e004c2138023001a31ac0078c6f0002122c248801717bd00660078c6f001a31ac0058b9708962ab403a872f0e6216d43e0802f10ce40242c88c7280270034635800b172e001c0078c6f098e134c6388c7308962ab403a81430e5e163c031400d800e0f3c21384d318e6302c638800b172e003c637800d1f76053461f85750ab231d422b8910801b001c6058c71000e134c6398c350006303c006872f0eba2c8a006c00b172e03bc0018c0f007601c2005c007000201fc0058c71000e003c6378003181e31ac02383cb088e123429583f30f8a1ec42ab87ad18ea04542aa85b50199002e0038c0b000e117c26380091892002c61a81b51cd5002e0058003181e31ac295800f18de0f2c023800708be131c0048c49000231d4381802b089a00345ef849107e61eac3d8875d0eb22c8c7f88c73187e06e473f8cc905ca159a006ceb50b0a010a005c0030b0e303c635852b000e117c0078c6f1f622f7c24885891239001e0018c0f001a004c003800b197231ac2c3852b124d002e6368b97042a000c607803b001a003c6378e4f18d9001e0078c6f001a31b410f8b0f0f761eb400385b500f2154a003c013001231240bf800717be0224638800b003603bc00c401b801e31bc0068c6d161e1efc39c8013001231240bf800717be02240058003181e277c00cc195172d003600680138012312400580030002410c0148121023e05ac093400d82fe0024624800b036a31b4001815d1a1e00a4010853118e616b4003819717bd002e6368c350a6a)) (q (ReplayFast.packedGroup 4 0x13fa00cc57f1269004e00580d7002e000c4b78011000a007c06e80131ae240cc4b181ff1fb225a200bc00b12de239c00880050032258c00b84ff003e0bf46b88369070607fc0f58972802f0044002801912c6236400b80308033002c4738011000a004c27f88d9167e00c2009c8e7002200147bb801e801f002c4b78011000a004c4b1801b0032239c10d82d1001e287446c84ff0039006e00989630d4a002c4b780d7129a24940018d250cbe18a43308969128a082c7c840198032004400d40198026258c0088005001625bc012831b0d86041c4b486f3046621b41bf83a1117625ca009c011000a004c00c858911b2006c18f81ff012216044ac401b8b1200ca00cc013001625bc06b80031f0a00b2009c00b12de035c47382d10026007c06e8a1d0032000c513864707ea25a2009c8e705a21a9400880050752004c4928019065a07e41424019801625bc0ff8fd905b225a400d86610c5621f2009c8e7001625bc06b894d08e63e144b48af10022001435283a90025002e06b8011000a0ea40178019003a002c4b8802700463b840ff831905f60a54473832d1e1a32aa011c969124a00444b889630046410418881ff043624d42c38334804f035c0178019003a002c4b8802712c6081c2ed8cc11dc2397c03581ff04ae32ac47340278bb6) (ReplayFast.packedGroup 3 0x71dfe00044848011105e0082000c00b000600342c480008007160c000c00112c6004400288d9000600244928b69003100262c08003801600342c283a90022001400588d900520c5c1d982a3001a122c4ac800f126a1854833862d03190006001800f12e20004004892507aa0ec4536400981ae2534007897100022564005896f08e632b44a24003801e25c4005896f01ae00441d488e7002e249400180130036236400a8a97092e0f8c26c801d000200244ac831703c22f640c680ab1482185200ec8e70022258c10d8d2513b60d5a00dc0130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27261 : (runProg 6 (evenMask 217) (s27261,get4 s27261 0) p27261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z869,Z5374,Z869,Z869⟩,⟨Z1750,Z7077,Z1750,Z1750⟩,Z2613⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4546,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5677 u107 107),Z1082,Z1082⟩,⟨Z1919,(R Z7671 u116 116),Z1919,Z1919⟩,Z2855⟩,⟨⟨(R u71 Z366 71),(R (R Z4824 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5780,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2072,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z653,Z4999,Z653,Z653⟩,⟨Z1556,Z5864,Z1556,Z1556⟩,(R u126 (R u110 Z2388 110) 126),Z3498⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4028 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5391,Z910,Z910⟩,⟨Z1791,(R Z7136 u28 28),Z1791,Z1791⟩,Z2665⟩,⟨⟨Z290,(R Z4619 u107 107),Z290,Z290⟩,⟨(R u7 Z1135 7),Z5700,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u110 Z1955 110),(R Z7810 u116 116),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2876⟩,⟨⟨(R u65 Z428 65),(R (R Z4852 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R Z5799 u107 107),Z1322,Z1322⟩,(R u121 Z2126 121),Z3317⟩,⟨⟨(R u7 Z710 7),Z5037,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1592 91),Z6858,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2426,Z3551⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z5413,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1826 44),(R Z7343 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2735⟩,⟨⟨(R u7 Z315 7),Z4712,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5730,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1996 7),(R u57 Z2940 57)⟩,⟨⟨Z486,(R (R (R Z4872 u12 12) u76 76) u107 107),Z486,Z486⟩,⟨(R u91 Z1379 91),Z5819,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2247 44),Z3376⟩,⟨⟨(R u71 Z748 71),Z5256,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6894,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u110 Z2482 110),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5613,Z1044,Z1044⟩,⟨Z1857,(R (R Z7529 u28 28) u116 116),Z1857,Z1857⟩,Z2826⟩,⟨⟨Z334,(R (R Z4774 u12 12) u76 76),Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z5760 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2050,(R u57 Z3021 57)⟩,⟨⟨Z609,(R (R Z4891 u12 12) u76 76),Z609,Z609⟩,⟨(R u84 Z1435 84),Z5842,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3425⟩,⟨⟨(R Z807 u76 76),Z5309,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1706,(R Z6972 u28 28),Z1706,Z1706⟩,(R u121 Z2550 121),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3984 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),Z5378,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,Z7088,Z1755,Z1755⟩,Z2630⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4562,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5683,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1923,(R (R Z7739 u28 28) u116 116),Z1923,Z1923⟩,Z2859⟩,⟨⟨(R u71 Z370 71),(R (R Z4836 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5784,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2076,Z3231⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5012 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1578 u27 27),Z5869,(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u126 (R u110 Z2394 110) 126),Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4041 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5397,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1814,(R Z7150 u116 116),Z1814,Z1814⟩,Z2671⟩,⟨⟨Z297,Z4640,Z297,Z297⟩,⟨(R u7 Z1143 7),Z5704,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z1965 110),Z7847,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z2885⟩,⟨⟨Z440,(R (R Z4860 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1338 u122 122),(R Z5805 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u44 Z2140 44),Z3322⟩,⟨⟨(R u7 Z719 7),Z5042,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z6876 u116 116),Z1606,Z1606⟩,(R Z2448 u107 107),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5547,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1830,(R Z7413 u28 28),Z1830,Z1830⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z319 71),(R (R Z4734 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5741,Z1182,Z1182⟩,(R u71 Z2012 71),(R u57 Z2947 57)⟩,⟨⟨(R Z490 u76 76),(R (R Z4876 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1387 91),Z5825,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2254 44),Z3384⟩,⟨⟨Z773,(R Z5278 u107 107),Z773,Z773⟩,⟨(R u1 Z1663 1),(R Z6899 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2505 u108 108) u128 128),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4404,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5661,Z1053,Z1053⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7588 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2832⟩,⟨⟨(R u7 Z338 7),(R (R Z4785 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),Z5766,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2056,(R u121 Z3045 121)⟩,⟨⟨Z625,(R (R Z4896 u12 12) u76 76),Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5849,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u110 Z2326 110),Z3441⟩,⟨⟨Z811,Z5336,Z811,Z811⟩,⟨Z1724,(R Z6998 u28 28),Z1724,Z1724⟩,Z2570,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4008 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R Z5382 u107 107),Z899,Z899⟩,⟨Z1763,(R Z7108 u28 28),Z1763,Z1763⟩,Z2656⟩,⟨⟨Z247,Z4573,Z247,Z247⟩,⟨Z1114,Z5691,Z1114,Z1114⟩,⟨Z1931,(R Z7756 u28 28),Z1931,Z1931⟩,Z2864⟩,⟨⟨(R u1 Z392 1),(R (R Z4841 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5788,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2081,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z680,Z5019,Z680,Z680⟩,⟨Z1582,Z6713,Z1582,Z1582⟩,Z2404,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4048 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5401,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1818,Z7171,Z1818,Z1818⟩,Z2678⟩,⟨⟨(R u7 Z304 7),Z4658,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5711,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1981 7),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z461 u12 12),(R (R Z4864 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1369 91),(R Z5809 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u44 Z2194 44),Z3352⟩,⟨⟨(R u7 Z725 7),Z5050,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6886,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2452 u107 107),Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4284,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5562,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,Z7462,Z1834,Z1834⟩,Z2761⟩,⟨⟨(R u71 Z324 71),(R (R Z4744 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z5752,Z1197,Z1197⟩,(R u71 Z2019 71),(R u121 Z2957 121)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4883 u12 12) u76 76),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1391 91),Z5832,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u44 (R Z2266 u12 12) 44),Z3390⟩,⟨⟨Z782,(R Z5284 u107 107),Z782,Z782⟩,⟨(R u65 Z1692 65),(R Z6922 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2518 57),Z3692⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4448,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1070,Z5667,Z1070,Z1070⟩,⟨Z1874,(R Z7592 u28 28),Z1874,Z1874⟩,Z2847⟩,⟨⟨(R u7 Z342 7),(R (R Z4792 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),Z5771,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2061,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z638,(R (R Z4901 u12 12) u76 76),Z638,Z638⟩,⟨Z1487,Z5855,Z1487,Z1487⟩,Z2336,Z3447⟩,⟨⟨(R u65 Z840 65),Z5360,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,(R Z7043 u28 28),Z1732,Z1732⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5386 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z7131 u28 28),Z1787,Z1787⟩,(R Z2661 u116 116)⟩,⟨⟨Z270,(R Z4594 u107 107),Z270,Z270⟩,⟨(R (R Z1127 u94 94) u118 118),Z5696,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7767 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2872⟩,⟨⟨(R u65 Z421 65),(R (R Z4847 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5795 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2100 57),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u110 Z696 110),(R Z5027 u107 107),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1588,(R Z6845 u28 28),Z1588,Z1588⟩,Z2413,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z5407,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z7295,Z1822,Z1822⟩,(R Z2691 u20 20)⟩,⟨⟨(R u7 Z309 7),Z4696,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5716,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1990 7),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z473,(R (R (R Z4868 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨(R u91 Z1375 91),(R Z5814 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2215 u171 171),Z3359⟩,⟨⟨(R u71 Z740 71),Z5056,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z6890,Z1640,Z1640⟩,(R u44 Z2461 44),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5576,Z1024,Z1024⟩,⟨(R u44 Z1838 44),Z7487,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z330 71),(R (R Z4749 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R Z5756 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2030,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z519 u27 27),(R (R Z4887 u12 12) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5838,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2310,Z3417⟩,⟨⟨Z800,Z5296,Z800,Z800⟩,⟨(R u65 Z1700 65),Z6940,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2542 121),Z3726⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4494,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1075,Z5671,Z1075,Z1075⟩,⟨Z1895,(R Z7633 u28 28),Z1895,Z1895⟩,Z2851⟩,⟨⟨(R u71 Z362 71),(R (R Z4798 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,Z5776,Z1232,Z1232⟩,Z2068,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z649,Z4948,Z649,Z649⟩,⟨(R (R Z1497 u94 94) u125 125),Z5859,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 (R u110 Z2380 110) 126),Z3471⟩,⟨⟨(R u65 Z849 65),Z5366,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,Z7067,Z1738,Z1738⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,Z5375,Z873,Z873⟩,⟨Z1752,Z7081,Z1752,Z1752⟩,Z2619⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4548,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5678 u107 107),Z1088,Z1088⟩,⟨Z1920,(R Z7691 u28 28),Z1920,Z1920⟩,Z2856⟩,⟨⟨(R u71 Z367 71),(R (R Z4828 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5781,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2073,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z654,Z5000,Z654,Z654⟩,⟨Z1557,Z5866,Z1557,Z1557⟩,(R u126 (R u110 Z2390 110) 126),Z3500⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4032 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5393,Z915,Z915⟩,⟨Z1794,Z7146,Z1794,Z1794⟩,Z2667⟩,⟨⟨Z294,Z4624,Z294,Z294⟩,⟨(R u7 Z1137 7),Z5701,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,(R Z7821 u116 116),Z1957,Z1957⟩,Z2877⟩,⟨⟨(R u65 Z430 65),(R (R Z4854 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z5800 u107 107),Z1328,Z1328⟩,(R u121 Z2128 121),Z3318⟩,⟨⟨(R u7 Z713 7),Z5038,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1597 91),(R Z6861 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2430,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z5414,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z1827 44),(R Z7359 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z316 7),Z4716,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5736,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u7 Z1997 7),(R u57 Z2941 57)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4873 u12 12) u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1384 91),Z5821,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2248 44),Z3378⟩,⟨⟨(R u71 Z749 71),Z5257,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),Z6895,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u110 Z2484 110),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4392,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5641,Z1046,Z1046⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7568 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2827⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),Z5761,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2052,(R u57 Z3029 57)⟩,⟨⟨Z615,(R (R Z4892 u12 12) u76 76),Z615,Z615⟩,⟨(R u84 Z1438 84),Z5843,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3427⟩,⟨⟨Z808,Z5310,Z808,Z808⟩,⟨Z1712,Z6976,Z1712,Z1712⟩,(R u121 Z2551 121),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3988 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z891 84),Z5379,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z7090,Z1758,Z1758⟩,Z2632⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4564,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5685,Z1103,Z1103⟩,⟨Z1924,(R (R Z7746 u28 28) u116 116),Z1924,Z1924⟩,Z2860⟩,⟨⟨Z386,(R (R Z4838 u12 12) u76 76),Z386,Z386⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5785,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2078,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5014,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u27 27),Z5870,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u110 Z2396 110),Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4042 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5398,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1815 u107 107),Z7158,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2672⟩,⟨⟨Z298,Z4642,Z298,Z298⟩,⟨(R u7 Z1145 7),Z5705,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u110 Z1968 110),Z2888⟩,⟨⟨Z446,(R (R Z4861 u12 12) u76 76),Z446,Z446⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5806 u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u44 Z2151 44),Z3323⟩,⟨⟨(R u7 Z720 7),Z5044,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z6881 u116 116),Z1614,Z1614⟩,(R Z2449 u107 107),Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4268,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z5549,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z7418,Z1831,Z1831⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R u71 Z320 71),(R (R Z4737 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,Z5745,Z1184,Z1184⟩,(R u71 Z2013 71),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z491,(R (R Z4878 u12 12) u76 76),Z491,Z491⟩,⟨(R u91 Z1388 91),Z5826,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 Z2256 44),Z3385⟩,⟨⟨Z774,(R Z5280 u107 107),Z774,Z774⟩,⟨(R u1 Z1666 1),Z6900,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2507,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4408,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R Z5663 u107 107),Z1056,Z1056⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7589 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2834⟩,⟨⟨(R u7 Z339 7),(R (R Z4788 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,Z5768,Z1222,Z1222⟩,Z2057,(R u121 Z3046 121)⟩,⟨⟨Z628,(R (R Z4897 u12 12) u76 76),Z628,Z628⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5850,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u110 Z2330 110),Z3443⟩,⟨⟨(R u1 Z814 1),Z5355,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R (R Z6999 u28 28) u116 116),Z1726,Z1726⟩,Z2576,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4010 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R Z5383 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1764,(R Z7118 u28 28),Z1764,Z1764⟩,Z2658⟩,⟨⟨Z267,Z4575,Z267,Z267⟩,⟨(R (R Z1124 u94 94) u118 118),Z5692,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1937,(R (R Z7757 u28 28) u116 116),Z1937,Z1937⟩,Z2865⟩,⟨⟨(R u1 Z398 1),(R (R Z4842 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5789 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2086 57),Z3254⟩,⟨⟨(R u110 Z685 110),(R Z5022 u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u91 Z1584 91),(R Z6738 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2407,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5402,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1819,(R Z7172 u116 116),Z1819,Z1819⟩,Z2680⟩,⟨⟨(R u7 Z305 7),Z4664,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z5712,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1984 7),Z2914⟩,⟨⟨(R Z462 u12 12),(R (R Z4865 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1372 91),(R Z5811 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u44 Z2196 44),Z3353⟩,⟨⟨(R u71 Z733 71),Z5051,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6887,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2453 u107 107),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4286,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5572,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1835 44),Z7465,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2764⟩,⟨⟨(R u71 Z325 71),(R (R Z4745 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R Z5753 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2021 71),(R u121 Z2961 121)⟩,⟨⟨(R Z515 u12 12),(R (R Z4884 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1392 91),Z5833,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u44 (R Z2267 u12 12) 44),Z3412⟩,⟨⟨(R Z783 u12 12),Z5290,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z6926,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2535 121),Z3694⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4452,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1072,Z5668,Z1072,Z1072⟩,⟨Z1879,(R Z7594 u28 28),Z1879,Z1879⟩,Z2848⟩,⟨⟨(R u7 Z343 7),(R (R Z4793 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),Z5772,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2062,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z644,(R (R Z4903 u12 12) u76 76),Z644,Z644⟩,⟨Z1490,Z5856,Z1490,Z1490⟩,Z2339,Z3449⟩,⟨⟨(R u65 Z843 65),Z5361,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z7056,Z1734,Z1734⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z5388 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R Z7132 u28 28),Z1788,Z1788⟩,(R Z2662 u116 116)⟩,⟨⟨Z271,(R Z4603 u107 107),Z271,Z271⟩,⟨(R (R Z1128 u94 94) u118 118),Z5697,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1951,(R (R Z7768 u28 28) u116 116),Z1951,Z1951⟩,Z2873⟩,⟨⟨(R u65 Z422 65),(R (R Z4848 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5796 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2102 57),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z699 u94 94),(R Z5028 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1589,(R (R Z6846 u28 28) u116 116),Z1589,Z1589⟩,Z2420,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5408,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1823 44),(R Z7297 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2692 u20 20)⟩,⟨⟨(R u7 Z310 7),Z4703,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1167 71),(R Z5718 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1992 7),(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z476,(R (R (R Z4869 u12 12) u76 76) u107 107),Z476,Z476⟩,⟨(R u91 Z1376 91),(R Z5815 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u44 Z2243 44),Z3372⟩,⟨⟨(R u71 Z742 71),Z5206,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R Z6891 u28 28),Z1649,Z1649⟩,Z2463,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z5582,Z1030,Z1030⟩,⟨Z1845,(R Z7491 u28 28),Z1845,Z1845⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z331 71),(R (R Z4750 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1208 u20 20),(R Z5757 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2038,Z3018⟩,⟨⟨(R u91 Z531 91),(R (R Z4888 u12 12) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1424 91),Z5839,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2313,Z3420⟩,⟨⟨Z804,Z5299,Z804,Z804⟩,⟨(R u65 Z1701 65),Z6943,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2544 121),Z3727⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4508,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,(R Z5673 u107 107),Z1076,Z1076⟩,⟨Z1897,(R Z7646 u28 28),Z1897,Z1897⟩,Z2852⟩,⟨⟨(R u71 Z363 71),(R (R Z4816 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5777,Z1235,Z1235⟩,Z2069,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z650,Z4950,Z650,Z650⟩,⟨(R (R Z1498 u94 94) u125 125),Z5860,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 (R u110 Z2382 110) 126),Z3472⟩,⟨⟨(R u65 Z854 65),Z5371,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z7070,Z1741,Z1741⟩,(R (R Z2610 u116 116) u122 122),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z5376,Z882,Z882⟩,⟨Z1753,(R Z7085 u28 28),Z1753,Z1753⟩,Z2620⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5679 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1921,(R Z7694 u28 28),Z1921,Z1921⟩,Z2857⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),Z5782,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2074,Z3211⟩,⟨⟨Z657,Z5001,Z657,Z657⟩,⟨Z1563,Z5867,Z1563,Z1563⟩,(R u126 (R u110 Z2391 110) 126),Z3501⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4036 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5395,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1797,Z7147,Z1797,Z1797⟩,Z2668⟩,⟨⟨Z295,Z4632,Z295,Z295⟩,⟨(R u7 Z1139 7),Z5702,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u110 Z1959 110),(R Z7825 u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2878⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5803 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R Z2131 u107 107),Z3319⟩,⟨⟨(R u7 Z714 7),Z5039,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1598 91),Z6864,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2435,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z5415,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,(R (R Z7360 u28 28) u116 116),Z1828,Z1828⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z317 7),Z4730,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5737,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2007 71),(R u57 Z2945 57)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4874 u12 12) u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1385 91),Z5822,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2250 44),Z3380⟩,⟨⟨(R u71 Z751 71),Z5264,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6896,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2489,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4396,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5649,Z1049,Z1049⟩,⟨(R Z1867 u116 116),(R Z7578 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2828⟩,⟨⟨(R u7 Z336 7),(R (R Z4781 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,Z5763,Z1217,Z1217⟩,Z2053,(R u57 Z3030 57)⟩,⟨⟨Z620,(R (R Z4894 u12 12) u76 76),Z620,Z620⟩,⟨Z1447,Z5847,Z1447,Z1447⟩,(R u110 Z2323 110),Z3428⟩,⟨⟨(R Z809 u76 76),Z5312,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1718,(R Z6982 u28 28),Z1718,Z1718⟩,Z2556,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3996 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z5380,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1759,Z7092,Z1759,Z1759⟩,Z2651⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4571,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5689,Z1105,Z1105⟩,⟨Z1925,(R (R Z7752 u28 28) u116 116),Z1925,Z1925⟩,Z2862⟩,⟨⟨Z387,(R (R Z4839 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5786,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2079,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5016,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1580 91),Z5871,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2401,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4043 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5399,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1816 u107 107),(R Z7165 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2674⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5708 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z1973 u118 118),Z2897⟩,⟨⟨Z450,(R (R Z4862 u12 12) u76 76),Z450,Z450⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5807 u107 107),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3326⟩,⟨⟨(R u7 Z722 7),Z5046,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6884,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2450 u107 107),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4272,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5554 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1832 44),(R Z7450 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2757⟩,⟨⟨(R u71 Z321 71),(R (R Z4741 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,Z5748,Z1191,Z1191⟩,(R u71 Z2016 71),(R u121 Z2955 121)⟩,⟨⟨(R Z492 u76 76),(R (R Z4881 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1389 91),Z5827,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u44 Z2259 44),Z3386⟩,⟨⟨(R Z779 u12 12),(R Z5281 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),Z6919,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2509 57),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z5665,Z1058,Z1058⟩,⟨Z1871,(R Z7590 u28 28),Z1871,Z1871⟩,Z2836⟩,⟨⟨(R u7 Z340 7),(R (R Z4789 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,Z5769,Z1223,Z1223⟩,Z2058,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z631,(R (R Z4898 u12 12) u76 76),Z631,Z631⟩,⟨Z1484,Z5852,Z1484,Z1484⟩,Z2332,Z3445⟩,⟨⟨(R u1 Z817 1),Z5356,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z7025 u116 116),Z1729,Z1729⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4012 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R Z5384 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R Z7128 u28 28),Z1765,Z1765⟩,Z2659⟩,⟨⟨Z268,Z4580,Z268,Z268⟩,⟨(R Z1125 u118 118),Z5693,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7761 u28 28) u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2866⟩,⟨⟨(R u65 Z415 65),(R (R Z4843 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5791 u107 107),Z1288,Z1288⟩,(R u57 Z2089 57),Z3255⟩,⟨⟨(R u110 Z691 110),(R Z5024 u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u91 Z1585 91),Z6741,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2408,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),Z5405,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u44 Z1820 44),(R Z7217 u28 28),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2683⟩,⟨⟨(R u7 Z306 7),Z4666,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5713,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1986 7),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R Z464 u12 12),(R (R Z4866 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u91 Z1373 91),(R Z5812 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u44 Z2198 44),Z3355⟩,⟨⟨(R u71 Z736 71),Z5053,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z6888,Z1637,Z1637⟩,Z2454,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4288,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5574,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1836 44),Z7480,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z326 71),(R (R Z4747 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5754 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u71 Z2022 71),(R u121 Z2962 121)⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z4885 u12 12) u76 76),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u91 Z1393 91),Z5834,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u44 (R Z2268 u12 12) 44),Z3413⟩,⟨⟨Z794,Z5293,Z794,Z794⟩,⟨(R u65 Z1695 65),Z6934,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2538 121),Z3696⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4473,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1073,Z5669,Z1073,Z1073⟩,⟨Z1893,(R (R Z7595 u28 28) u116 116),Z1893,Z1893⟩,Z2849⟩,⟨⟨(R u7 Z344 7),(R (R Z4796 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),Z5773,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2064,Z3071⟩,⟨⟨Z646,Z4935,Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),Z5857,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2347 u125 125),Z3469⟩,⟨⟨(R u65 Z845 65),Z5362,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z7058 u28 28),Z1735,Z1735⟩,Z2596,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R Z5389 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1789,(R Z7134 u28 28),Z1789,Z1789⟩,(R Z2663 u116 116)⟩,⟨⟨Z272,(R Z4616 u107 107),Z272,Z272⟩,⟨Z1129,Z5698,Z1129,Z1129⟩,⟨(R u110 Z1952 110),Z7798,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2874⟩,⟨⟨(R u65 Z424 65),(R (R Z4849 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5797 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 Z2117 121),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z705,Z5032,Z705,Z705⟩,⟨(R u91 Z1590 91),(R Z6847 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2423,Z3548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4192,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5410,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,Z7301,Z1824,Z1824⟩,Z2719⟩,⟨⟨(R u7 Z312 7),Z4704,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R Z5723 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1993 7),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z483,(R (R (R Z4870 u12 12) u76 76) u107 107),Z483,Z483⟩,⟨(R u91 Z1377 91),(R Z5816 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u44 Z2244 44),Z3373⟩,⟨⟨(R u71 Z745 71),Z5233,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6892,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u44 Z2472 44),Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4304,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5583,Z1032,Z1032⟩,⟨Z1848,(R Z7502 u28 28),Z1848,Z1848⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R Z4768 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R Z5758 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2044,(R u57 Z3019 57)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4889 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5840,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3422⟩,⟨⟨(R Z805 u76 76),Z5305,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1703 65),Z6951,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2547 121),Z3729⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4514,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1077,(R Z5675 u107 107),Z1077,Z1077⟩,⟨Z1905,(R Z7649 u28 28),Z1905,Z1905⟩,Z2853⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z5778,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2070,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z651,Z4969,Z651,Z651⟩,⟨(R Z1499 u125 125),Z5861,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 (R u110 Z2384 110) 126),Z3475⟩,⟨⟨(R u65 Z856 65),Z5372,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z7072 u28 28),Z1746,Z1746⟩,(R (R Z2611 u118 118) u122 122),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3976 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5377,Z884,Z884⟩,⟨Z1754,Z7087,Z1754,Z1754⟩,Z2623⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4560,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5680,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1922,(R (R Z7695 u28 28) u116 116),Z1922,Z1922⟩,Z2858⟩,⟨⟨(R u71 Z369 71),(R (R Z4831 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z5783,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2075,Z3228⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨(R Z1574 u27 27),Z5868,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R u126 (R u110 Z2393 110) 126),Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4040 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5396,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u107 107),Z7149,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2669⟩,⟨⟨Z296,Z4635,Z296,Z296⟩,⟨(R u7 Z1141 7),Z5703,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R Z7832 u116 116),Z1963,Z1963⟩,Z2884⟩,⟨⟨Z436,(R (R (R Z4859 u12 12) u76 76) u107 107),Z436,Z436⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5804 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2136,Z3321⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1603,(R Z6867 u116 116),Z1603,Z1603⟩,Z2437,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4244,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5417,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1829 44),(R Z7395 u116 116),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z318 71),Z4732,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,Z5739,Z1177,Z1177⟩,(R u71 Z2010 71),(R u57 Z2946 57)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1386 91),Z5823,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u44 Z2253 44),Z3382⟩,⟨⟨Z758,Z5273,Z758,Z758⟩,⟨Z1659,Z6898,Z1659,Z1659⟩,(R u110 Z2495 110),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4400,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5653,Z1051,Z1051⟩,⟨(R (R Z1868 u108 108) u116 116),Z7587,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2830⟩,⟨⟨(R u7 Z337 7),(R (R Z4782 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),Z5764,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2055,(R u57 Z3032 57)⟩,⟨⟨Z621,(R (R Z4895 u12 12) u76 76),Z621,Z621⟩,⟨Z1461,Z5848,Z1461,Z1461⟩,(R u110 Z2325 110),Z3430⟩,⟨⟨(R Z810 u76 76),Z5334,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1723,(R Z6996 u28 28),Z1723,Z1723⟩,Z2560,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4004 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),Z5381,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1760,(R Z7097 u28 28),Z1760,Z1760⟩,Z2655⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4572,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5690,Z1108,Z1108⟩,⟨Z1928,(R Z7753 u28 28),Z1928,Z1928⟩,Z2863⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5787,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2080,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z679,Z5017,Z679,Z679⟩,⟨Z1581,Z5872,Z1581,Z1581⟩,Z2402,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4044 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5400,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1817 u107 107),Z7166,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2677⟩,⟨⟨(R u7 Z303 7),Z4655,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),Z5710,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1977,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z459,(R (R Z4863 u12 12) u76 76),Z459,Z459⟩,⟨(R u91 Z1368 91),(R Z5808 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R Z2186 u108 108) u122 122),Z3351⟩,⟨⟨(R u7 Z723 7),Z5049,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6885,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2451,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5555 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1833 44),(R (R Z7451 u28 28) u116 116),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2758⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5750,Z1196,Z1196⟩,(R u71 Z2018 71),(R u121 Z2956 121)⟩,⟨⟨Z493,(R (R Z4882 u12 12) u76 76),Z493,Z493⟩,⟨(R u91 Z1390 91),Z5830,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 (R Z2264 u12 12) 44),Z3388⟩,⟨⟨(R Z780 u12 12),(R Z5283 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2512 57),Z3691⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨Z1064,Z5666,Z1064,Z1064⟩,⟨Z1873,(R Z7591 u28 28),Z1873,Z1873⟩,Z2838⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5770,Z1224,Z1224⟩,Z2059,(R u121 Z3055 121)⟩,⟨⟨Z635,(R (R Z4899 u12 12) u76 76),Z635,Z635⟩,⟨Z1485,Z5854,Z1485,Z1485⟩,Z2334,Z3446⟩,⟨⟨(R u1 Z823 1),Z5359,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1731,(R Z7034 u116 116),Z1731,Z1731⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z5385 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,(R Z7130 u28 28),Z1773,Z1773⟩,(R Z2660 u116 116)⟩,⟨⟨Z269,Z4582,Z269,Z269⟩,⟨(R (R Z1126 u94 94) u118 118),Z5695,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7766 u28 28) u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2869⟩,⟨⟨(R u65 Z418 65),(R (R Z4844 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R Z5794 u107 107),Z1296,Z1296⟩,(R u57 Z2095 57),Z3257⟩,⟨⟨(R u110 Z693 110),(R Z5025 u107 107),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u91 Z1586 91),(R Z6808 u28 28),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2411,Z3545⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨(R u84 Z997 84),Z5406,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,(R (R Z7255 u28 28) u116 116),Z1821,Z1821⟩,(R Z2689 u20 20)⟩,⟨⟨(R u7 Z308 7),Z4692,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z5715,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1987 7),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z472,(R (R Z4867 u12 12) u76 76),Z472,Z472⟩,⟨(R u91 Z1374 91),(R Z5813 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2207,Z3357⟩,⟨⟨(R u71 Z739 71),Z5054,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z6889,Z1638,Z1638⟩,(R u44 Z2459 44),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5575,Z1023,Z1023⟩,⟨Z1837,(R Z7486 u116 116),Z1837,Z1837⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z329 71),(R (R Z4748 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1206,(R Z5755 u107 107),Z1206,Z1206⟩,(R u71 Z2023 71),(R u121 Z2963 121)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4886 u12 12) u76 76),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1421 91),Z5837,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2295,Z3415⟩,⟨⟨Z799,Z5294,Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z6936 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2541 121),Z3725⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4474,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1074,Z5670,Z1074,Z1074⟩,⟨Z1894,(R Z7596 u28 28),Z1894,Z1894⟩,Z2850⟩,⟨⟨(R u71 Z361 71),(R (R Z4797 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5775,Z1228,Z1228⟩,Z2067,(R u44 Z3079 44)⟩,⟨⟨Z647,Z4946,Z647,Z647⟩,⟨(R (R Z1496 u94 94) u125 125),Z5858,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 (R u110 Z2377 110) 126),Z3470⟩,⟨⟨(R u65 Z847 65),Z5363,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,Z7062,Z1736,Z1736⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4024 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5390,Z908,Z908⟩,⟨Z1790,(R (R Z7135 u28 28) u116 116),Z1790,Z1790⟩,(R Z2664 u116 116)⟩,⟨⟨Z287,(R Z4617 u107 107),Z287,Z287⟩,⟨(R u7 Z1132 7),Z5699,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R Z7801 u116 116),Z1954,Z1954⟩,Z2875⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5798 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2119 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z707 7),Z5036,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1591 91),Z6856,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2425,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5412,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,(R Z7322 u28 28),Z1825,Z1825⟩,Z2731⟩,⟨⟨(R u7 Z314 7),Z4708,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z5725,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1995 7),(R u57 Z2939 57)⟩,⟨⟨Z485,(R (R (R Z4871 u12 12) u76 76) u107 107),Z485,Z485⟩,⟨(R u91 Z1378 91),Z5817,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u44 Z2245 44),Z3375⟩,⟨⟨(R u71 Z746 71),Z5253,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6893,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,Z5586,Z1038,Z1038⟩,⟨Z1851,(R Z7528 u28 28),Z1851,Z1851⟩,Z2825⟩,⟨⟨(R u71 Z333 71),(R (R Z4773 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,(R Z5759 u107 107),Z1212,Z1212⟩,Z2047,(R u57 Z3020 57)⟩,⟨⟨Z599,(R (R Z4890 u12 12) u76 76),Z599,Z599⟩,⟨(R u84 Z1431 84),Z5841,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3424⟩,⟨⟨(R Z806 u76 76),Z5308,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2548 121),Z3732⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4516,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,(R Z5676 u107 107),Z1079,Z1079⟩,⟨Z1914,(R (R Z7650 u28 28) u116 116),Z1914,Z1914⟩,Z2854⟩,⟨⟨(R u71 Z365 71),(R (R Z4819 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z5779,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2071,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z652,Z4975,Z652,Z652⟩,⟨Z1553,Z5862,Z1553,Z1553⟩,(R u126 (R u110 Z2386 110) 126),Z3489⟩,⟨⟨Z864,(R Z5373 u107 107),Z864,Z864⟩,⟨Z1749,Z7076,Z1749,Z1749⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27261 ok27261)
