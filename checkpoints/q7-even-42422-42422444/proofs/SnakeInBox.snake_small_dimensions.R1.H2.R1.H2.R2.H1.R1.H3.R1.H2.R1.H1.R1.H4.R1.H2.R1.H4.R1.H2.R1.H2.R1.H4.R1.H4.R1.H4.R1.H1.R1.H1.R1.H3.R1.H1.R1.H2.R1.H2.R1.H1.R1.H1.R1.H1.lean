import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 6272631657866327261206) (lf 90117)) (node (lf 14966579355) (lf 10201366552) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 9150503893848021368884) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 128657893703776) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 106507) (lf 1080949681536499740) (lf 93469226123296) (lf 106507)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174300739) (lf 8634031089679745056822) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023603) (lf 10738376736) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 918844280247222279) (lf 891813892698193962) (lf 1204243)) (node (lf 11745452199) (lf 8043591158634331406380) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 9372062984415078187066) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293449) (lf 108860778528776) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349911) (lf 94568200896536) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 139649520484396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 139651399532616) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 6493929535256949604372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3408249) (lf 104463671476246) (lf 1597575)) (node (lf 87046201075363972919787536) (lf 1143997876692353048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530236715075) (lf 136351522422836) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856897071) (lf 139654620758136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112710479126669) (lf 94564711235595) (lf 7674737335355692335136) (lf 112710479126669)) (node (lf 1400875) (lf 8486403079600620503068) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 9150566945342316298294) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114800375) (lf 7453115184498247565320) (lf 17114800375) (lf 17114800375))) (node (node (lf 29139004465171) (lf 14228185172) (lf 107763951239216) (lf 29139004465171)) (node (lf 16174686381) (lf 8633895976193365557292) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 14630469696) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227927) (lf 5682272791614206427148) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 6863008534118911098904) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 1144008871808630828) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 8855491107652069310536) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 7010483405318030360596) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7305649328194964455450) (lf 4630814725)) (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 9371999930721760002100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773485263) (lf 1117015860944076896) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302667) (lf 1144013269854748683) (lf 96768029491236) (lf 1302667)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 954865381221597242) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826438225983) (lf 7453178234893030866952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670533) (lf 1035951068658057312) (lf 909835988728627270) (lf 117108525670533)) (node (lf 12550824099) (lf 1080958476085624876) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1117015860944044096) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 7231844329804901122060) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 9150422813661565763608) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1532077) (lf 9150404814656219037748) (lf 1532077) (lf 1532077)) (node (lf 15504007331) (lf 9150639015030982262860) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7231889370199221420052) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 837753102903230488) (lf 108861986488346) (lf 581639)) (node (lf 10773348927598900822020) (lf 9371756723147742019612) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 12214337590) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194321) (lf 9372063008604333998182) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473609) (lf 1116994971229945914) (lf 7305703377987562766374) (lf 3288473609)) (node (lf 11879686285) (lf 1035913683048103964) (lf 11879686285) (lf 11879686285)) (node (lf 14966989007) (lf 8043735281518988918842) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 93467615510536) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 6715317487938654404632) (lf 108864805060676) (lf 100615985504407)) (node (lf 30239992635415) (lf 9371864818334892130348) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 8633995070778330677320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457325) (lf 96766418878476) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 8855337958876459368472) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866543) (lf 7822320306140008218676) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577781959) (lf 1144030862041186388) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 108861583835156) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 7305649325995941199894) (lf 548875)) (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644359235) (lf 954862083760619572) (lf 6644359235) (lf 6644359235)) (node (lf 131407411962027) (lf 15435874404) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155211) (lf 810742499986800684) (lf 8781442900588476366880) (lf 1155211)) (node (lf 11879637129) (lf 10469507100) (lf 11879637129) (lf 11879637129)) (node (lf 113813212455107) (lf 119858981978166) (lf 113813212455107) (lf 113813212455107)) (node (lf 135255098540210) (lf 11812118576) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812127763) (lf 13422362631) (lf 104465013653546) (lf 1812127763)) (node (lf 16040452263) (lf 8633886968994110799916) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 981894675969933376) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 130851011411976) (lf 3244301) (lf 3244301))) (node (node (lf 6789122479188201341064) (lf 8855211858086892765208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 8634058105779951190060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862815) (lf 8634058121173113978952) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506491) (lf 8781325800401094754324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3506553) (lf 8191246163922941165590) (lf 1335443)) (node (lf 123705863938201) (lf 9150638986443679940632) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505183301) (lf 8855419039062914973748) (lf 55530505183301) (lf 55530505183301)) (node (lf 110620845065368920025317422) (lf 9150593986731289870426) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 1116987274916986924) (lf 114359947362336) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 112160655638556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 1035927976699265078) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783927) (lf 5903624711100845686792) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801155093) (lf 14630838362) (lf 114361021104176) (lf 46732801155093)) (node (lf 1466419) (lf 7379535393577343860780) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 15704342592) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162395) (lf 7305586270103599759372) (lf 3162395) (lf 3162395))) (node (node (lf 120409073868947) (lf 100065759117336) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 9371999926323713490988) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101313184) (lf 8486457149184428113996) (lf 15101313184) (lf 15101313184)) (node (lf 3227975) (lf 87970862596116) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 6494019610548032061466) (lf 13221568645)) (node (lf 12013854883) (lf 810733699129049116) (lf 12013854883) (lf 12013854883)) (node (lf 954875284611965060) (lf 837769590544482358) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9372026984762366017742) (lf 9150639026026098540640) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433735) (lf 1008906381149601846) (lf 12349374500) (lf 1433735)) (node (lf 26941055082509) (lf 126454307012636) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1116994970222854202) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884026638398) (lf 7453205256490795139080) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822122132367603810436) (lf 128651921014884) (lf 1071965575314260038) (lf 7822122132367603810436)) (node (lf 1387172460461703204) (lf 109962706092076) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1531287650685304900) (lf 136347495727168) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3162407) (lf 8191075021639542636556) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 981868287690801176) (lf 88521223397525) (lf 88521223397525)) (node (lf 1417373) (lf 8855274923874838855732) (lf 1417373) (lf 1417373)) (node (lf 1603345245797105732) (lf 14227898452) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3490133) (lf 7453277320681902964756) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 83569594793995) (lf 130852219371546) (lf 1630343)) (node (lf 12148056197) (lf 7527091322972686172188) (lf 12148056197) (lf 12148056197)) (node (lf 1477224663142154308) (lf 1116992771199598646) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507124760752) (lf 765686711295754248) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 112159514787904) (lf 104464745218086) (lf 5436219409)) (node (lf 3288719403) (lf 8634112140179386712092) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 123157785346106) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 7453277314084833198088) (lf 3293443) (lf 3293443))) (node (node (lf 819738705199775878) (lf 85772107743256) (lf 111063962566726) (lf 819738705199775878)) (node (lf 11437512784544503578646) (lf 8486457131592242069548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 8043735289215570313288) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 7231979437793722482700) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 9150503878454858579992) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 900818888232075316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1974503) (lf 9371981933915436531796) (lf 1974503) (lf 1974503)) (node (lf 3391845) (lf 122055723565076) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7305676347593705472022) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 1008889886126374936) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 9150539922645040398388) (lf 15235326147) (lf 15235326147)) (node (lf 130857656139946) (lf 17046683748) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1155085) (lf 94567328645164) (lf 7231979448788838760480) (lf 1155085)) (node (lf 12416589989) (lf 1116978477548437532) (lf 12416589989) (lf 12416589989)) (node (lf 129206375243971) (lf 128655075131446) (lf 129206375243971) (lf 129206375243971)) (node (lf 958517) (lf 14899126366) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 109960223293512) (lf 108863060230186) (lf 14161191059)) (node (lf 62126769446959) (lf 6863008545114027376684) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 1117002666804314176) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635278472) (lf 98966247473176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 1008900881242652716) (lf 12416639129) (lf 12416639129)) (node (lf 1008928926708908190) (lf 9150593976835685220424) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 7010456383720266088468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3375485) (lf 130851950936086) (lf 1089541)) (node (lf 1008894837821505688) (lf 774704902110019612) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926090784102505085681668) (lf 1035926877187637300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507192090831) (lf 1144034160576069722) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980775231620) (lf 900818890580885556) (lf 7231871364596804927524) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 9150503880653881835548) (lf 129204361715875) (lf 129204361715875)) (node (lf 1495237412451287052) (lf 1144014369366769718) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 206716307161204) (lf 81372987424776) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 99516071190675) (lf 15435874315) (lf 891817192172601406) (lf 99516071190675)) (node (lf 3557187603) (lf 9150422824656682041388) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1008926169741606976) (lf 1728595) (lf 1728595)) (node (lf 3293467) (lf 828747003226963980) (lf 3293467) (lf 3293467))) (node (node (lf 8043618171440365453450) (lf 8486322012608304431128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325099) (lf 7379517383576880857140) (lf 12819325099) (lf 12819325099)) (node (lf 1859683) (lf 9150566957436944203852) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 6272640663966070390804) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 112159246352395) (lf 891813891624452122) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 98966515908636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8043618185729653817398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9372026984762097385646) (lf 1144040757645852772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695919) (lf 1144014369366392843) (lf 107763145932836) (lf 1695919)) (node (lf 1351106279510409228) (lf 139648446742556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 8043681238323460374586) (lf 5302214727) (lf 5302214727)) (node (lf 140203773386943) (lf 6493992579054663139336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7822230220957885309060) (lf 139646433263627) (lf 15973417070) (lf 7822230220957885309060)) (node (lf 12416622771) (lf 8486403088396713525292) (lf 12416622771) (lf 12416622771)) (node (lf 117112149942421) (lf 1117021358502264896) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309863) (lf 91268860657676) (lf 3309863) (lf 3309863))) (node (node (lf 10537361557) (lf 1116976278525181976) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244527) (lf 918833285130879028) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 139652204838996) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 891813891221798932) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9739988966106397196292) (lf 1116976279800709144) (lf 90170691190816) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 819740900799725596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 900819987743703094) (lf 13490512009) (lf 13490512009)) (node (lf 974931) (lf 792710508083281932) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 119852807749639) (lf 108862791794726) (lf 14026940557)) (node (lf 3154468903) (lf 9150666010240467468316) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 8855419042361449857082) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 909828288926007304) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 8855139800492854706200) (lf 122059079008326) (lf 18143619768341)) (node (lf 105015642841255) (lf 9371900847131911159852) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244826) (lf 8855392028460266979400) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391797) (lf 7674737324360576057356) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 954846690597830680) (lf 6375596055) (lf 6375596055)) (node (lf 1144019320927797406) (lf 9150485879449511854132) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16712081609) (lf 9372062998708729348180) (lf 16712081609) (lf 16712081609)) (node (lf 3539301) (lf 7305604289999667413014) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 882806692101259286) (lf 1335429)) (node (lf 53330676293649) (lf 1035911484024848408) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 12080414772) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 136355146301546) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 7674728328156437577760) (lf 80999653353768227677749252)) (node (lf 1515697) (lf 109961632350236) (lf 1515697) (lf 1515697)) (node (lf 129207314768067) (lf 8265123229802647207990) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147447) (lf 6051162634893771505672) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12349472816) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 100067101294636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 116554944118848) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326223) (lf 7305577262904345001996) (lf 3326223) (lf 3326223))) (node (node (lf 50031738740763) (lf 8633886957998994522136) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 9371954890327439704108) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1117002666804543560) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 6125039689778361270292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 7010483408616565243930) (lf 4630585349)) (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 8634112153373526245428) (lf 112713432342661) (lf 112713432342661)) (node (lf 140203907735727) (lf 9372063002007264231514) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187975) (lf 1080962874132037643) (lf 93469494558756) (lf 1187975)) (node (lf 8633859947400709554314) (lf 8486457122796149047324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 9150639002936354357302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130745) (lf 82472499068936) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525703317) (lf 16643981323) (lf 891820490707484740) (lf 117108525703317)) (node (lf 12148170899) (lf 981879282807078956) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1117012562409111616) (lf 14698586323) (lf 14698586323)) (node (lf 3522845) (lf 84671790792716) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 837753097870065688) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 819754094939258932) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1053954470105088076) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 7453232284685629177876) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 7305793443383040573466) (lf 1105927)) (node (lf 55528894341157) (lf 8486313007608072929308) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 8855274924974350483510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 202317723713616) (lf 1144046255204073572) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 2214731789) (lf 12482723851) (lf 114360215797796) (lf 2214731789)) (node (lf 11611234469) (lf 8855419025868775440412) (lf 11611234469) (lf 11611234469)) (node (lf 7449731143) (lf 8855337977568157040698) (lf 7449731143) (lf 7449731143)) (node (lf 140203706269886) (lf 6494001586253917896712) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10256524826167014998022) (lf 1117024658043895920) (lf 111063425695806) (lf 10256524826167014998022)) (node (lf 12416622741) (lf 112161729380396) (lf 12416622741) (lf 12416622741)) (node (lf 117112082825364) (lf 112163608428616) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244331) (lf 93467883945996) (lf 3244331) (lf 3244331))) (node (node (lf 10805813389) (lf 109961363914776) (lf 10805813389) (lf 10805813389)) (node (lf 69823216705591) (lf 1035926877187342388) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911075) (lf 1035944469373681748) (lf 16040911075) (lf 16040911075)) (node (lf 3342687) (lf 104463537258516) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10268844169) (lf 900805696441352220) (lf 8191102054232423186464) (lf 10268844169)) (node (lf 12282290339) (lf 9371765730346996776988) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 9150503894947532996662) (lf 14027399305) (lf 14027399305)) (node (lf 679987) (lf 10335723546) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 126452897726528) (lf 122056931524646) (lf 11879587985)) (node (lf 7449468967) (lf 810742495222071340) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 9150620990736868098106) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 1071957875511640072) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 774702703086764056) (lf 122059347443786) (lf 88520954929301)) (node (lf 135802505322663) (lf 126455380754476) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701915) (lf 13422592072) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 122055186694156) (lf 3359031) (lf 3359031))) (node (node (lf 12819112095) (lf 9150539907251877609496) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 8265060178308352278580) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355549855944) (lf 131956025983066) (lf 136355549855944) (lf 136355549855944)) (node (lf 3359083) (lf 7010483406417541988374) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 6493992586751244533782) (lf 155653)) (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 9371864822732938641460) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 131956428636256) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 221195) (lf 1116978477548142599) (lf 7305703374689027883040) (lf 221195)) (node (lf 12416508069) (lf 9371783744745506291740) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 8855392018564662329398) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 891802894025146404) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 918844280247222283) (lf 12349423658) (lf 1543675923)) (node (lf 12819226795) (lf 8264952087519248678956) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 918844280247222336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 111059801817096) (lf 3326217) (lf 3326217))) (node (node (lf 88520954912905) (lf 8264916047727113371672) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 8265123224305089069100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 8265123239698251857992) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391803) (lf 828744804740546580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3424633) (lf 107762206408726) (lf 1204363)) (node (lf 123705863954589) (lf 8634112137980363456536) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150531) (lf 139650057355316) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826438324327) (lf 1008926170010091610) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552868493) (lf 1053936879865249836) (lf 108862389141536) (lf 112711552868493)) (node (lf 58827831877675) (lf 8633977032190565351452) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 8486511180285328752694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 7674476113383164837896) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 1080980467862077524) (lf 7453376415266868084784) (lf 46732801122323)) (node (lf 132503030833297) (lf 8855256905078282829868) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 15033172032) (lf 132506252353681) (lf 132506252353681)) (node (lf 3277079) (lf 6051207673089068548108) (lf 3277079) (lf 3277079))) (node (node (lf 120409073885339) (lf 819738699360550936) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 8634112148975479734316) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556703776) (lf 9150639012831959007304) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195205) (lf 7231844334202947633172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 90170288537626) (lf 9463472261)) (node (lf 12013838499) (lf 8633850931400998748188) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 9150666023434607001652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140203773485231) (lf 9150621011627589025888) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433739) (lf 100064618348598) (lf 855785095276511268) (lf 1433739)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 12482773050) (lf 112713499443340) (lf 112713499443340)) (node (lf 1720444884563640414) (lf 84671522357256) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117110136348821) (lf 1117015861950873696) (lf 936857586492899398) (lf 117110136348821)) (node (lf 12550824083) (lf 1116987273641459756) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 126450683117632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178789) (lf 7305631306099873546252) (lf 3178789) (lf 3178789))) (node (node (lf 1279039888305635340) (lf 9371783742546483036184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1532061) (lf 9371765743541136310324) (lf 1532061) (lf 1532061)) (node (lf 15772442819) (lf 9150666036628746534988) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 93468420816916) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122439) (lf 900803497418096664) (lf 7674755346455666966554) (lf 1122439)) (node (lf 11611185315) (lf 6863008536317934354460) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 981884780365217846) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194289) (lf 9150666053121420951658) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957257) (lf 1116994970222805003) (lf 96768163708966) (lf 5435957257)) (node (lf 11611185293) (lf 1053928081826021404) (lf 11611185293) (lf 11611185293)) (node (lf 16040730831) (lf 9150539925943575281722) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 828759097586614280) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 702645109048705048) (lf 114362363281476) (lf 100615985488019)) (node (lf 34638307581975) (lf 116559775957036) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 8855355999663247949896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522861) (lf 882806691430170636) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 9150485864056349065240) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866527) (lf 109963242962996) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 8634112170965712289876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 111060607123476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 90170020102166) (lf 286739)) (node (lf 1318945) (lf 981868288362102808) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 8486457135990288580660) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 15704342628) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269899) (lf 810742494416699403) (lf 882806692772347936) (lf 1269899)) (node (lf 1450151) (lf 981870486714056732) (lf 1450151) (lf 1450151)) (node (lf 120410416455883) (lf 123157516910646) (lf 120410416455883) (lf 120410416455883)) (node (lf 991349) (lf 1507445) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 13422878792) (lf 8781505956480817807402) (lf 10134659219)) (node (lf 16040583343) (lf 8855247897879028072492) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 109957874253888) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 720660063086346376) (lf 9150359763266782461976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639157) (lf 8855419034664868462636) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612367) (lf 8855419050058031251528) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522875) (lf 6125012668180596998164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3539321) (lf 111060741341206) (lf 1597587)) (node (lf 123705863938193) (lf 9150666008041444212760) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 9150566944242804670516) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361578709332299202606) (lf 1035947767908565082) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7526974222789667537028) (lf 1144008871808172043) (lf 122056528871456) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 918820092602056732) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 1053942375477182518) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 6493920521460625080328) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 15033491552) (lf 122057602613296) (lf 46732801187861)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 16107044928) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195163) (lf 82472767504396) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 8043600154838469885976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814563866) (lf 9150666019036560490540) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709957996704) (lf 8634031101774372962380) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293511) (lf 8781370836397368541204) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 7305676349792728727578) (lf 10000375941)) (node (lf 15235080355) (lf 7379508363183486566428) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 7379535399074901999670) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017710) (lf 9150666047623862812768) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 7231979450987862016036) (lf 1695879)) (node (lf 1351106279510458404) (lf 128653330300956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 7527172404258653405242) (lf 5436465223) (lf 5436465223)) (node (lf 140204310388959) (lf 87970057289736) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7822230220957885309074) (lf 131948912345099) (lf 13557497930) (lf 7822230220957885309074)) (node (lf 1387172460461703188) (lf 8043681230626878980140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1531287650685304852) (lf 139646433263680) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3211559) (lf 7010501415318493364236) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 1008889885857677336) (lf 88521223397517) (lf 88521223397517)) (node (lf 102266662387868) (lf 9150422829054728552500) (lf 102266662387868) (lf 102266662387868)) (node (lf 1603345245797105700) (lf 128657088397396) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3539285) (lf 96766955749396) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 7010501426313609642016) (lf 1122313)) (node (lf 810742502000967812) (lf 7822239228152575868956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455614661) (lf 1144014369366474806) (lf 114912455614661) (lf 114912455614661)) (node (lf 974965) (lf 792708309060026376) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 116557292929088) (lf 107763280150566) (lf 9731940489)) (node (lf 3288719399) (lf 9150620974244193681436) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 136351925076026) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 96766150443016) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809030) (lf 702645111464624152) (lf 8191264204709729747014) (lf 819742003801809030)) (node (lf 105015777091763) (lf 8634031084182186917932) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 954873078876897352) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 7305766414088694906892) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (node (lf 1144019321196298414) (lf 8486403092794760036404) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16711999689) (lf 9150639019429028773972) (lf 16711999689) (lf 16711999689)) (node (lf 3424613) (lf 130851816718356) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 93468555034646) (lf 1106053)) (node (lf 35736342732817) (lf 8486511163792654336024) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624729795) (lf 9371900851529957670964) (lf 13624729795) (lf 13624729795)) (node (lf 130857655943338) (lf 128658296356966) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 42334217707533) (lf 900814492534374444) (lf 7305766425083811184672) (lf 42334217707533)) (node (lf 1450149) (lf 1144000075715313692) (lf 1450149) (lf 1450149)) (node (lf 129207314784459) (lf 131953610063926) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 122057199960106) (lf 10403111059)) (node (lf 62126769446957) (lf 7379517379178834346028) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579145) (lf 112156897542208) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635262088) (lf 8043591147639215128600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622839) (lf 8486511174787770613804) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479582) (lf 1035937872303915080) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3375425) (lf 7231817312605183361044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3391869) (lf 6125039693076896153626) (lf 872488965)) (node (lf 1008894837821505680) (lf 7379472334386467536924) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853827) (lf 1053941275965554740) (lf 117111478853827) (lf 117111478853827)) (node (lf 132507192090799) (lf 9150621008329054142554) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385055) (lf 12080701492) (lf 91270471270436) (lf 385055)) (node (lf 129205167055019) (lf 9371864809538799108124) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920055308) (lf 8855473083357955145782) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 206716307161204) (lf 5903633718300100444168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108257235091) (lf 15704580202) (lf 12752191550) (lf 117108257235091)) (node (lf 3959873587) (lf 900814488306450476) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 119853479051328) (lf 6107603027) (lf 6107603027)) (node (lf 3375389) (lf 7010456379322219577356) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539877081226) (lf 8855256894083166552088) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325083) (lf 7822239241346715402292) (lf 12819325083) (lf 12819325083)) (node (lf 6913040483) (lf 1008918473428697164) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 6494001592850987663380) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 1105931) (lf 12349292570) (lf 13221666949)) (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 8264979114614571089974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9372022478413690945710) (lf 1117021358502264932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574581133446) (lf 102263910039610) (lf 8191237164420267802660) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 8265123215508996046876) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 900822186766958650) (lf 6375989323) (lf 6375989323)) (node (lf 140204243271902) (lf 7231862342004387381256) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 30238247673875) (lf 1117019160485757030) (lf 107764890763326) (lf 30238247673875)) (node (lf 12148170917) (lf 8855337969871575646252) (lf 12148170917) (lf 12148170917)) (node (lf 14295908548) (lf 1117024657037197376) (lf 14295908548) (lf 14295908548)) (node (lf 3326247) (lf 7010528436916257636364) (lf 3326247) (lf 3326247))) (node (node (lf 10537361549) (lf 1143997876692058136) (lf 10537361549) (lf 10537361549)) (node (lf 69823350956091) (lf 12080119860) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 8855419056655101018196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 936849887495585812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 774704906874748956) (lf 8191093047033168429088) (lf 9740205138888510980100)) (node (lf 10847144907794593103878) (lf 8633895967397272535068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 8486403093894271664182) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 792714906129793044) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 119856096297024) (lf 8781541983078813581350) (lf 10805715081)) (node (lf 4228243499) (lf 9372026939125384740892) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 9150566947541339553850) (lf 62127843434573) (lf 62127843434573)) (node (lf 3514795) (lf 936849886690279432) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 9150287705672744402968) (lf 130855172161606) (lf 13745439023113)) (node (lf 105015642841239) (lf 119858310889516) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489179290) (lf 9150539933640156676168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424565) (lf 108861046964236) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 8486457120597125791768) (lf 6375858207) (lf 6375858207)) (node (lf 9371806279240076607646) (lf 9371846808334429126708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2040049) (lf 123159932829786) (lf 2040049) (lf 2040049)) (node (lf 3359079) (lf 84672461881366) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 891813891356016662) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 1053925882802765848) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 126455917625396) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 139653681234026) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 107762877497376) (lf 81000833945388945089052676)) (node (lf 1450121) (lf 8043681221830785957916) (lf 1450121) (lf 1450121)) (node (lf 8043708269824413548682) (lf 981884781036519478) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800679) (lf 6272523563778688778248) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1144024265575612488) (lf 7305766433879904206896) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 8043600165833586163756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178579089) (lf 1035944469373550656) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195157) (lf 7453151215494289850380) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 8855247886883911794712) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 1035922479141126188) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332689952801) (lf 8634112164368642523208) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506497) (lf 6272613642368306118676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 7231844337501482516506) (lf 1409392645)) (node (lf 2617548835) (lf 8043555121041219354652) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 9150620987438333214772) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773485287) (lf 1035951066443448416) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302673) (lf 1116991672695062580) (lf 7010555471708161441828) (lf 1302673)) (node (lf 8633913991695816810634) (lf 8634031075386093895708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 9150666024534118629430) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712122552) (lf 5903651732698609958920) (lf 16712122552) (lf 16712122552))) (node (node (lf 99516071190661) (lf 16644137080) (lf 936856486981271620) (lf 99516071190661)) (node (lf 12550856883) (lf 1008900880973955116) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 123152013983808) (lf 14295916739) (lf 14295916739)) (node (lf 3178785) (lf 6272613637970259607564) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 7379535382582227583000) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 8486322028001467220020) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 1117004865827799116) (lf 6913024067) (lf 6913024067)) (node (lf 3490125) (lf 91269397528596) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 107762474844186) (lf 73735)) (node (lf 55528894275589) (lf 8633886960198017777692) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177416278150) (lf 9150422830154240180278) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317723713584) (lf 1144050653250650212) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288473613) (lf 1008908580172857402) (lf 122056797306916) (lf 3288473613)) (node (lf 11611234445) (lf 9150566931048665137180) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 9150485882748046737466) (lf 7449862223) (lf 7449862223)) (node (lf 1148553160883421374) (lf 828753600028393480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10256632915856673923078) (lf 1117024658312331376) (lf 114361960628286) (lf 10256632915856673923078)) (node (lf 12148056213) (lf 8486421102795223040044) (lf 12148056213) (lf 12148056213)) (node (lf 14295793812) (lf 8043699260418551283784) (lf 14295793812) (lf 14295793812)) (node (lf 3309867) (lf 7010555458514021908492) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 8043681219631762702360) (lf 10537312397) (lf 10537312397)) (node (lf 96114251522628260181950494) (lf 1116991671687970868) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16577847527) (lf 1053958868151599188) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 7453367392674450538516) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490069641) (lf 10470088732) (lf 6494019613846566944800) (lf 13490069641)) (node (lf 15503515811) (lf 837755296893321244) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 116560447045686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13651122103079349665842) (lf 792721503199559712) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 128652189450304) (lf 130853024677926) (lf 14027071633)) (node (lf 11879702699) (lf 7379508371979579588652) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 9371981919621785370682) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 7231979435594699227144) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 7379472332187444281368) (lf 122059750096976) (lf 84122774184073)) (node (lf 135802505322647) (lf 128654404042796) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 126457259802696) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408183) (lf 5682272796012252938260) (lf 3408183) (lf 3408183))) (node (node (lf 14966595743) (lf 9371900836136794882072) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 918833286741590068) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 136354072559706) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 7231844335302459260950) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 828752501456273430) (lf 286725)) (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 116560312827956) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 136354475212896) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 352267) (lf 1116978478555529244) (lf 7453277327278972731424) (lf 352267)) (node (lf 11208532105) (lf 900805692213428252) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 9150539923744552026166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 891806192560029738) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 954873077803057159) (lf 7231979454286396899370) (lf 1812111379)) (node (lf 16040452267) (lf 810742497637990444) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298487312) (lf 954873077803057216) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178765) (lf 114358336749576) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349909) (lf 774702705502683160) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076626847213796245654) (lf 981879283478380588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 981894676641169480) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 7453160227091591118868) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3449251) (lf 7674737329858134196246) (lf 1335435)) (node (lf 123705863954585) (lf 9150620972045170425880) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042021443) (lf 981883681524891700) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438291535) (lf 8486511200076538052698) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1080958476085461003) (lf 8191246169420499304480) (lf 112711552835717)) (node (lf 58827831861283) (lf 8855337961075482624028) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 8634085132875273601078) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 76974940848136) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 1117009264881107028) (lf 108863462883376) (lf 29139004497941)) (node (lf 16174686353) (lf 9150404810258172526636) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 819264) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 7379517368183718068248) (lf 120407194820755) (lf 120407194820755)) (node (lf 32439015923739) (lf 9150620983040286703660) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 9150666034429723279432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 7305631310497920057364) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 7305658335394219212826) (lf 10000343173)) (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 9372026952319524274228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140203773452495) (lf 9371981940512506298464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695883) (lf 900819990092513334) (lf 882806693040783396) (lf 1695883)) (node (lf 26941055131661) (lf 123155772080156) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968211596) (lf 102261292793914) (lf 114362968211596) (lf 114362968211596)) (node (lf 1720444884563640382) (lf 6493974564656153624584) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136283269) (lf 1117015862219309152) (lf 13289062470) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 7527172396562072010796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 128649974808640) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 7453205258689818394636) (lf 3195173) (lf 3195173))) (node (node (lf 1279038238836817932) (lf 954846689523925016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1482925) (lf 7379535397975390371892) (lf 1482925) (lf 1482925)) (node (lf 15772442787) (lf 9372062994310682837068) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 828759098391920660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 10201653272) (lf 114359544709146) (lf 1237127)) (node (lf 12148056227) (lf 819740898383806492) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453641) (lf 100062269538358) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507191877809) (lf 9372063010803357253738) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 891813892429758502) (lf 3288604689)) (node (lf 792728653582860428) (lf 1116978477548732444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 9371900854828492554298) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 7010555456314998652936) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 7379400274593406222360) (lf 122058944790596) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 8043735273822407524396) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 9150503904843137646664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 891813890684928012) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 7822338305145354944536) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833775) (lf 8043681235024925491252) (lf 140200551833775) (lf 140200551833775)) (node (lf 16712081639) (lf 8855473099850629562452) (lf 16712081639) (lf 16712081639)) (node (lf 3539297) (lf 8781559987581718446100) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 91269531746326) (lf 548883)) (node (lf 53330676293663) (lf 8855419023669752184856) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 8634031088580233429044) (lf 13624713411) (lf 13624713411)) (node (lf 129207851638955) (lf 16107044964) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1400971) (lf 819749699241558060) (lf 891813892027105312) (lf 1400971)) (node (lf 1515687) (lf 85768618377244) (lf 1515687) (lf 1515687)) (node (lf 129206509478091) (lf 12214632502) (lf 129206509478091) (lf 129206509478091)) (node (lf 958565) (lf 13556949066) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 13422362635) (lf 107763548586026) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 9150395803058917769260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1035937872303685696) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293453) (lf 5903624713299868942348) (lf 3293453) (lf 3293453))) (node (node (lf 828750302635278484) (lf 7379508360984463310872) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107974297) (lf 9150566939844758159404) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202699612319) (lf 9150566955237920948296) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162431) (lf 6272586620770541846548) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597603) (lf 3187075) (lf 114359276273686) (lf 1597603)) (node (lf 123705863905425) (lf 9372062965723380514840) (lf 123705863905425) (lf 123705863905425)) (node (lf 55531042086981) (lf 1008905279289163828) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192090855) (lf 1053962166686482522) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7527046280383705464964) (lf 819754091852234763) (lf 130852622024736) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 8486421093999130017820) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 1080963973644058678) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1144050661371723958) (lf 828743704423596040) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46732801122309) (lf 1106020) (lf 130853695766576) (lf 46732801122309)) (node (lf 3959857203) (lf 8043618180232095678508) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 16643981376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 8264961083723387158552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 9372026947921477763116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709957996704) (lf 9150539935839179931724) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342663) (lf 7231862348601457147924) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 83571943604235) (lf 96767358402586) (lf 11074117765)) (node (lf 12013887651) (lf 7527082315773431414812) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 7822257256844736544822) (lf 56629748359235) (lf 56629748359235)) (node (lf 8855513644349823500462) (lf 9372063005305799114848) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433759) (lf 1080963973643681803) (lf 7305766427282834440228) (lf 1433759)) (node (lf 1351106279510458380) (lf 131951865233436) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 7822320309438543102010) (lf 6376005711) (lf 6376005711)) (node (lf 140204310388927) (lf 8191075019440519381000) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7822230218758660702340) (lf 136348502524004) (lf 13960151120) (lf 7822230218758660702340)) (node (lf 11363716796102272647188) (lf 8265042159511796252716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308434414017740820) (lf 1117019159478976576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227943) (lf 90169349013516) (lf 3227943) (lf 3227943))) (node (node (lf 10805813403) (lf 83569595121688) (lf 10805813403) (lf 10805813403)) (node (lf 1564735) (lf 9371783757939645825076) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 131955623329876) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 8781442893991406600212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852209157) (lf 1080947482513244184) (lf 7231862355198526914592) (lf 40133852209157)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 109963377180726) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 9127763976) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1105984) (lf 7453376409769309945894) (lf 10805715085)) (node (lf 4228259887) (lf 9371981903129110954012) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 139650460008506) (lf 16040714439) (lf 16040714439)) (node (lf 3416479) (lf 882806691161735176) (lf 3416479) (lf 3416479))) (node (node (lf 819742003734659206) (lf 8486204919017992585240) (lf 8781560015069509140550) (lf 819742003734659206)) (node (lf 105015777091751) (lf 8855392013067104190508) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 8486457146985404858440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 104463000387596) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 8043735262827291246616) (lf 6375596059) (lf 6375596059)) (node (lf 1144019321196298398) (lf 8633977045384704884788) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2040039) (lf 9371999948313946046548) (lf 2040039) (lf 2040039)) (node (lf 3457381) (lf 5903651740395191353366) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 7305703369191469744150) (lf 1138821)) (node (lf 53330676293661) (lf 9150593950447406153752) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 119858847760436) (lf 14161600707) (lf 14161600707)) (node (lf 129207784521898) (lf 136354877866086) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 42333143932933) (lf 900814488306286603) (lf 104464342564896) (lf 42333143932933)) (node (lf 1515685) (lf 7527172387765978988572) (lf 1515685) (lf 1515685)) (node (lf 120410416439491) (lf 136351656640566) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523817079) (lf 5682227753418909384712) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1053952273028038728) (lf 882806693846089776) (lf 12013723795)) (node (lf 62126769446929) (lf 7527091331768779194412) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724066449) (lf 1117004865827602496) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260687) (lf 7010429357724455305228) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 810731502521712664) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 8634085127377715462188) (lf 136901614297241) (lf 136901614297241)) (node (lf 1144037465621381278) (lf 1053952271081832520) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408193) (lf 7305604288900155785236) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 6272613645666841002010) (lf 1409359877)) (node (lf 1008894837821472912) (lf 7527046286976412385308) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 1116991671688265780) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203907735783) (lf 9150639022727563657306) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81605370723245044590002182) (lf 12080021515) (lf 7010528450110397169700) (lf 81605370723245044590002182)) (node (lf 129205167022243) (lf 8043735265026314502172) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 9150620988537844842550) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161204) (lf 6493929528659879837704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108525670547) (lf 16107233392) (lf 999903583229689918) (lf 117108525670547)) (node (lf 12282405043) (lf 954857684640202796) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 1035947767908483136) (lf 6107586627) (lf 6107586627)) (node (lf 3440925) (lf 7231817308207136849932) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 9150404799263056248856) (lf 1286173) (lf 1286173)) (node (lf 12550824107) (lf 100067638165556) (lf 12550824107) (lf 12550824107)) (node (lf 7181475939) (lf 9150593979034708475980) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 828753600833699860) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 7231979445490303877146) (lf 13221798021)) (node (lf 55528894275619) (lf 8264952078723155656732) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 837769592960401462) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1974385) (lf 1144042956669141092) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 954865384644313146) (lf 108862657576996) (lf 1187857)) (node (lf 11879686315) (lf 981870487385358364) (lf 11879686315) (lf 11879686315)) (node (lf 7449731147) (lf 8486403096093294919738) (lf 7449731147) (lf 7449731147)) (node (lf 140204243271870) (lf 90169080578056) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 30238650343447) (lf 1117019160754192486) (lf 7674737351848366751806) (lf 30238650343447)) (node (lf 12148170901) (lf 9150485875051465343020) (lf 12148170901) (lf 12148170901)) (node (lf 14295908500) (lf 1144050653250650176) (lf 14295908500) (lf 14295908500)) (node (lf 3162411) (lf 7305676342096147333132) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 7527172385566955733016) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 981883680853590068) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219142) (lf 9150566961834990714964) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277151) (lf 12349243412) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10268778629) (lf 837755301658050588) (lf 7305658338692754096160) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 8855256896282189807644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 8855337975369133785142) (lf 114912455598217) (lf 114912455598217)) (node (lf 811091) (lf 9933070356) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 123154362794048) (lf 111061815083046) (lf 11879456905)) (node (lf 7449468971) (lf 9372062967922403770396) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 1116994970223149114) (lf 53331750412361) (lf 53331750412361)) (node (lf 3547567) (lf 12349145096) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 9371648634557661675544) (lf 8781650087062056714310) (lf 18143619768329)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410617757850) (lf 119860189937736) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 111060070252556) (lf 3473717) (lf 3473717))) (node (node (lf 10805829787) (lf 8634031073187070640152) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 7822338320538517733428) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974473) (lf 14630551642) (lf 1974473) (lf 1974473)) (node (lf 3408231) (lf 6493974572352735019030) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 12349259798) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 1080947480969642008) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 128654940913716) (lf 1613893) (lf 1613893)) (node (lf 69826572574827) (lf 136355548954736) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 11543863340) (lf 8191237162221244547104) (lf 81000834017446539126980612)) (node (lf 1515657) (lf 8265042150715703230492) (lf 1515657) (lf 1515657)) (node (lf 8634004080183119200394) (lf 8486484158687564480566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800631) (lf 6493884492663606050824) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1117004865827602439) (lf 104465416306736) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 819749696892747820) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 1117009263874179136) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162391) (lf 81373255860236) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 9150395792063801491480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 1080958476085919788) (lf 16711622809) (lf 16711622809)) (node (lf 193520556818512) (lf 8855473093253559795784) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522881) (lf 6493974571253223391252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 7305631313796454940698) (lf 2483134469)) (node (lf 2885984291) (lf 8264916049926136627228) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 9371981916323250487348) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411994831) (lf 1053965465221365856) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 1116991671687872523) (lf 7231916400593078714404) (lf 1433745)) (node (lf 8633913990596238000266) (lf 8855392004271011168284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362968260804) (lf 9372062982216054931510) (lf 114362968260804) (lf 114362968260804)) (node (lf 3113076) (lf 6493947543058389352456) (lf 3113076) (lf 3113076))) (node (node (lf 117108257235077) (lf 17046757502) (lf 13154844740) (lf 117108257235077)) (node (lf 12282388643) (lf 94564711399468) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1035951066443415616) (lf 14295916691) (lf 14295916691)) (node (lf 3211553) (lf 828750301761896460) (lf 3211553) (lf 3211553))) (node (node (lf 18143888187405) (lf 102264782405656) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 8633895980591412068404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 1144026463994675276) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 8781397857995132813332) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 819738698689216523) (lf 7453376403172240179226) (lf 188423)) (node (lf 10773132750418740527108) (lf 8855247889082935050268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 918834384642506806) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657386792661942320) (lf 9150639029324633423974) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 1053944576715079738) (lf 130852890460196) (lf 5435957261)) (node (lf 11879686309) (lf 1008892085149630492) (lf 11879686309) (lf 11879686309)) (node (lf 14027448523) (lf 9150503897146556252218) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 91268592222216) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 1144050654123114616) (lf 122058542137406) (lf 10256632915856606773254)) (node (lf 828761849185206420) (lf 8633995055385167888428) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 918844281857867848) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 7305703363693911605260) (lf 3391789) (lf 3391789))) (node (node (lf 720662262378037388) (lf 900803495069286424) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309471) (lf 1144013269854847028) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 1080980466318475348) (lf 16040911047) (lf 16040911047)) (node (lf 3440993) (lf 107762072190996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490135177) (lf 10469212171) (lf 7010528447911373914144) (lf 13490135177)) (node (lf 12282355879) (lf 7379535384781250838556) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 954863183272247350) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 855771897982861344) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 136348502523968) (lf 7010555475006696325162) (lf 14027202705)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 9150639005135377612858) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 104462731952136) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462613) (lf 7527046284777389129752) (lf 130855843250256) (lf 101715094462613)) (node (lf 135801968320663) (lf 131952938975276) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393756454942) (lf 131954818023496) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424567) (lf 6124994653782087483412) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 8486421107193269551156) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076604459) (lf 139652607492186) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 7305631311597431685142) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 7231862349700968775702) (lf 548869)) (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 8043735278220454035508) (lf 5570617411) (lf 5570617411)) (node (lf 131407411962059) (lf 139653010145376) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 614411) (lf 1116978478823964700) (lf 96767761055776) (lf 614411)) (node (lf 1368229) (lf 954848888547180572) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 9371900852629469298742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 936842188833816618) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 954873077803057163) (lf 7305766430581369323562) (lf 5570207763)) (node (lf 12819226791) (lf 8486313016404165951532) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 13422362688) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 122054918258696) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 8486276976612030644248) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 8486484153190006341676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862863) (lf 8486484168583169130568) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473723) (lf 82473304375316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3473785) (lf 108861718052886) (lf 1597579)) (node (lf 88521223381137) (lf 9371981900930087698456) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412161093) (lf 8486484157588052852788) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438291503) (lf 8855446081551400173658) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552966797) (lf 1116987274648551468) (lf 111061412429856) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 9150485866255372320796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150593966940080570422) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114783975) (lf 5682263782215928414216) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 1117009265149542484) (lf 111062486171696) (lf 46731190542357)) (node (lf 1080961229026328720) (lf 9371765739143089799212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8265082710607389065360) (lf 15435874368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326231) (lf 6493929530858903093260) (lf 3326231) (lf 3326231))) (node (node (lf 120409073901723) (lf 7822239225953552613400) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 9150638997438796218412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101313232) (lf 9372062992111659581512) (lf 15101313232) (lf 15101313232)) (node (lf 3162439) (lf 7453205263087864905748) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 91269800181786) (lf 11074084997)) (node (lf 11476983971) (lf 9371720694350722990108) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 9372062981116543303732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203773452463) (lf 8855491120846208843872) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302663) (lf 12214919222) (lf 891813892295540772) (lf 1302663)) (node (lf 24741897609229) (lf 10469802012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1035930175722225722) (lf 1695823) (lf 1695823)) (node (lf 1720444884563509310) (lf 828750301493461000) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6641530511650192507012) (lf 126450683117575) (lf 999907981276201030) (lf 6641530511650192507012)) (node (lf 1482805) (lf 7822320301741961707564) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 131948912345152) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227941) (lf 87970325725196) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305586188) (lf 10201071640) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1482909) (lf 8043618184630142189620) (lf 1482909) (lf 1482909)) (node (lf 1053968771877191842) (lf 123159530176596) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3473749) (lf 7231916391796985692180) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 122056126218266) (lf 1368199)) (node (lf 11611185285) (lf 7379517370382741323804) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1035927976698970166) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 9372063014101892137072) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436088337) (lf 109960223064128) (lf 12349390886) (lf 5436088337)) (node (lf 1433647) (lf 1144000075715608604) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 119859250413626) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 7305703361494888349704) (lf 3260675) (lf 3260675))) (node (node (lf 711652314142883974) (lf 7822122132363240767512) (lf 130855037943876) (lf 711652314142883974)) (node (lf 11437512784544503578662) (lf 954857685714108460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 116561655005256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 12349177868) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 918817893578801176) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833759) (lf 8265042163909842763828) (lf 140200551833759) (lf 140200551833759)) (node (lf 16175128777) (lf 9150621005030519259220) (lf 16175128777) (lf 16175128777)) (node (lf 3375461) (lf 114359142055956) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 6494019608349008805910) (lf 548899)) (node (lf 35736342732825) (lf 9150566928849641881624) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 8855392017465150701620) (lf 14161584323) (lf 14161584323)) (node (lf 130857656139978) (lf 16643981412) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1663115) (lf 819749693805658123) (lf 12349341728) (lf 1663115)) (node (lf 1368201) (lf 1080949679992602652) (lf 1368201) (lf 1368201)) (node (lf 120410282221763) (lf 126456051843126) (lf 120410282221763) (lf 120410282221763)) (node (lf 958549) (lf 13959602256) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 7674737340853250474026) (lf 12013707411)) (node (lf 1450033) (lf 9371756731943835041836) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1080973869248479296) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 7822230218754297856024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297269) (lf 9371927868729675431980) (lf 136901614297269) (lf 136901614297269)) (node (lf 1144037465621479630) (lf 8486511190180933402696) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309887) (lf 6493947549655459119124) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 122055857782806) (lf 7158066364012550996100)) (node (lf 725166411895472272) (lf 6641602571436743295004) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55531042021381) (lf 9150593965840568942644) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203907735787) (lf 1117012562409193562) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7527046286980976582794) (lf 900818886352863239) (lf 828753601907441700) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 8633995046589074866204) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104460) (lf 1116992771199893558) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 882809992917844030) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 8486340038001930223660) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609772716176) (lf 17046683712) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539944263818) (lf 819738701776470040) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325107) (lf 9372062976718496792620) (lf 12819325107) (lf 12819325107)) (node (lf 15101198496) (lf 136353133035596) (lf 15101198496) (lf 15101198496)) (node (lf 3408201) (lf 90169885884436) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221601413) (lf 100064618266635) (lf 882806692369694746) (lf 13221601413)) (node (lf 15235113123) (lf 7822230220953321111580) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 102266795671606) (lf 56630151028807) (lf 56630151028807)) (node (lf 9372026984762365821102) (lf 1117019159478976612) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695903) (lf 1116992772475125814) (lf 104464611000356) (lf 1695903)) (node (lf 1351104630041640972) (lf 136349911810076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 109963645616186) (lf 7449747535) (lf 7449747535)) (node (lf 140204310257855) (lf 6272631650169745866760) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7822230220957683957892) (lf 136348770959460) (lf 14899675230) (lf 7822230220957683957892)) (node (lf 1387172460461588500) (lf 900814490185564204) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1531287650685190164) (lf 1144040757645852736) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260711) (lf 7305658327697637818380) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 1035911484024553496) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 900818886352961588) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603345245796859940) (lf 136353669906516) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3440987) (lf 882806691967041556) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852274697) (lf 1080947480969019403) (lf 7305649331493499338784) (lf 40133852274697)) (node (lf 56628540203047) (lf 8043600157037493141532) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 8043681236124437119030) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 720652914045222924) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 524299) (lf 7674737338654227218470) (lf 11879456909)) (node (lf 7449485359) (lf 9150638988642703196188) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 981886980059775034) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 891813890416492552) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 8633778871607937433624) (lf 114362497499206) (lf 1253401)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489244874) (lf 8634031099575349706824) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375413) (lf 107761535320076) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 8265096191712208519192) (lf 4228112407) (lf 4228112407)) (node (lf 1144019321196232862) (lf 8855337974269622157364) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892553) (lf 9150666041026793046100) (lf 1892553) (lf 1892553)) (node (lf 3506533) (lf 7010456384819777716246) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 96767089967126) (lf 1204357)) (node (lf 53330676293657) (lf 9371954879332323426328) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 123157382692916) (lf 15235342531) (lf 15235342531)) (node (lf 1071985919098699946) (lf 139653412798566) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42334217805837) (lf 954857688062918700) (lf 7305793446681575456800) (lf 42334217805837)) (node (lf 1351817) (lf 7822320292945868685340) (lf 1351817) (lf 1351817)) (node (lf 129207314800843) (lf 139650191573046) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147495) (lf 5903588682303826657288) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1080973870792310856) (lf 891813893100847152) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353741) (lf 14227767360) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293455) (lf 7231790286609372577804) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 8486313005409049673752) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9150593961442522431532) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530023070) (lf 1080973869248708680) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440961) (lf 84672327663636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 828750302701420570) (lf 2483101701)) (node (lf 1008894837687255184) (lf 7822194192156302082076) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 117111747322053) (lf 1144013269855141940) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203907735759) (lf 9150666044325327929434) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187979) (lf 1008905281637974068) (lf 7305676355290286866468) (lf 1187979)) (node (lf 6862972516324592599178) (lf 954848889621086236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 9371981917422762115126) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924212) (lf 7305586267904576503816) (lf 25233924212) (lf 25233924212))) (node (node (lf 117110136283283) (lf 16644104312) (lf 1071961177267748926) (lf 117110136283283)) (node (lf 12148170915) (lf 11543248940) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 1080983764853276736) (lf 6107586579) (lf 6107586579)) (node (lf 3490077) (lf 7305604284502109274124) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 9371765728147973521432) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550758555) (lf 8043600170231632674868) (lf 12550758555) (lf 12550758555)) (node (lf 6778806339) (lf 1035940071327170636) (lf 6778806339) (lf 6778806339)) (node (lf 3440973) (lf 7231871355800711905300) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7231862348606289805445) (lf 702645113813434392) (lf 104463939911706) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 810733701544968220) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 8486340043499488362550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 1117024657037197412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 12483354682) (lf 8191246171619522560036) (lf 1140957193)) (node (lf 97318390292621) (lf 8486484144393913319452) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8633977048683239768122) (lf 6375989319) (lf 6375989319)) (node (lf 140204243140798) (lf 8191093033839028895752) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84022336846697872777953286) (lf 1117021359777448042) (lf 108864402407486) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 9371846803936382615596) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112082825364) (lf 7822338331533634011208) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179))) (node (node (lf 10805813397) (lf 7822320290746845429784) (lf 10805813397) (lf 10805813397)) (node (lf 69823350956079) (lf 98962757910580) (lf 69823350956079) (lf 69823350956079)) (node (lf 13208400242012121219110) (lf 9150593983432754987092) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 1071957876316946452) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 85771235622940) (lf 91270202834976) (lf 13490004101)) (node (lf 11745419427) (lf 9150404801462079504412) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 9150485880549023481910) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 792716005641420822) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 6711410699) (lf 114360350015526) (lf 14026940553)) (node (lf 4228243495) (lf 6715425585324827770924) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 1144016568390025274) (lf 62127843434569) (lf 62127843434569)) (node (lf 3383707) (lf 999900281473581064) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 6641602569237720039448) (lf 114362765934666) (lf 18143619751945)) (node (lf 105015642742935) (lf 11543543852) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 123158724870216) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 114358605185036) (lf 3522869) (lf 3522869))) (node (node (lf 10805829783) (lf 8855392002071987912728) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 112162266251316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2040009) (lf 126458467762266) (lf 2040009) (lf 2040009)) (node (lf 3424615) (lf 828750302432985110) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 7305766419586253045782) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 1116976278525476888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734143692867) (lf 131953475846196) (lf 46734143692867) (lf 46734143692867)) (node (lf 69826572574823) (lf 139654083887216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112709673787525) (lf 1008900883591462956) (lf 7453376406470775062560) (lf 112709673787525)) (node (lf 828759099600830600) (lf 900805694092541980) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478226456714) (lf 8855419040162426601526) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798647) (lf 828739306377019400) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 7305793455477668479024) (lf 1220629)) (node (lf 16174686383) (lf 8486322023603420708908) (lf 16174686383) (lf 16174686383)) (node (lf 123709085524113) (lf 1144030862041055296) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211543) (lf 8781316788803793485836) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 9371756720948718764056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116994424628740248) (lf 1116987273641754668) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 193520556818464) (lf 9150620998433449492552) (lf 193520556818464) (lf 193520556818464)) (node (lf 3547567) (lf 828750302298767380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 87971265249306) (lf 2483200005)) (node (lf 2886000675) (lf 774704904525938716) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611965122) (lf 9150639001836842729524) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407411994799) (lf 1080987063388242016) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 1116991672963498036) (lf 7305703376888051138596) (lf 1695889)) (node (lf 8633913991695749628042) (lf 9150539909450900865052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936861435992506508) (lf 900822184887844922) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089087) (lf 828747002958528520) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 1117012563684425818) (lf 1071964475802632260) (lf 117110136316053)) (node (lf 12282388627) (lf 1035922479140831276) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1053965465221333056) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 7010483400919983849484) (lf 3244321) (lf 3244321))) (node (node (lf 10477894764999764770828) (lf 8486340027006813945880) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1532085) (lf 8855256909476329340980) (lf 1532085) (lf 1532085)) (node (lf 15504007363) (lf 9150621000632472748108) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 6494019607249497178132) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 819738704393715736) (lf 7674737332057157451802) (lf 319495)) (node (lf 10773348923200854310916) (lf 9150395794262824747036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 954863182198341686) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 9150666050922397696102) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214731785) (lf 1116994970222804999) (lf 7010555472807673069606) (lf 2214731785)) (node (lf 97318390243469) (lf 9150593952646429409308) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 116560715481146) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 6494019600652427411464) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 6346382606463792283672) (lf 130854635290686) (lf 100615582834835)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8486421118188385828936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 7674638245168773726220) (lf 3440941) (lf 3440941))) (node (node (lf 1302559) (lf 8486403077401597247512) (lf 1302559) (lf 1302559)) (node (lf 140200551866551) (lf 7527172400960118521908) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911015) (lf 1117009263874310228) (lf 16040911015) (lf 16040911015)) (node (lf 3473761) (lf 8781532965983954173972) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7379382255801213173892) (lf 1008892087498440732) (lf 7305676353091263610912) (lf 7379382255801213173892)) (node (lf 15503646887) (lf 8486340029205837201436) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 8486457137089800208438) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 891800695001890848) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 136348770959424) (lf 96768432144426) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 98967589650476) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 9150666026733141884986) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 107761266884616) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 7822194189957278826520) (lf 130856782774366) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 136350985551916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932668928030) (lf 136352864600136) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522871) (lf 6272568606372032331796) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 8633995059783214399540) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098570) (lf 15033204832) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 87970996813846) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p35240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c24f52c98646034a251c08f09454b060f5808325814b1e2708596a58b0d8c92452c389de165a960c10906c6496a95ad2b509454afe019809ca57b0a2c33452bb8dfa1d6295bc4c900b6101495b52b980b64ade2328450a56b008406947198e3202d2387c70f016948ee91d8272a5670264386c70d0ea14ac602d803700e14abe0ba80df05d64922933c3f50635492602d92670fae1d44138800b000a4922933c05b0e021c9493352ad8e421cb2925c011016a492c370475b8fae1d6a955c20307014aa608592a4a54f034429652a580ca08140b347ad8f221eb2939d27301691c4638880b4a49b0e8c05a924d03394a8e942821aa5431bf4384529f8212055a153c3a3054d4a7617e83eea5370214153529987a60fe23c1c8350f0549e63ad870d8fae1c3216fc08901de0b7c93c499990461e5a4b7c96f133230340938a5a92df25bc0928129157525be4fa812b12dd4a0e3eb86e88d671acc419c6bd104220d441952118d224a0a3c0d2110f01208e41288228e2f1c5c05a47c3906a1f0a94bc69102e20d2a94ac32d06951e4e1fc87930f014a4e28b8668a5230cb41a4c69106914a3e34586950d65462e8c586bca51b16cc8ce528b86660f641d4525781da495a944c68b065a0ea43c08841103e1aca943c4e301a549660759258a46302ec0609230a5070cb49414755905a1d523a6c81d0e994a1639f86fd903a1bf293fc05f24fd496e02e80b524b60572941c34904960ea2940c8410f01475e02291d6a4ff00d40384707905e1c1a3b2c7650631469633d86bd234a205a93ed21f0d8d47ce34591f2a48719ec92187e6a4f747342e55279809a02a23abc08500be08fc93582a90e9620bc3ab527780be49aa93ac1e1037202d404d92738e1e20b4382527181b60b2418c52598112010c05446eb9482296412c8ae08dbf1d243a886df0dd61be43d592588e271c4c05a5259a4b201ca3d4c81d0f5149be101806506de05aa936c7510fae1eaa935c23f04e549a623c807ea4cf01c40018156a4cb026418b92638e0e20bc3b35261811e497e26e80d2a4bb496c05a51d5a3aa02d2390c81d0e41496e390881d0e25475638a91d502ad1db6375876ca4b3001c228525781120754918471d905a1c723a7c05d0e9d495602e803701be05d4919c071016a48cc37c472f90061cba922d2450e91494e0f48156a4a320b43a4472b905e1caa927c4e70b2d1e9e41687a6a49b1cac925c82f0e211cee39d821c835f022c0d7474f82121b9605a87130dca1c840ac47238e46200c3a7524982ae01c4923c71d248b20b437c471b905e1c6a921c841102d48e60469238a393023c8e452418dd61d4291fc5b5247b17fc90ed21d0ff11fee42188350ff548ee3a880b50dd61c5a91cc303057506ce04581b2a46f08fc13841b3822606ca91ac3170ecb02d43b29233905a1c3a918c04b0151203e32d86f18de2203a37bc6950dee1b12917c69b245b487c362522b811606ca1f6c4eb0b4d0fae1f680cd07d5481e31a86d48eff10dc2a946f58dea1dfa125d2070f010926124824b0d1120fe90d859c8def20fc37b881f0d6147ce90f91f2a453028426252278d2e1ac2912c197038147ce34a86c6a35b47cc3c04771906a1dc2377c8230dde1e5c1fc4837906e46b2911c30f07f1488610383ef01a21652906c6bd0b424834419521f907e487637b883190621af290dc6ed0fb54866121802e8f271bdc3c952178d22480a379c7e10de61e6c1fd52158d3a1b1a909c21707f5484637b879307f51de642087788f8b1f14377920f906e1af2906c8350fb5482e10a83fa8ee71dcc1fd86ef0f2d482641f920790821dba902c34b048b1af41228772a4070854900c3fb23ff1e54376c6ed10661af240cc8190cf547f639a91fb904a1f123e6c7cd10821cca8fcc6a10da947de42087cca3eb1f348f9c841103d47c68f58688a3df1cd48f6c8250ee547ae014802b0b8d47a612783050571479e18182b68f430c0415c45378a6614dc21880110f4220b436e51e5892612f28f1c6c30cb220fc42088088fbb1674297c823104a1f72292c525017e14ba8f0c69d07aa0d9a8efcf6f059244828eec24105b20ada1abc357021e051a8d8c4132361476e18c8749105a1d928ecc0bb017e16423c6c82d0f1911560348454a3af018c079818300fd47564018722a3a70314065802ea3a31a348e7c5cf239b1af43f58245904a20da121c243048a1a228e5c06909ca11528e4c4e70945471e07981f702fe08ba8e2c1110a85470e27091c183f6164211bc0b9018e08ca118c237017608c28dfcb43078233228dec6a10d7546ee2d284e10a5946e60668232a36f03e419351b58d421a9c2fc51b385fe19428d8c08f09ca126a2c9c08f081a46c22c7c593019e163a23ac06301ee11d403f51b1896a137424d51af8d7a0fe441988350f29462e41b86ef0ee620cc3768821231546b634586bca35711fc8d4c561234f1af43e691a5908220c28d1c3050575468612382b6a33f11fc301519d8d161acc2e5919b90421fa641a87e8a3330b2c35e8761102220e28cbc47f0acd1436286851f01a54656420883ea3270e5435d5191823606b235ac68b0d321ad28c7c53b0a7a00ba8c6c68b23171ad43398348a3130c4c32f518786660f3c1d35185848e0c04140518386260b2a358c68b0d61460627d84ff1b69) (ReplayFast.packedGroup 6 0x4df634986b2895f13f4257537b842a070a9bcc4e10a46034a9bbc4e90c994dd62998566a6e7021c26a870ea6e3022407680d2a6df013c055536d893e128c20684c4a65b03ec9964f5f81c6035c0708f5e8f4f11443d38072a6d716f43074f45a24a3b2623191209d433a8476480d71e893a8606f80d91d414da602180aaa6cf022c2c3858301a600740d6536583fa044c0d553638ad646129b0c663064d49ae1fa81e524d54d7e1c8816ca6bb07bc1b18156a5130384178823f25114d6e2aa8446a6b304340fa81c903554d5e0d581af023615ba9aac1f904694d4e1018166a5df171497753518aba16429a7c4e10b294d362e38688a6973f8c0b9902aa69306e493f534785fa0c9a9a2c6a90da5105e20b84150d11493604282f324994d0e1b187250e4609c2929c3630206494c3918156a68349b4220533f89be115a99ec6370da54cee11d92b1248a09c299cc0650406034a99bc5a504694cd632086d2a66718bc30952d780ca4b5a998c5b30b994cbe0688526a65b1694119532b840e0fa2969c2fd040e4b4a994c6510c9e4c9e2de8614a64b18c40695323821605b22ddc20300ca16ea39ec21d01361c1c39e5321a4da111298bc4ef262d0dce1bd83730d114c7e275845ca63b13ac22d5285a50a087298dc40b263313ac22a53178da24c0a93fc2c724fd4c5619683a6a627137c983531186be0fa2987c4df08a94c361a487710f2a0fe2985c3a926134a04418530788161152982c02d08851cee387873aa6070c2c3285301805209aa97fc1db01514bf61038590a5bb4b741f452fb8816117297cc3a107d14a26162803325114bde101816aa5eb090c13552f18816115a96ec30b0da54b2e2008450a58303441f447bd82160592281c7bd0a054afe02680ed05c60e1a95dc6d106160fc295cd1cd0b994ace8fb8560a55f1bf403852a381e212ec056529588161112944c2a9257601c293fc03d047a026493c82a8a4eb1e741fd526d8822103c344523780e2491c91b475984ba1d1c3ac483b85d6036c01e82c91075499e07d8526a4cb1eec40d52558216059a91dc74d24a50e1e0ec80a886ff0dfc340838694f70b0425280ac908349b4228415d83e6057241ec1ed0e9d20ee0409264907302049594835810229ea417c05f247520b634c92888a6f036493a45358a6a14da36fc0610dbd20960f19254854f0214153481d85da499a40cc2f7258120460f192dc900f078c957480589964ae2401c081257d1d5e178875680e7016c039407180b601c22e6c68d0b990676041819c84e3017c138409d81020272154c0850551067e041819e8343020c0d0445180c2114204cc0810131121e043848688a70184229427580be09d20acc05d02b1056e02e815a82af01740ab4485810e121204dc08101351fde27e84ac869b1a441a6434b8d220d2a1a7c691069d153e347854e8a9b1a3c2a6454b8d1e152a35bc68b0d6d152634785488b9f1a342e745c98d1a17222e5c68d0b951fae41288188fc720943fb477d904a1df23cfc8250fd51d7641a875c8dc720743714747903a1d1a387c82d0e1d1b7641686dc8f3b1e7c3ce478b8f3e1e2a3bbc79f0eed1d8e3cf87628e731e7c39c47e18fc61f823e9c7e30fa51f263f187c88f771f8c3dd47b18fc61ec239bc7e30e6d1ffe40887fe8f7320443dc47ed90221fb2374c8410dd11fe642087f88fe721043f947918f22201a3ecc7910fb11efe3c887be8f4b1e443d247d78fae20123eac8030fa91d0640187408dc320bc37047a3905e1e8a3a2c82f0e891af641e86bc903720ec35e481790721af233dc81b0cf51ba640b867a80231ba400846e78dce0042371c6e300211b8637080108dbb1b74008526b81be016c951525380be4b2a91bc10900ba494a8f4c1e125e1479e3489294a3bb02348f447a1811a1e828e5c08d23cd0d5e0288356a37702348ee51a181f646ea24dc08f093502c604480b0815b0224056449d811e1272250c08f09410a060338280857f023415f42b7811a0ada15cc08d05710aee04682baa32302348d042bd811a0af222bc06908ad0596032816482db01940b6407f80c601fa055c089015502a604480a8815f0224057416780ca059a8c2c08b232106b604581ac8357022c0d541b1811606c222cc06908b1116e034845a8e93104c8e5472980ce46122ddc30b250d0e9607281e1047e020c175805f020a05dc0db803524fe1be441686dd0e521d2400892f1033e49ac91b85bb0a6a0e94979c69f234905f60be92eca5474a8c0384eaf9d5e06ec75052f1810604140db819ca5df170c01752ed821605a60328168a5d7190c18652e9859e1dd43b0c8110ec14a7e070927ea38707dc0b5c06502d51e3e17680e507ea0c5a392c1eb00be0d8c94f457b8b4a470a0aed25b02ba15ec392878f07b51176034845ca5cf07ec2ca52e58c5e1b62971c0fb0a511e3e3eb878ea5c307bc92452df905a1ca2959c2eb01b648dc16292b2a507020406d82c9007a02623a8c01125061d4296ec10302e2055a96dc02b088d4b66086802ea5af07dc06952d582be04728d1c08d234511d60248474a4d30c14329427380be09ca38ac06324d102d638a80b4a5a703f4939c4e101a529ee939809c94c7298c1ea8a7aa5a30c7c06947a78f4e1be2967c8150f3e1e741ff52cd87220e02965c2f1246d1ece41787b2893f)) (q (ReplayFast.packedGroup 6 0x17dc48554ef8196031ca7754f18196031c8a794ef8d761a842ca4ff782920f1c0a64f839fee05d40bb8f829fef3e7c0b98ff6a9db031c05c8234a9d70f5490a94e987f2539e3ce884a9187232410b88c2921f243c431821711cd5396033806507be0cec1c454e380ce019419a8384a90b032c05c9484a9c30bac41746df8dbe09caa6fc6830d0e0942a6ec2bf29b70f0415c54d98476535e17c8272a9ab154c0a654d3808603ac03f54d180360084013802d299f463c2ab54cd89da115a93cc40d09351ed608281bb033d1c2e35486d48ad70bbc06d8712890f15ac91543a3890e18a43eb87b4854f0e8c16282a7033a000c0059278854f1cc4397875b0e160a9c0028098a9970f0c05441a18abe068293cc2e924f1532607681cb0151531e20d8688a98b02e405b840d00a600ba0bcc17902cd530e08b816ca98307440a854bf89d2181c20d849ca96f1ffc2ff4789a96e1e223e8c7ff0fa152f69b684c0a97706541d44995932a52ec4b58129156d52ee092812b13e126564ca8a57024e3022a5cc8210fd21722a5bc7d30ac51f363e681c2a933025ca4c54b58c6a52ce35386d2a9631a941c986baa95f10aca56c5b50b9151a6338867328d152ae21485c8a95314e42d2857126b24f1aa53c1f92801151e33a85470b99529624984c2a94716cc2e484ad29431eec3f753c3a3da1e7c9e1834aa7af16d49eb85fea93f15e42b052658b6a1f9c3fc85fe8fef49943fb549d8c3616e42ff549b872e01f40c75499838e47f42a652db802e4b6a993c04f01614526047808d264d44fe89f8ef908c6452285dc691217520363cf880ca92f16d42e593cba7961fc2a4ac5770b41466e913919b27d1524e04780890981524634f85b92349481e3539206a91f1a4c1e686d4a91b13ec32c548b8b661a348d25489880a492aa43c4ff28b95216330852ca90713f441f5481a436167aa3fc67f0d7551f68ca86c48cf710b42e445498cf61f242a4547b8c321b127c8c6b11ef750fc4104f3b9e763e441d18f7aa8f3172ca3bc7ed0ee951d61958125069551ce195834a8e2f18ac3eb87169e6747b49484f2d84b24672790cf211e5a0d8c79953dba7b61af27bdc08901163dec7c84f5b858e0b0c7ad50bb848a4a427a5cf4b058a42eaa38c08f0112145c2604f8d811e022c2c185729e7702347c68f3b037206ec7cd4f3b9f1a02240468f11036e3cea9cfc68b1036483c3e4939ea8df14cc2a5546d811e022ca30546b8b6a0a8c23f8604a8d3152ca33c34b28cb1ddc3e554618a7215d27bdd46106c63dec7f681bd1e41518e2ec8688a8c3022404590331f1606f4796545f89e2517640b86f10cb1203e4078816a06b205c3f685c89f1b0224046808b1e5e40d40de8f8ca43b4874300530b86664c2aa2dc8170de21972a2cc08f011a4ccaa2bc5b50b953e46044808b1e2b3c547c854518d3251427d0cfd903763db278acf151f4206ec79f4f919f2240e2a2ac53328a7469c2b154438eee510aa28c3690d621bd4415530b832e4c2aa27c52d098151361969204a8970f3c9005449804603040b654478a664e8e9d1920e8f8b1f142a454458c5e19a2a21c82b0d613e467c881bd1e653c560db81b91e2951060dd8f46a48f491c0ab543f8d221bb2917c623245d50f6151943b90624a041d35439849a093c3445437a79e0f24055543580be08ec36e5055a12206e482a5433810e134c387543181b6039474b542f84760972a16c1ff077606aaa15c69b0d8950a607c942783f2034aa12c0f9284707ec0695421a27a119c8a6541f89da116a169c2fb05a6507612082b6a837423488b9131280707e4a015419821207a492d5417808e01faa0ad19b0d61504e2da85cca8231a2ca07c8330d69503618991ae904f1bc4413540ba72a1ad27f5cfc30bfa3faaa04c2eb05de3ef2a03c4a9013549e61629278a53701440a65279813249e494d540583d204240ce540385fa0fa2950d2a101315006046830301a51b9602e86e4a55b4ab40ac53ff858a08fc94d53fd80aa00ba9fdc23d058e4a6a9fcc5bf0d561a229fbc4030802448a9fac2e9047a0b0c15453f3a4c60c6218dc65706354fc60fe811302d94f7627293dca4bb078c92e815aa7df07fc1dd830307d14fb61dd91caa7d71a941c786ba8f2f47b43cb510b8546187488553e98b66172a424c59f0fc221220a8c10d0355052e0a8801702954f9e21b855aa7cb1a4441853e38d7a1e2c1d553e18a721dfa9efc5390aa54f762098456a7b71ce40e253d98f8a15329ebc5c927ab1e7c3fe53d38f8a153a224c691102d10fe21f801b08914f4640b86f10cbd4f3e07880aca79b0cac9e5c77706914f261ce86baa78f14e42aa53c5a4ca12c29e1c6770b914f0629c8558a77f0f4c1d553bd8cc2183a9ddc07d03254ee628e85aea76f0cac1ea8368a76b205c3ff8604a7670cd41ae53b18f0a47b48f353af8aee15c29d6c69527571a2c35953a9892615ba9d3c41d0aa54e9629987cf274747ec2a553a186060fba9cfc8230a9619c4358539d842e168a9cdc66f0b914e661a586730d614b2629c856e863b0c7496453978c72034a9cac99907f54e4e115822301a54e4610585aa859b0c4c166538f825607129c6c41d09794e2e9408732a7130abc30853878e721af29c2c69110620cb494083aca7070cb41d6538184820ae29bfc8230ff9) (q (ReplayFast.packedGroup 6 0x194031805900423c0475c8edd1d96078c76c8ea5010203647738eff0802199c3308eeb121e3c2417584d90e221c6438b87b30f221afc31485fb0b2e12742ae8f0309561212773c45f0042004c2214ed98172004ca1b488d880e0d8478785a50192031c034806700ca018c02c801d0026129444682951e023ae476e8ecb1daa3bfc0f1804105323bac17580e506b2230c75284b703b63af4781814705820f0404384d1072248d41f483f51df9230e175823b0592230a75ec0b900264bfa461c835013a113c384874d04e522361b084bb096a101c28b8f0f0b4a0074009829906b2230c1e183c1028e05bc78b8ebc911322241ce8391114e223434c944328e53af6034806700ca018c02c8ee71db23b1475a8ee91d3a078c04384d101b2497477283b307623af476f874f85e21d3a461c36108be101c78784b50976145c461836105320a5422f8f111e263c5c1ac801d00260f241ce81469e273c448da85f91e260f2478bc93511da0c4c44c4f1386b20324063801d0026007c0a383cb07220b941f482bf0c761b52788c0631dd5230e06394c10196230c2a885750b2d3c3e0318f069283425c2329098903f061411a47a980d2019c878436180d20d847f04409897650da203c7dd12550d8678684630fba117c1b08365019602e4033852d290a0e8c7eb8fb50ba617a44a0436588ca3f9a1b0cf0d08ca3fa47f3806500c616947c38fa9031605d4432400d8ba60be438987a908a60034204840724b60d941b086b10dd2207a786c0631d611f762cc87dc909b113c1394537810614da3eec4f50fba2132130c23b05d600dc06f8175100e01c41b086f90df60d2c928874504c2538c1394f0b80ce01948719121225a405c86084b509b20be4893808710493a8617b92c49147019481680c7017205bc0ba82352151213642689368ecf0914a39456b872e053a1d1c0cb0172149c252852d0cce1954a4280670ad63edc7ef8fc709b2228c1d18fdb096e3c5c1e18081046e1d9c16482951f590e8e0338fb70ba60be426c80cb0172149c252852d0caa032400f8405074617ec2fe94db1f81228e0338fb71fbe174c17c84d9094a1954064801f11463f6c20283a30bf617f415f8fc09147019c7db86671f8e03847ef82f9094a1954064801f096e3c5c0408f0b056e3f0416292770e1a200a2b5c4a50cce195425a84bb1d42228c7f18ea10192007c04384d11e160adc2b594ed02de3f2c78e8feb25123f0a785c0c70172016400e82c1079206ac11987671f3a3c4c7e68f8f00660be429b476780ca016407082eb0eca0c643b3870710063c340f18f0a9147031c05c806700ca016400e8fb31efa3ee478780e12812134401988a305820f2441a81ab046607a40f190329147019c7de8fb90192007c15b86131f620b142fe88a29d43031c05c806700ca01641e183c1046615ac7cc8fb31efa3ee478780df03c6502404384d1006620d429b82c51f160edc7d8456b80ca01642b58f891f9a3eac7f28f1f01c20bac0ba81e3010e134401992328ad70194031805909b23c447508fa71f0a3f2478d817503c60204019856a9e23174c17c84d90192019402c801f010e10141d185fb0bfa0ae47bf8f111f7e3e6c01980d702ea078c2b5c0710dfa15aaa7fd01d02ea423a3eec7dd0d6d44ee231913a91870084009844489eb01a427a88c3228953c61e081aa9187538427a94f1118540f6a7f903d03763d0aa7fc1bd036e3cda461c46708be032c06380690042004c46191610b224f1c22254fd836a076404d8f72a9e353c4a7dc18529d953c6a70846709ea117c0348021002653c48b090a3088a04e4476821510f553c6a7094f110c953ce03480651ffa05cc7d254e58926183a92ec36305ee4972a70c4f51d77018c0348f0089eb13fc27a89349d5308eca704e978d2a1aca436c68f106513d6230846500c613d477f484f818e00740d683c3245513d6010801308be13d422245018192031c1f844f588ca13d428084ff09e2213406580c700ce019403188c31d723b7477a94fb0d7e16449e3886d109e5394a608ec3010607a438b86d110323bf238bc06700c63b7402c8f09121e0be438b484f86b2019c0318edd00ca3ae400e80131d2e051c0b781851d96213c77e86d11d4f0a64334486d80ce018c76e80651d721aa436586a70d9e243c4368efc909f01641b182f7109e497274bc35902720e7a74ac68b106720cc35b4e939d2a3aa474981b91d4d3a5674a8e9703763aea74ac1bd036e3a52a77c2590b9d1e9e4658eee800b003c00287a6a9230caca4854e38b66172289cc15502a6492a465c46508ce44e2436c36311952136a71884d29e6230ca77839310d9230e03480631e0e11948b8486d818e02e411a806500c617b42f9886d29ee53c475c8ecb11860d8c77e92bb121e24baa78c06900ca11948138175214521b643384ff10d9538e1ce94f0871f1a941c794e2a61b0cac986484da9e20e74426517da7964fa2487c06900c63c242e98f0090d7031c0348065205a45bc1b185d322b64aec8be484da9e2032c06380b900d2019c0328063046a17dc14c82950bda17cc2968f05205a43dc8b790d9215244a40ba890f05d62134435844f104953ee06580c70b2953e68058ed502ea41c2a7bc06700ca018c76e900d02ea41daa7ac0cb017217942f5852ca3c71a6c30f91e2a9e7) (ReplayFast.packedGroup 6 0x1ece0349123010e1eca1d2c17701be01a41fa82eb06321f748208e83074a42da3eec2eb0192031c03482c326764c4488347b380d2019c03290e1202a447c85f810327ee50d239fcebb001a05dc06f80350f664abc39f47b38b323aec006817701be031c034806700ca007410e81b5037a1ecc7a7903d1e5206ac1d983b71ed6494c7aa47b3836a02e400980ab097612dc11fc0b9036a004c05481b702ee037c01a80c700d2019c0328059003a0b6c17183c103564174820904b20b241147f884032562040c11f86fa89eb166c27a47af837a1eba11fc085047e1b823d7c0d901351d3e0c588648e7b031c00e81cd076606aa38cc1bd0e791c460ba928500e118a6164809c8bab15dc9c84501839a08ba242c23b04e10e8e151918686cb187c2ea43618c3e0f54a1542dd8f961ddc1a742618ae60982153cead1fa211947e942618abe24a2006c2610aee0b74006848506ca0a9c2d380c70172207c1b042a7890a0a9c03487a90aee01948b79125204e1334175829521aa169ca7d90a30b36215441242a78aee019c032846521ee40b489480030b4e228a006c2dd04c215dc032800d0c520a9c1d187b31f0d0e8e13083a305ba003431482a70e22031c05c85011f96000c0b78175052a3ea41178faf0792076444c82c91e391c462bb80670f663eea1d1c26105ba003431482a70aee01a43d98fe0854f117c06480c700d2019c0329485054e3f84892902721e245cc07082eb03e2136c38890a302ea201c962835f22ae0fa41d883b322224184042883c854f117ca4280cb0172149c0648065003a004c00f846307461c441ac874f01c21f743d7816f00da1c640a38ebd07860adc40182a71ffd200e0ba88991e8e0b1484047dd89ae019c032900d21f641dc14a82ef10a6209485947af81c2118c252806500b2000c7ff902303ce0a5425d900b1e5600dc461400389ae01640f8885300051d3e2319087052a3c2a001c0e105d61c3c37286f9000601c2314c45f019602e4314852d290a01a4033914521ce45442e985e9125d18a6006806905ba09842bb845f00ce019403180590042004c7ea9145203a439c88c84d708c607c417580e1227a214c2d4870f053e1c1495f892308863d9c16084a5100500360318ef51e1a0b74130862908be01a403280631dd63c0475c84d703e2214c0318e6d00ce3b740328eb900d23c0402c94850e223c244878ecb125e0394a7a800d126d18a678682610a0315dc3d942dd85ba0a647ea436580d23c34170c3651fc10b7613082dd0532121216ec30f0aee117c06580c9018e02e4034806700ca140414c86670a5a16a410581d7236e08bc16a83c105ba0b840b793590c52406c87290c722023d94828803704760bc406b923726860d7ca0d462980ce019426b901d21ce3d9c881905303e2020406b874e8a030a642bb845f0196032405c8063003a004c333852d0b52075c8db887b078a0f040a794a926b2235c49481971d7d12160348629228a101e232914c86c3018c7658f050b3624aa130c361080e121413084650a021ebc14c914c8f5f032405c806500c61ebc14c81910cce0c9c38cc01d00260f141e481468dfb0a6489e4501890a09842328361080e140438c914c8a030d84203848504c2118c06480c700ce01943d785a90dfa426c81190eb1d92037c0ba81e3100e0bac962835f22a614041f486d107660ec48b3905b221a13642e98083047e20ba37ec361080e121413087af00ce019400e80130dfa3ffc80e9017201a037c1ac829505d6402c01b87dd1d7a3cac16482a7078622240a342a780ca3af47958067201a0bac06480c700b2007ca6082b71fe6404c0f081b910720a9c1af83e920411f760328067201a08ec06f80c700b2007400983c1079253040a38ff302de020c0f092b10df24944426870e8dfb0d8420384850f5e1f7422f80c70042004c37e9119210e0d6414a80df02ea078c86092b10df21bfc3aa8741043a3b9c1e094c1209a110c0dc84bb1ec13b9e0da806721c63af41e58f61074206e482683b721fe0bc49fd46fd86c2101c24287af0fba019c07086fd21ce41dca7b829503c642cc01b80710dfe1d0410e822107ea43a477383c107663af482381b91ea13b9e06480c700ce53041f4904706be48da3d7c5a50e22453a37ec48504c23b9c25284b51dd212ec16087af0dfa021c7ba4ee99dce101c28b8f169247004c00f835b04d5223612c834f0b9f51dc2e747af85d6129425a86fd1ece3d1c7ba829509a220947a646fd85d6038403280590066027438486fd0e9a01c4a7f8175052a41c411d88c302aa09c2130c361080e0984034871922890986242806500d2409c2038361111a1694851817501be45143ee826122c200e4038806500d2409c2d290a303c605d406f806721e2032c06480c70172016401086f90dfe1d0410e8221036a0a6489282eb100e0fd41af915707e24aec2c1936722e641849b981b922d23dcc25b849a84c301940349027080e0d84242888d0b4a428c03390f1228a13c420e829508d243543d787e90ee20a64130912491d723ac189892292b3256418988fc9db300cc91b488d80d2451c3d9c7110b511e468a78299225512162038361090a18a438cc5af0e23061400e801306b2075c0a3462980c63bd2242c0631dea101c787888d0172117c06585290caa1694063806900ce)))) (q (q (ReplayFast.packedGroup 6 0x47c03280631256219435b818b1052082c3f085a282af24dc1ce886481930e7449b4001801a047c032806304c200043a7401f81ca1b92000c26103a604bc006845f00c60734782846109963bfc37f801f0e0200040f780c91df90006081806300b2055c8ea871f0102021c000871b1d4a3c0c25c821a8193018c0f4873d1d85007e031812f039a3c1422084cb00ce3b7406480c701720d7c1b18efd07e21afc2d392bb003e4d9c76180830e4a07a438b8eea8e4b0a640e9471780c63c2407486570e2d007e0068063039a3c1400f812e8883074c09781cd0dfe0034081826100c63c1426580c7017208cc22087010dca018c0e68f0503e2538449546ff80ce018c76e82eb0dfd1c0603180e90dff0a6477544418102020c75281cb1d850736031812f018e02e40068261088208cc22f80cb0a4e076475281b5094a13c410581030dfe3c1c2bd855d039a3b0c0f492ad0f691bfe006803b020608dc49588ed0e3e1c1c04d80db07fe168c3f0879a8883040c06380b900c6007400985990b4a3c1c0f884d7046e219439382290fb221ec2be855d035a3b0c0dd855f1d4a3c0c25b80aa84c3018c006811f018e02e40b781711d960984117855b124204a41e388b285e319fc343838884c3117c0978063001a047c0b781711d96098478280c7017208bc00fc1b50996019c0318edd020603240638059003e07640e683c907863a9476182b7010203740f48ee105e24934a0c93111df9098603180c701721c4478194ed0b4a3c1c11781cd04c23b0a0e9c00d00c6074c22081731de91106032901c83a7018c006811f00ca074a11fc1e302b3040c0ac423783e20562097cebb001a0194034812f203605cc031811f03a7063c432412f80d20a64892845f046e074c0068ebb006a01a4010801301c21bfc0b98103047e1ea4175929f0df21bec38092510e361db414a90d5047609cc2e88445018e02e40098545025e06d405482c106321954117839d0bf1086e05c8021002602ac22081b504351c460108013096a164c9e38440847f1bfc0b980e1006a117c03487a9253e1be437d871d0e0e0a547b98021002608fc2528442847f01a400f809b013a06ec31482c1058a08fc82093ed216d1bfe0348065204d102605c8013081113d6164823b05d613d438487470e9a50bc138834706be0e7a27ac2c9013108fe034806520124334081935c846f3aec034800d03a608dc11f441f86260ffa11bc299006a01a422f806700ca3d14070902721e205cc081929f0df21bec38e870726ba455c11b85a50e7a45c420f9060846f01a406580b90a4e08dc25294fc883f07b40ac423fa2c2119c8b741d380d2074c846823f0532420a1d2c1ef1d4108fe006806900ca074c7fe810300ce41d4846811f1d7653cc063801d253e0bac37c87550e3a4d74849823f036a0e947a1903d285a06ac83f83a127fd0e960068ebb03a601a4846823f036a01947fe8103023e53cc0339075253e1be438e935d0e021db417580e10172004c05482c1062e0fec3ce80691cfe1af211fc06900ca3ff4081811f29e6019c83a929f0df21bec38d870701c200d422f812f0a8a08fc85083a5212e109c20f809b1e860a548379435010e214425b909e874b01a401080130882129425d809b1e8508fe034845f0042004c2788467088a250210dc545025d074e10d85af04363aec006817701be00d408f80c9018e01a4033873f03a60e9404881bd047e0774148885709ea43bc82f839100e248dc37c836325be455497c9404874b086c39f81d31d7600340bb80df006a0324063806900ce019402c80710df21bfc38e92df0e820e9438890ef204a417c40881b7280a1c941af83a107d24552388cebb001a05dc06f803500e21be496f806900ca13d4433839707220e7447a88b71192250c19587111fe251440f08105036e0f3c0ce471182ee037c01a80710df21c7405c806900ce004c08181e30e2206d40db80a9208a0f049ae882d11b50e9610d873f03a63aec006817701be01a411f903d1ee2078c27a821c83a73aec006817701be01a403381d3047e078c1d28f4f05323d74403835f0f5e0bac9628f6a8f5f032406383b307d11cfe10d8ebb001a05dc08f806900ca018c8a1818909ea219a1d2c00d037a074c11f81e31d7605dc06f8035018e01a4033801d052213d487783a503560edc1d9910f22aa0bc496243a580ce01a487781e302ee037c06480c7003e0f0c1e482b7221e0bc4962924926224552148c1e301be1c4211fc00d00d2019480d90251e5213d411f41d3818e02e400e801303a653c4054423f819201a4032801f037a21fc1e183c9056e227c80882c5058e4054148900884373aec006845f0196032406380b900d2019400e821b03c607840f281e71fe2407c814884f07660fbc0d5858303a6149c29684a5047d086e22f80cb01721cfc29384a50a5a3aec006821b047f199c32a817701be00d406480c700d2019402c80710df21bec380871d25be1c1c3b687af1e523d74408881d06be3dac1f483b3074247a479b421b819602e422f873f0a5a149c75d800d02ee037c01a8013003e12ec25b823f00e21be437f87010e821db410d83a505c602a41e3826a874b199c32a80df006a01a403380590cc21ecc1d290ed21e60bbc9b943a581be032405c8013003e0bac18c82c10152532c0e982b70749) (ReplayFast.packedGroup 6 0x43be40d824506961f2433c854ca1db1f242a750e597f62ff4311923ea1c3106c2e34f3789ba3cda866c4f910a1431e26e849ca17f094c8e850b787be42ce35486d6913322642a6451d8a3a169a850c69128d21aca84fc68f1112306284ccc35114630fa84bd2751095420e30c923ea10316d493d507f861619a283ac09126f541c65ee8e9717b541be25a84dd0aa614ec29c84a2a0bf1a8c2f15059a3ce0d2c1958c54a09708541078a10a08b13742d350418f3e504a819c4a309ba1312814c2110435243e4878a8ca04b033c1f8501f811e154c2aa840d25b1406e0d680cf094540563fe879f295940460868146a0171a2c3468c34a0134d642d44feb896a19a2461c0db1185246e000891a9fd3000448c48e78002239a7f2c68b0d2222ea7f1c19727053f7e0ff83ee9fb700ac00d814c9faf489c61e4fd38a2a034a065c02101953f3628b85a69f931a741ea86c49f8f1074a5640cb8196128a7e0c41b09453dc628b8f709f7f0c743344fbd82563eda7dcc24b26293ede348944c9f6b0f4c94791ad26293ece3e487ee9f5b13a41828fac9f631a9c2f14fad857e00b42514fab83fa044c0d64fa781f614b23b9c77328e53e867328f851c693e6e376920f104247b49cc4941928252727ccc215038d3e3e9c381c69f1716cc81a4f89a74a3daa7c2d1a71ed53e0e29985b306564bca7bfd1ed069d3df6095812912e93dc619086689ed714cca4f4f438a66527c34a8f429ebb47143444f5b8d424cf27aac12b0252258a7a8c12b28e61e5c1ff4f4f842a52027a5d4211de9227e0c48711138a258c44f89ca9e8747d43584f3789d219a278fc72303213c6e8ff83fc9e2f033411a452f8b4614bc35b4f13a706092c9484f1187a633d2787c12b273d3c36196943a9e1746547504f038bea1112774c51109893b9e28a843909893b263488e969d7b1fac3fe4ebb8d161a3c6084ea18c3e50aa741c1f501a5284e0c58711142a489c5094e7f8d1e04ac4904e6d8f06461a4a1c001116125069bf922692471a5c3594921848a0d3a487c211139923d61bf86ac85bb0b742a748ed842a13fc10d48db842a070244fc12b113d0c061238301057d235e05e80bb057e00a40d548c98d421b5a45bc1f50465228e3468888913f3ea47f3859b1fd1226633c834a911316d49da487f8d1e04ac9ed486b860a193a3c8c2150f21219e10a821a90af01549ad4855840a05b241cc05f107108de06c823686cb1a6c1b248539eb63d2a428c42929450c6e074831a8e4f1a143934629807a18a20d0c1ed0341213e11485a8909b0bf4a1441cd840207320bcc1f702f120f60709430905b0f5490a482583f64cb208dc2010235007e181801e903f08049b1481d8c124772408c3012321200e026826a8fbb17a42fa84568fb3127c24e8539081a1562002c5d300091ed60d185728f67020c04293828f5f13bc3d4c30501a51e862dc93b48f3713f42ce4791a70e070a3b6c259059d1d3e21693c48e8f068c37e473f8ec61a4435e473d86760e02393c3bd078247721c3c0ed070d1c9634383848e4705ac99181928e3703c405746df89d20c14305864c800b001436f471980a2053a38bc42d28251c567d0905682af055ca20903e8e233e0c77a44f59bce10b46df4487806613d208dc11b090d056e391815a8e1f08ec17b82708e1b03ac9b44701808a042c0bd81488dff28d451f842d146d1bf629c85708dcb08040a846dd8d1249b4325c5c1005d17762ee94cc8c9303dc38a457f848e1e8227ac0d7254201c226bc3ef268a0fa21bac5c30922183a124c08f00ca0df41ba82490d12106c01744098c92034432542618c3e1b14422877d0fc60d9c33b85d683a7013c0544109810604240f4924a82bb012423b807e80b31a5c02c412f8656469202cc5b329721ac2006c5d329ad000606580b900ce019422f800d025e074c00084d7006a118c232900d204640b420482991e56405c06b80590a4e521425290310ba60a5480586290e1a536202cc06500ce0004097800d03a6135c806806308ca40b423190230532405c2048f2b01ae00d408f8059205e16940c58fff052a06f40bb926b2016057481084f507261eba02cc5770b52135c0328465205a118c8118299202e102479580c701720a5480582c900b208bc1e4889880b3019403384d7201a118c8118295201608ec22f8465205a0a6480b82eb08123cac06b811f0e2240ac20284d1010e00d402c816f253e1be4387826103da4f1c4278ff289af01940318eb888831c243a3825e84c3016449088530dba0e5c09188b2846f00ec38c421ba436168a0e6c56d0359007e1d891ba8007078c00f4001801a040c0e9812f00ce00042328173000643dc14c912901c24a7c17586f90e3a494414a90d9267608ec1af8273046e21ac8bd4003801a00040b9811f00ca018c001874e82bb018c08f80650316077442b8157837a06dc79c4003800200340b9800302ba2192001c1570b4a00340008173025e118c03390eb22ca1bf40018ec882bb003408f81570b4a082c2cc845f025e00040b9810303a601643888409039a07c426b82370192214c47687270fb21adc2be857f10561e741fd83ff07aa0f5c1e980e102b90736097800d006a074c03390f91ef245e43c88081080a4a7c37c9435052a436a0abc00d000205cc0e98157001a00040b9812f08ca)) (q (ReplayFast.packedGroup 6 0xf341f1879501a60fec28d820b042a16ac71e47678d1e2fb430c90b7296a1d9c46483af076615c42988abb17352fee75e85fe973748fc6a1949118c92aee85b94b502561a3c91f8dab15762e6c58e876f0b721ba6195869f0dd12c567278caf0b722c54a3947678d1e48fc3b34bed8db21b4c33f83b30ae11d9e095868f1e1e1d9c6574af7a96a2bdc6198c390be630fc02c842b0bea2fb257bc68f296a11f457b86af0d421b4c30c8bd9a47e2fea57bd0b7296a11f47e68af697771a3c376920f10421e7c5dd909f18692bde3478af717b6248c5ec4af798762bda84fd4af0bea2fc261dc68f241e1e7c37688210f2a1adc6178c351876426410a93e905860ffa57bcb0d160a2c1c3a78af69b970f349114c4790421dc41a4867723391c5e2f983c10e2e311c6e58c04a10751dc1a74dcb9b961a445b18ec9147e377a623cc131bda2dc45598de0964f085c10d4a418d560e12436c0cd045d1f1634787c48e2f21b459383c114822ffc1e18a5b14862bbc12c8717085617c45514bff87862b8a520c86d164e0f045ff83c308fa311c52082590d1e4202520c68f148a291c91f86230bca2902623c68f14be298491f86230bca29625ffc3c30be62b92593cbff164e3c3c2f98e18986302440e34b2787822ffc095868f08fa30c46239083241e205c8f6879f0ffe46b409585e728e62c9c8c885e5163d420e623812b0d1e11f4907881723da1ffca398caf196246442f28ca89faf145c2d54c4782561a3c23e8c47241e47b47eb91ad0be62d0a7ebc68f102e1ffc907879f067636ac2f985e796b6179ca578b54988f311c2f98d48988f0cec23e8c471b571a3c35e8739241e47b4095834f069619dc9da82a1058e0b0c9c791af032a0f341de4c478be62e7a618cf0f17ff1edc60e4bfd861e46ba5ddd2270d6a2eea5f9c32525a11ede23e87b717e61a3c91f920f0f3e2ff42f394af0bca2fc25fecbfd0c4630ec2f894af17d52ff62f98c4697e72ff4347920f0f3e469c2f394af17e52ff6347920f1046469c7eb47b78d1e11f461b88170ffe4644618910f0d5e1eda5fac27f25991ede3478c371d2e30d23acc2590b722aaa37fc6a10da502561e086ff012a42dca5a87590f6e2ece5b58de31902376c565c2590b662aaea3c88888f6f1a4485b847d0f6e2aac557c691247e483c30c91ed0da61a846428ba116dd2aaea5a847d1bb22fd46ef47b78d2252d43db8a69a41e48fc4118a4d8c321b4c34986b08f6f376463e869f27551d6637f8095216e52d423e8c0d1812302c5d9868d0e9e1d64608474f8d3e1a34359409587821bfc1e190b7296a02543a787b7155e290c5748a7315c610b451ac2590b660cac9e585cc8f6f11f485b83c3296a1edca5a8a4d16c216d451a8a691562096419586a115960d22526c68f15c22fd457247b78f6e1a3c9078b6123da2aac51a47b795c229c434f8f908e9f1a3c1e18a4d14b6455452b40958dfe42dc1e080950f6e3c3c3a74b21896252842e6474f82561a3c23e8bfd22020914a398b21012e1d3a5fec5f31ca51ede1e086ff012a42dc3db4b15a96e1dd2584c25916312b2e5658774957751cc58e47b782561a3c35e877728e62c548d68c8c812b52d423e809517fe2c246198c39085a025c2d984b1213e1eda04ad4b5074211f404a868f296a2aec5b08bfb986230d45fac5b9102e1a84565c7ff0da618642ff4abb98022fec3acc6a121061b4a04ac68f0dda20843ac8095244e30c23acd22717f91bfe1e183c10dfe1d645278a37156e2aec559c691147d1d661e086ff0eb22dac6d580971bda303423e8ddb0d22206c3dd84b1085235bc76485f11bd51d6637f83c10eb12ab602680b08eb311f43ac8ab30d222ab4348847d102e1ffc8c88acb147e377c2f28dd895972dbc2f28b689567304c6048c110d1a48fc31185e518151d663458759275a2ab65b88de1147f096484047598d162fd46098c090b6a48fc90786230f3e302ca5585e717c11bfe1e187590dfe2b2a38bc68f241e1e7c2e685b30bca2ba237fc3c107861d6443686ff0d1e205c3ff847d147e1c5c5738ae52322448a51fc8170ffe11f45588ab32322179455646ff8d1e28fc37f90e495572aac5348ba184b2222619583488e2f10b4347881b241e22243dd879f09620b1c38b475987821d645d08db988fa36e23a7c68f0e9d44062f98dc09c171064a634db982561a3c5bd8db9012e206c3dd84b1085a382a6dccdb91b7b09644904ba188fa44025adcbaf23222e9243fcdc51b7e205c3ff91908eb31d641e08f0f16b61a3c40d87c9025621fc34788170ffe1af43bb847d174246448d68dbb0bca36da5d0c6bd0eee36f25adc68f102e1ffc23e8b5b16c22e845cf91910bca2e6a5b0c68f22a92d6e40b87ff08fa2d845af91910bca2d6a58ac68f162921fe04b887f032a15c4298854a9b7b36f48d6c259069d2c5658e91551629469e3478e96a32316e431185fea2ab10b4872c5b52069427e3cf85c8980710b404b84b0812b1a3c04a88888eb311f484f83a11832300c04ac42d0d1e206c907923f0f761e7c17a84b10e2e025c04a823d0eb24fea601cc1908fa1a3c60190e5241e1e7c2f394af17bd44b69e686bca2471794570511f89d2034a887c5e51869441e355873ca2031a3c5848c3317fe10b404b93c4a1f7000446250f389b61d923b9c3d50ee5) (q (ReplayFast.packedGroup 6 0x295c25881c5012a1d1c29c85710d1611f443c920f23da208c3cf8aaf1146489c1508553083a10f4a09901f04a61bac1a08af984f6170412841c5838a2be4345853916052be6345920f1046489c6a194b51d2e352a0e2c68b0a7211f4907879f17a23f3434585390ae2065452d881b0e6e483c8f681c511b60d3c1a58b910cee0b1c9da44b1812a1d1c258868b241e1e7c5ec8ac6955f3b247c8918d15ce1a5ca5a86ea89630f0423e80950a7215c40ca8bbb155e12c43458b0289631a2c6898b3d1036025c39b87bb09612abe3458095241e206c3cf87370f762f6429c8571032a11f45578db317662e4252bc68b012a14e43a38af914ae2c0e2da920f0f3e4e9c2e44af98782025429c857108fa2be45818bd70d1648fc30c8bed20e12c0e345920f0f3e2c0c5de8bd98a722f467e38552977b3f346164b038d16206c39b8aaf8a7215c40ca8aae95f31a2c0ca847d1776206c39b87bb16062abc5e88bb315f12eee822849d005a008400d901e96072c0c5fc8bb3812e12c625881c5172b107408f8558966b51e41a7487980021dfc43c4b158d222bde40d8737155f236c52dc11f0aa9227e3fe87e30bad1fee29c8055033b01442ac40958be6067404a83c1181a37ac7648ded296a42dc57b47678d2244b2359c3d5235d127e31191910ff650aa04ac5f3033a227c58a80951a3a067485b8c5f296a346c2dc86991a320f047968b34812b227c58a819d012a0f0485b847d155e42dca5a8a5b093e11f434c86b30c321d9a359c6d901960f345ca449f893e4cf434986910d66373a5cacf37061e1bbe37786b0962b2e540ce889f162a37c4348847d247e188c2f48de6962b067458a889e972b067444f8de11d92377a5c4d41529592c562f4869112463b246f4489f980a06762f98095033a52d485b889f162a1a3c5c48b951cba32e47c18e34972b067444f94b5172a2ea634b8e12972b1a3c3594b899ca63c3c5ff4b15986630fc61c874f1779227e04a8b89113d25262998dfa913f067485b94b508fa227c35083c30da6186458a868f247e1a3c4a4812b10621af43fc87770bfe51cc2dc8ca8962b1a8436986190d5e52d4347847d17b1227e5d48095033a2e5444f90b7296a1a3c23e80cb0c320f0c91f894902563c3c58a40cb89461034065808f0db20f841f180d30a3619a407784c4913f42dc34780bf019e142c2748f370db20c3c1e683c305320a6c11987230322052c8d7889e9753067485b94b517752e6e34786ec972b02540ce94b5216e127c7ad84e90db22eec250802b081a106400d8f37172a42dc067933d02da1a4c7ad80bf0d1e28fc190829905362e6c0c78235031e1c44359898a972b0c3c85b80cf267a05b41e686931eb60a6414d8b9497370f0c0a74b958d1e2e54105819129aa06443888f91143d2e5678d8d24972709648e8419d8be606725c7c42d085635820cec19d012a2e225b4c1290a9506760ce8095078211f45b48b93172a2e3c7244b959e8638025c9c68f1d2e38d25b4ce550d1e31045d48b691cc92e3e3478f431f4106762f98095033a2e262d3887f89ba21fa5b5c42b0f892d5e5228a3f15c92c5e51f8b4294ab128c9b6801b070d1f5e02a84448c57188c34d86c28bcf14cc3e241ed84fe441a0cec3c10bce025423e819d03da18ac3478ec9106247dc7b583c315bd18ae23e868f1d922e3451f8b5683db07b4347862b1f0a30ba315cf43078629520f6c68f1d2e30aa0cec47d162e2dac0ce83c315e90676299868f0caa0e845c4923f11464284907883105ea048c41191f70ac24dd426d81ed033a1cc43eb92270c552e261e18ae696d71a3c71c8e31171e2da612c918a962f0f0c530487f8a2e127a2f3c5e7012a0f0460e812b162e11f46dc8b690a2e2dac43f4b69962e2da42d38b6b8d1e36f45c48f8917292da62d3887e962f1a3c72a8dbd175121fe7168f891c791ede21693d88be3025c0e345e7962e21fc1e087b7012a17c47e6812b0d1e11f45b4923f241e20c431191ed0f3e1fe48d6847d0bce17945c98f89170d2da6347847d16ae20c43fc91910bca38ac7c48e3a96af1a3c7208f851c5d17c658b83c10f6e17c42f98e5a8be31a3c907879f210252bc12c8b570be22eba5b0c0ed01512c5e78787b690ff1edc34788310ff211f42f985e91e1e21fc5b08e5b2322393a4cfc127133d2bde5b58c0d1bb6378c6408deb04b21a7c9464aaf955e377a55dd4670a9d29ce12c8e7e948743b43f747178d1e43ba04ac7171486025485b94b507822ecc3488bed0c3242dca5a847d14e623241d985710a622bdc1958b69157637642dc8b1696d32d9c5b485b5162f1a7c5fd4af788fa2c5c55d8c7c94e711f43b3c76714e52ba60d383e30ae22b8e33f86d68ecf1a4455d87671bb12aee2da82590bfe4f54a2b4a7396ce2dbc5b485b5244e4dfc2ff4a5b990a2c5c63e8c7f0b6a09645cd4a43812a1c5c5f68619296a11f46068c0b0b7217fc3fe8823296a302c91385f31821025638b83c3216e52d41e080951576296c5218ae315d22b2c5394abb97da18641e1847d0d1e52d491f89498d1e2b843b3c5b92479025638b809507822bdc23e8767216e122c04789490be62aea5cdc69723392aee09594b5157609647878e5d197251cc3ba87ed27d12aee8508ba6929304ac5f68639216e3c3c6a289491956394ca3988c90ee2) (ReplayFast.packedGroup 6 0x4c460fc83ee98a70cb41958c52a5ff0f4c75052f989f2109c8b14021802600840318069088e11ea974c53f09392cd612c8b34891313049b6848923914b8619582590b9f173c1a452df834615d296cc67f0aa54b4634d8e14a59f0c9c14f52c5817a02ec1f852bb84f20e1295ac40b08b14ace2da85fea3d313a48f452af8aee20b2956c5331a4149de216927698872eac12c8c42a3bf477c8684c2d862630b2950d4e70d894a7e1ea90971f914a3605f8596a5130f5490f8ea0a50b0f54a06527788563592935c42d24d549d69f48d4ca4d710ac6ad525d8a66373a92dc61b1819465e28c850901a51f463e8919697672ecc2e5464b8b7e192a58bcb17005d494e2bb86d8a49b10d42ac5249883a156a6dec32b1b7948f61e69200a46f0994134802e8ebb1d743ca52338d3232328c6c68b281e3232840d18d2305303634686ed1062420440587f90cb60b0c6065015a02a3032917c6190db5488e3468832a42b085c9004ebd9d7a1dba404d2b30fcd1f56a3e88088afb02d43ea857ca4171fc43f4879d10160fe4796865aa40b1a34a0651f5919244042c851e9811e4ad2424c57724f91ec63d887ee8d8f212436351dd89fa086a8dfc6ed0f2a107a6dec2591b7946b608f8a3ea34f1a34376519d8af227f2606c5b50c010b3e12c8c0d059d4636a2b87630fe1462e12c9496a2ab1a4412c912da41e47b43cf9123869219dc2e5510fa59e197a7c4c31323123e241fc4bf98626503437683cd10162fe48fc5107a4261e5e3cb834aa20347e427788c8a1df139c2c850ed89d2382c2514fd38a0e3f4a850c7d10bfd3ece2a68fb32959427e0d19460a13311fc2565071825232aa819c2171309407e20b845ca0371a348404feb89f612b27e3c04b02990b7609482dc9f4304a455d4f9b8de246227c8c68f2745346668c85749f131bc43cc4f85819e149a7c1c6190aee1bfa7bfc11702d13d0e1898f429ed71a9c36a452b819e14aa7a1cec9235e3cb630c83cd23f1203e189880e9d930c4ca2d4ebda3ee158a409c7e110253a5e2bb83cd1191395634d8d7a9c7b186c5f64e39883a1f12718c577119138b60948a3e9c2702fc2ca4e0189ce12726f6c5770dad378e34086d49bc315dca5a4ddb8252278a6ded2e90691098634e82609b7337c46f5922f1bcd36ce044808f016e0314a2748638002218a6d5d01d21ce3bd488c8fd522660bdc1b1817301c24b8234bd3ab0d2a1a6434b8cb69a8b059c1bf4d4389ce13a437f4d1b8b72186c3004d1989ce1652689d09522b6166c8ae4cab865628fa1a1c341068600ba640d033098531f626180f10a59310617d82b8987f03442c84c3b906247dc8cb4c39881a1272619d21f0d8530be27e945c97eb1aac5fa4c2da9d21b12606cf7f0ebd2ffe30e85ff0cde1b125fdc21514aa071a5fcc6190cb52fb6189865a97b353bc40691888dbb1a9c36e4bd7a3fe0ffa5e8c2c9069d2eee12c86951775128620684a0977b0c4c12c930c9777311c9474bb38ce64f2a5d4c04b01512e562bc927c812b025460e80950be62e54a5a8e1917523e425cac09517292e6610a859e972b386c2f98ec91c312d6e09c855a94ab1a449c34a4d863e0a7a51fc691240921fe34690e4812b17cc04a41c5824a083c3b94095838a21fc04a40cb8d024cf204aca4d184207140658a55216e52d45268095078612841e0840d083211f45ad8559023e1a449078a3f23da51cc5924a55949a29546104b578b72393a065ca4d184207145268a5507860f0423e94b5216e2d6c34883a1247e1bb430c879501961b6479b83cd061e2d5c51f91bf172e08541fe4b5b8d222b945cf8e411a92393c65782150b721bb490793b50f2a47b41ff82c311112c8612c8766962f1aac57bc5c10d1129565268a5507821a4423e88170ffe28fc2f48b5a95a3012c07780a8955f15e47024a559c1e293652a868b08fa2abc37688211832293491f4aaf94aa1a2c74b8c2294d31a2c7cd4a55955e29a452a83c30d16483c411928f15a12abe52a868b07860f0490791ed10462aba52ac1c515ee071452a887f878221fa52ac09514aa071458b8a698d1611f45344b1787824eb458b8d2f08fa1a2c91f86190d7a1e742da93b5054206d410a920b07fe0f341878b211fd6154a590c6870a7614f480d83bc962f1a2c51f8b9895ef128420684190aa6025252ac47d14aa1a2c40b87ff15ee18642ff8b158cde4eaa57bc68b26fa1b4a52acec91c2121fe43f85ab208a295252bc5390aa64f1c3c8c40d0963014c22141c5812a1d1c1e085390ae2071452b86910f222bdc5ab8691162e14e42b88fcd032a2c545cb82590d2214e490791ed0f3e12c257bc0950e8e0f0429c8571038a295c3488af716ad2c0e10b897295ef025429c87470ae21e442da83c1038a295c23e8af71a2a2c0c5a14af7812a14e43a3857117761e442da83c1038a295c23e8af7172e36d4581c259012e4e9c5904af78a7215c40ca8b148f2302543a383c10a7215c40e28a570d222e7c3c88fcd1a921d1c57286910a7215c40ca8af71c811e466a48ae5032a2eec6dd87911c81295e0ca847d20162c3452b8fcd14be30d45ed900b185e483c40d9099042a1e7c39b81c10386047c1638559083a504a52bca5f17b606545dd8c01185e1e4604b879091470e440f64879a106504a258d413172a0d3a0e2c3c1012a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac1c4555d865a0a8c1d6555b8b7a1842a8dc61b2a365272aacc5bd0c761842840c2a32101555e1f38166aaab10642b484a2aaa74d0c017540587020e14101940502cd554634691ccaa9f15d4372856e976709645d9530580324c12aa6c0e125614b4e02580b0a07718ec37f4eb780b63ada7b0c32f06953ade02e80611d6d02b637f92d323f1010e02180ac901314cc2da842d0b9211fc404482780a6154a3b5c68f0d22263a2dbc5bd1ec1108e81d876b104d003e164800f000e1d2c38387450c52097c2db842320694f3e25b804b279d53c608681110ae14dfe28b84bc8c5b18b49b5521f811a0c14a78503b837a209a6a7c67f26fd331e6a78cc707b2319a002c4d900092ffe06b80728d8b102432684ef0dad19b618282be8cd719ac3ff85ff17fe19b490f466b908e205c33586c4a06f137c22d4793a30e0f3c3c94f418b4e03ec2d44f319e6206ec0db8f409e633cd40de903a9e333cc478c4f979e3a3e5c0dc8fa89f2b3e4c0dc8fa29e633e940dc8f94904f3cf40db8f308ed706ec81b465f904e197a220c03d05921104314421f843e1d063a0876aaa973bd40ba901caa933bac0ba9016aa8f00a40a35545804e110aaa1d343028d5506a1c82b6877707fc1dd9356aa7f139c93c553d840a155429e8166aa7715740d644118822110aa9cd439239554de76181751fe53fbe0f28fee88d711ac98955358176033c294553389ba30e2a98c20b0b5d54be0d5952b802e54aaa96c33307513e0610081aa9d6b08140b54eab9f023ad4755552b8056110aa1dc02d00560d149365235810a0ba4161923485bf17dca6942d785be0b5c1284113822650ea272c0450299104e272841308b954a6a948217042a25a2a94c9c704222a22a93c40d1c0154962498574a08b160c2b84c478b0241142b74bb3988e19bc5d94c47988e1ac2a91c05504d5548634185710aea106c700551f8542184aa8ec4e70935203632c880d0b91546e2538658aa33463c2a955179e6e18c4307425784ae4a42266c0e9099a48d2399c33326f60f3c39992810751545602a8f58a4bf07d404580fb24bd49ce0fa81aa8397072c0fa81ab003a4dc2373c40300821b9a0cfc0f700c6081c9394105820a07840cf424f85760adc127860e90d7182c435551381e2137425b80ab0036126a7c0c17702ea3e026e5cdcb0cd154463178610aa1f439c1b191329bdb0f346f654bb87a20fe29c4c5bd27113b6606b8ed8a26f15c419994baa26344dc2e991309083136411d8840aa1b11f4307550b825651caa84c32d075124ae20e84f108f524a6495893d0af224a2a83c12b147d209e41386b0aa0b05c41fd4eef8d0a19f41c24edb9db6174c777436786660f3c1b3475184761d44387431b85de0c6a11fc171047d540e05384c29f5b182c7d6462981b618a2805c691201505e60858178a3271a948c9412f8d2204ba461c061118544e602e9138a3ab01748ea536185fe4d82420c5d3108200325e8c6ed241e1e548f68bd107fd4f4e34793d2aa03049c9d1454b841e152aa7fc6a10da60c2c46454fd824a479aa7dc04500fd53de35386470da953d609591e6a9e716242d554f181f64a1aa76d22523df47bc8f354e98626482ca7754e781f6169a1fec31307f953863458922a72f18dc9cb51fd891615ba2a5c533024e152c8fe9224a9b7160c2d547978f2e50aaa6bcfd51dea05cc80e54c7809e014c0ee54b9817a02fc32754b78c2220442f1483ba23243247b3883b21cd528e044808f0985527e045808f0ae90a0e1c182830711525e0af8384a9230e0ca42c27d1fbd02b607580ac9d6b05dc0b88eb4a8fb1a1433e8382a5a309e4128472b8e561bea34ac69525a151e6299854ca8d315dc2d449a187a62682a33c20707dd518629c853d2455516e05e8f16a8a3014c0a64cbd997a3552a1ad3cd0cd14efea1e8e18a1ff0cd49fc50fd85464efa860c633289a19a285cc6330c210b2e15182ca893f11fc24f50b585860fe27b0c62d0c213d4e0fc93f70469214e42990fd1ea60b2485a4f59811e50d27a6cf4d21fe3d8416390c09e9b3d3416182c91eb13d367a682c521710bee17d82baa89f16542b9544d85f60bfc308544185f60ada7c2c0bb1f0950ee0fe8166a86f090415e5435881a00ba7ffc40d1e6e126a7c3cfff1f523ac40ba8f869fff50d475c81771ffd50d60b881731d9550c620c849aa6a70e149a98380955f2abc6fd528d81764a3275dc6911d7550be1858652a85b13ac22b53b78d3a4eda65ecd01079e32f2a15c3d307f550a6899914f0d824542a10ce010ae9506e92e8dfaa833407477a911921ce201c847519da33a3f629dac6ab27961a229a2d3452769215642a8188a82b0cb4a1e5109a23a433c1619108a81334741e98ce2a80b0e149ffc1170d114fde05e80bb07dd4fb630a8633056d4f6e19b8339005d4f2e19e93caa547013c95153d5840a06429e6c0bd017e194a9e5c33f005d4f162708526a76b33241ec8c68a73f0e149cf8380a74b15dc2b7539f8606080c1f7539999fa188c67c539182be0dfa09ad18f005e04d42aa5383814e13029bfc6870701313e1e983d5189d4dce11485aca33b46748105369a2664d9e88c83f5211d4d8e1e983a6a6b70f3c4e1519d82e63bf2660d19d13fd317e66083d918bd4d161ea83d318b54d0e08781110d114cb605f80cf0469) (ReplayFast.packedGroup 6 0x130402780ed29950d9e1b38757230d582605184889f1f3e3c8b756079e8214a42d341c182560702ad5c43f088a013c26054778b9651dc1a65283865a56aa730ce611cbe188c7314e618c3a187c72e46659cc2399c30d8e648243138c332400f8476017c164803d01021d2c00787070e8a1b84941825d0662048451f55578d520e04aab8384ac0b1a343478d6aac0716f42e082beac03124caa785410292014c02594a4abff185430795fd860a19423eac7d50cb1400630f880c9e4b075c1184afda0022bf479255fb81f208d2afcc2b504a10d36196834cabef0e548de55f5860e0a02af9c3cf24294e2e0cb820f079e48949c5952c9e173c2c3f355f1832e54b2af7c125195556162d99584abdb186432b95ecab0b210c42287e90fc65612af6d4950db557ae2fb8b48a25b1a44896512384b21fa43b89122a8f716c4337947b0c2157a684286832a49579e21593d2a8ff0e74a3f50c383ba0f0ca3050afa5de185241dd3691075401685790c306c64012af2c1751d492a1e0928129150d578ead385c723d600640a345cf865a173aaf0c0f9045d577e35385870c8a1b4aad4c4e72b5157760d581b1040215ba807c0531fb61112800c09115fa4004164900eabb7105c22a55d9803200a40a44c0b860e4caa436c0bd10d92ae60299320932f2ae460581270256265a605c9f3024a302aaebc0ed015d57560279320aba71a9c36b52dda5ba1b5aae8d1b108f6573e26e849a9da3021c76855cd816e030411950ff8546346a47dc397027e1554343853b0a7a23ea58bc33521fe2c5aae5c10d0359572608681f50359571e07680ab809602aaae2c41708b1570e6278c60ab8313ec88755bf805a0adc15e830506e956f62499332ab77171484255b989fa1962adbc62f0da956d61e795b3841e502a904c88924123f22992c633264956c621e8558871b0cd41c6813b06b956be1079200808f0144023818eab5b0b941e08fad098156ae0928a3eab53103425155a78056006c0a34c0f981e049c0948a5c981f2af40928c0eab4b569455a8125180d5696093812914a5568e5d58b9709fa2d7a88fc08f00ce0c2488f5423811e139ca1155a18056126a877c20121dd567e100922aab3b19fc3438382913f46442dc889e9f1f3c442338f009cdf39bc7c742c581020ba41628764901b16cc40644118822183aab4d44f2ad2034aaa5d54b211d422630d8658a10b124c30a507b841e0c4c84290890bfa41eaacdc4c32b3303c405454558d1e5152a13caaf0d85274e342867d070126e61859426934326844e983d507b226e23a8c10306c61d42acbc4090ca213a430a559585820c62ac9c4732aab12d4294500388ca400a039c275006e01ca965c4cb08c24b2aa19c1e728654a1e07e928684e30d8c13855338ae2128aa44c3c10afe0ef2a31c6cd0c121a229ffc6d30cfa183a943c2ff250d1996332852ca7fb12d47c253b1882a15629adc6112aa94d16276845ca48b080c0b6524181f24b5a08ac11527fd01ce92280728f5749b49fe400b801609c2229c4530ba61eac92094d8a007038c0394fc589ce55527cfc161070529ee25a953288a7174c20084d908a51e3e9d89508843f1e3c1fa81e5043d14161d883c92395133e07484cf0cae141453d83189e4f176ca314f119e223bfc23291629e2311842318f0499f73c446a44cc7998e33ec1e78cb699ef32c46a583cf19ed3c8e7918c6507b23312791c3d507a6315262bccc707aa0f4c62b49d393424d6c4e949a1934226da65ed34519792bf657e82c705863c9a57ecf23058a400a51bcd1d152204ac5ed4a2f933e27ea4bbc97715fa28dc0948a2e95fb04940938afc92ef25fc4af812b12ed108e78a8fc508463e7a7e2c3f508463f1227ac4f51c9d46be04291aea89f161c99e53878096053a9afc053029d4a860ff811ca0bf10342224f97a862126c1a286889efb08942d44ab992da2ae40948a58934326844d1499f9efa267c5304f578b7a417a797c69b2541347e08c81aa99db03dca7d4ce5990e33941e78d1e992f33b464b83cf1a5d23ee91b835c91e70064016844491d31e7494c489183264d7c0c5487790ee2242469c333079e50f23c9c2a306261e4a43bc87711f623cc47488d311bb0a8c0478089011a022c04b8f571e5e11fc0cb88dc82af055c7cb4ff7a70e48924a2c871128a51b449380c1016e008c00a88ff046a085c7fb8089011607747d48127110d428623f90a10ac148fe3418614a3ab0314060808f0116513a8d7c2f323a940f6346923e9e334ca43094797865a1e5a1fbc20f07ed3b46268948897af08545eb4e9d8d2246ba74dd03d1e313a6674d8ed11d320b0c74e4ed1858a0b1c7685591818603041f44edf86420b92767c08f011a185274dce9b1d9e0b2476f4345805a00ac1a24af78d4e2bdaac7c02b0a7e3e062ba8f810add4a861e992a12855563619881210695562e2f78748ab130c2c3085587942a13f44f4541781e6505aac2d3e90bae094c136829eab0712343074275847609d2ac0c677069155fe25b80f109ba14a2abec23b2af70bac1395579882612f2abbc4bb26dd55d6383809aaae70a0414f557182562a9aab7c2070b5155b60c5829d031955ae56f812b1bad55a62919560aacf267412c8a1eaacb2afc0948a5eaac730840948a068a3f147cab0c22d0b5d33066608a08aabf)) (q (ReplayFast.packedGroup 6 0x18c458954a91fb543c80e48b1818e02e40b7822f00ca018c0eb94d6871f239c47e838f0d4a01940338385065200041bf83cd00c617dc2f689111162244c346917d04a62ff414f48fd8be623f42fb88e700c6246c34e8001122e244448a8fc9108e1bc432d830f0bda5614489491580d2019c30c861f0c3a244c7ab8914923746f42fb891a91fb17dc87d48f99d66118c7fe48e791ce23e42fb88fc91f3239ca7088f8acf301a403385bd0c763ec247cc5ef11f159de3468f8aaceb1a6446356738d0e1552b38cd95287a2d3ab37c60f0c2a0c14aa050bf883a42fa796cf2d07f159b675a92f711915946b288658acd70f7cadb5669832e4e12741c08b1d050fce36983f2accf15a427394308993166c264566581820efc1f7466b8c3a19aa8d7c103235d195e8b786572249598e346868f1bbd59860d7811c839b00ac0e6565f8d1259762a0853f005d596e65d8d53079e33faac9c6832b25501e36a8596837700ec0dd9406a35f07bc8d756598b5e07ec2d356578aa24712b2ac6d70b522ba42d354338d4a1aea81cc0cf09353fe629186689fdf135c36c472b820a1cac0384fed8b8a0ab430841eb83d607a40f181ef207107ae7f681e103d63fe27f6cfef1fd936de40892390701347e2a0811c8f5f0224172889c82b707bc1b1815b04e1140e04687ae8993132407394330a050ee60ff83b91a3d36a66af8da9085636da531c0bb019e14b24f6ca6313da2a0ab29c5c30b8a2ffab28c4a70bfd593e04a92c8aaa7018c0229552ac9b096485d564b8cd21b4c07b847927890dde1bb95f4ac930c0cac456478b86126430b564580fa17e2b21c1f9045d266e60789710256266ab20d27d15e9037e0fb816c80e300d406f817700e1398607e852c800f4544864914d228a001c87346659cc21992521c42d148619ea84bd0971d4158fe34686bcac7b13040e984bcac77029c640563987922b3a921d6330b66490a8d6c32d235a156ab1bc691239958d6a9f85930b4d58ce2d994aaac630ab42e292d0ac5f1aa42c186d6ac5b01e414f54f787ca53dab15d5db0bc558a629e8146a75f14f49d75627855a17141285625879a480ab11c5b30a9310ac2a45465a8ca51ba938c1970f01498e0cb9576849751cc12595768f030f3c3c095768c5318a49319270aa8b11f4909c63b26d526ee00a95448b3f1f6c3ca8217242637b42cf44a981ba12a238eca7d024a26ea11fc71d047d4abe274849aa517065c94551ffa3fe50aa3b9c77328e6082c3b785a9232a4abab06c1f925b941fe04482e4945f0fbc17e907e87db137c1f6499f933e28bc5608125182557260118146ab4b00ac00d814ea9b30f24079822ea3df16a40c081f72b8d3af60cb812b23dd29960cb8ebd23cd1e260cb85330f1254b2531c9ed14c50c5e1318267005d088607283170e8208824f6d4d915260f64532499383d607a48104835ab4a27b40958992895312a42648834ab8f3d0411785a8a8d3082ca34559581da08ba9cac20f272955962999500933b2674ab28127024a30424cec9f912e604ac4ce53f3824a4fcaac9c11d0c95563e1e6838296072c0c56f528ba6124a2aabbc3cf2a5953661e983cf14f138b61968e2ca7e7083c3cb53b189261302315ce431c9218ac72651efa3de0702791c12b1e454ebe0528146a6bb07fc96e5337857e0b92989c28b06020b92965d52b1f0120ee8298f67037220ea95bc8d705c9486611d800f04e125964b28a85042e2a72877c1b90131400e0db942a9e4708543cb4cf79e4633da773c195275d1ec61e9950888d31ec42344bff826604f40174ae981f65832138c2f704e121ae26e9592905f123cac7480583f64cda090c0fd02411efe0198bfe8f5b13a44354105836e04123d4c1d52b8d07f60e495c8836707f40d9475381e255da2a4c68f0a910426347824480bb017408447218b1a2ba226cc09f1dcd102e20593b0899f1d2498984c08973183c30a84ed0f511146345869118550c6e2b690ee830f014490c4043828e052c02993de8017061c67640098e421d34005935c800f08ec00692510df21d4c3d685d309b24b2c89e80431ece002422f8451000e400c23b8ef4808708ec00692510df23a2c01e90031dea003c14d9118801308ec00687530f5a174c965913d0e9a1da417c825304da00248a584b927e6446414f80e90cae56540214009847600343a987ad0ba64b2c89e804f00121d343b487bf0e960be426c8061080a4adc4028ef5223203aca6980e90636133ca6c882f041a423a004c23b001a1d4c3d685d30102021c00489311ece452c42085e908be55fc8a692cb227a5556027840d0972110aa6cd1d702fe3f5480e803f02061b829f9c5d329b2494437c8805000e400c9f948058ba653643a987ad100a4fce14d8ef4a2871374aaa4f8f8ada472204cc0db27e60262392c67f0e493c467888f8f22c11e9e3d39142933350ac4cc928eac4311f425e46218622188432d561f8d1a4f42b0ec61f28b94cf62c5933cac37085c2cf5619824e3f72b0bc39d2379530e0b3919302d94c8ea6193230aa9585621985529f570e041c18fab2911514e0cb9452ac271b0432c5611a7be29ec96455018d1e5402b07c1ff035d583627189b8ab5f1a34ad7560b8d1a16cc8e694aa8eaf3f5c28b8225045a4e5c36986d90cd21aa417e83e91fae145c1e0809526fe) (q (ReplayFast.packedGroup 6 0x1cdc40b86f10ffe1fb46ae89031202357c30d96770c42496c9f4949d1a36517432d8425085e2d14129848305420a9418780e905ca0664048945509920f240e18a9488370934b028505083635a493584a6883714140cd841b0c0119ee2f68d6c8837106c6b346018a0a09340cd8d6f171e59dc2f68d9a8a0b09340cd86012c0a35ac6ca8d8508fe14cc6cb8831187646ac94087f9032e15dca4e8a9f0a0a364a300ccd719a63334668841b885a11fc4048f8327ad066e6ac841b1acd06660cc819b2495129e8728d888837581412684a7199e180421690e51b46205c3f6841a8c0336546c28533106230ec8d592810ff2065c2bb8a9f0a0b180415183c9169d129e253842d2cee43946cd44a79b0a36546cc8d971b2611fc4a0441b962a19ea126c24d1232484c12689190d06106c6ad8ccb2c0a340c6b188312502183c30a86190542203c5a283c507922f7c7f18a948837106c12685312c0a14146b48d711ad635b44928b471a0a59dc7a184a70f6d141620d824d0a6258146bc842d123624ca20dc24d083618ec90986830cfe50c48d8966701a2033c7d886db04fe0fca20dc9110836141248cc67f2862599c99a441b9af210b4b3b8d7a849b5814126847d12321a846a185ed0836356c6b18d570a6624a45a28d030f6f203c7c191a88837350c24d841b0f6e24ac6b88925168e58143088619101e3412492c3c507922492495d605125636146c3926b1f1524aeb028d79085a14cc497891b878a0f2448d49298936106c1e294b11f2d1ede6a1849b005a0a8430591f90dfe472c2bb87b6923309348d885f90b7a18ec7d8827f0d4e52cc60586d4849b093448a8919125224ac6b18b451a06581449a492b922a24a448a9605125624cc6b88b471a0a24d6376880b17da18643094933885a24be49688172cee1fb45a894ef17d524b61cc91bc92572d3c30986191b2e58144078d0a92530f141e48d59124b35d4b028d791ace14cc216891bacee2fac550812b27b1246612685f9122b16f431d861692233594a708d5e849b0a841269213122e1a848fc88c92872190c2bb82b70f6f0f141e487b71ab6332c5ef966915291ede48896050f6e2a6448a8533085a59dca298cd48f6f1edc54f4917a42617e2488cd851ad2361c93596768a0b35cca708d6c849b0a841e68505049a1a84a9c83c5242624446ad8ccb2cd22f7a488d605122e36144888d68922f58143db8911122b3334b348be0922310b441896772502335498a8bea8f6f334cb348be8849b141418182a10f6e0adc1268af70bf11edeb0283cd12220f1490987b71b0a35a46c38913885a59da3dbd60517c61edcb348ccc8f6f14cc09587b71af124466ad8ccb032e4f8a282c3030a0a0adc127824d28c514161e682a12c0a0ab41e2850514fa3c34525490b885a3e2a04fc09f098123aea2680ef064d239e24990850c2616f498b43bb892642141dd857291c335cc93b8d9891ab160c341867d0ade181c44248c79496096454f48a387be228a462c8b30d1122ee35088b09167000497748b18002160c7c696551109229eab88d72912f08b4a6d48938c764e22442c5830da522061d8861290f7000413292370b86597a43ac31b0c1d21ce5f691a7101521961f086430da91bce379841e90c7170ca8e48418c7652ca3d4c5830b511bce3cc86f117d9197e37985a28c031a9cae986d3079a18641d386770c0115ae0fa81c9045d02ce06b933b256202cc9234431800202249c3802f231e100621a855283ab1ea40ea8147029604443bf4115822a059a1b4c401086103262008840818f1a347fb40b9a28a439c2e9915080cf55449f4406585464052031c64d0da50086343855880270cac34e83d51f92210c422929f0ee21df494b836880030004009892f0bde242a009d4e1126e17dc009401d879e3c52009d4e100ce00047f4891107320e4c4a188c5065645f412c88930792008443180c701720194031801d002603221c7c3cf216a461a064c22f028e3e1a010c0670722019c0008021122a0e7448c40698b6604ba010c021118e019c1cb839d00ca018c0c5811f282232ac45d4021918e019c0c280210ab610740338397073a3f942f7940f12a63e2c4a64021841617d401088c700ce0e74492869911ce502c35883cf105623543ce83ff078223ac44b4059879a57b4adc4021918e5044033839d004217d41c789590792229a010c5f5004203240334021918e1a64473838f0a8a24d402c892f10ca24f41ea856b0aee1bdc32f86190c3a13c44999373004216f4a72892880b3231c34c892d00d2018c02c892b0cbd219603480632cf224cc32f84f108f610745c4892c8ad753ac473438f918e0e3c43d88e700ce15ac1cb8f51116515ae2a2806700ca018c00e8013041615ac0c5438f80ce0e5c463838f0bea1514009801d029e1a6403280630316082c43286b110421dc4a3988b290cb239c43288810626502c43983cf078221d2432c12b11650e3e2fa88c700ce0e7403388e7110a0e3c432820b072e3d4445d486580ce21941cb88ba90cb15140328063003a004c1a3814f03150e3e442854500ce0194031801d002625644538397029e22ec09594730ee21e540c588e704160fec1e783c111c1019e458886511ce0e3c345806700ca018c0c8820b12260e3c48ad67527550e3e1c78936922748f41bf48b180ca) (ReplayFast.packedGroup 6 0x2f8c5e88b4887370e6c8de419b83361852494c42d13a9249608983829247107c48dc3c116a924462c193a8920f0f0c0cc4905877e0662481c583208a4ba42b94199833217cc30048bb8c5e124cade94e5049e19f4453c3032b6d20ce3a485e28fa718bc97286d30cfe19f4354857127de54423dbc62f0b06221446a92e50cfe1aa4a8893ef208906666b38d7d0c0246f43db8ccf0c0258140cc8a850d7a1ddca7a8399179d06660cc8ccf0c0258143e98ccf2c0a1af43bb87b7078a2a64a7a8be290130c4c5eb47b7879220246cb8b53078e1eda404c3c91af220cc1e38808906758146678601033246f41e487d38dda1f4c3ed83cd079e23242bb8d7718da586c1ca89d88fa750345a69201042e0e744bd41998c0222ec0cc47cba6ae15ca3e0c5830b4d1ad69118d788cf7160c45896070cdb19fc62346018fa635fa2f3c6a71161141635488b0854b0004a3885170b120c74334862f2c124e5a0ccc1990be60a92264c2290b5d129e3408685066e0eaeadb91cb2a210ea64918d6c8333066474a8d7283330a940cc8ccf0752129cb0283ab1b1a34246c1850515350eaeb028d792446511c45383ab17e1129e66784a709920f1c9118bf12c9a2d52264ce951b31129e1d48ccf054a066425383c9099236345f28f0f15351326b0284c88a6b0afc33683030da913261e484c9065a541c29a44a7858258142538d8d1a12360c35a8505842a483ca4088230aee489ca5a8d86894f58141d5c533078e0eac6888aa71b22065c43385e710621af4278841d23ee1ce42b3850526f50eae1e383ab150a065ca2a920f0aee208ca5a92271a190eae29983c70bce483c40d841d10461f8491383ab09e2129ca2988670aee52d46c744a7953a2a846f0859c87571af439c879d106247dc1e383ab032e514c2b3857708fa52d425f90751b1d0eae55086351b96481a1d4cccf054a0664b0283ab094e35e41d485330a2e1f1420e84bd08fa46a42bb8fcc894f129c1e383878a2e3f342d7848901da0e1cb1e801b2391129e00094710a2e18bc33484a70b12161c5f945638b7a52da253c62f0b564b9436986a928050eae0cc82a50a2e333cb0283c50756129c29984c90a6a065c095946f0f821f2c8fb87390ac6175491245359d2a2a9a264c53317e2292c5cd9453104215dc91394b517d50eae28b80a727060c8479b944526d90ea65f2964d16950e9e5d0897a854b0e9c0cc84a52c0a0a946b48ccd1ae235ac1d58be1065a0ea454b83c9168e09648be867a87530cb44828907032e483c418879f25020ea41e688c90bda15dc6b694532cee4fa402082550a690eaeb0283c5168e2fe468242a5874e0664b028601054a0eac2648d851b1634245f28833169522be1e7930c906709644078817156618642e58d88899313246cb8b530f6f45545f744c98a6613243db8809966645545e747b797f257aa264cd0b169e2fa43db880f065a20c423e8619250247e41e696712a3e4c521d5d605054a0f241d58be51f7a2a6a1d5c3c92c0a0a941d58d0f17de2a940958809032e092c4f095f718e90eaeb0282a5094a581441981970a66205c41894530de247dc940857726ea1bfc4648619079a517432d950907560ba45e788af09924802419c3c9153120261078ebc854b0f141528d8b1a122d2c9f58c6f079e5032152c533120620246878b5327d631d419983cf11a636841e38aa5032e1e24abb85770f0a40ec6ce85b305492026488853310624a0441989110a660f1c4189281066628cc542880f0f6e20248c3861908fa547c55149118a66205c41887ed23ee4a04488819728a64dd42bb847d0dfe232430c83cd28ba0ea42788677271a1722488d3eb078e299a481cd971a162fe45a74901879e480a419c19728a63a5ca96460199a6336465f88170fda20cc5e28901025629f41e48b290bda096430049018d7a1ddca398c4b10c70e4c8de4833878a2fe459448098b6a3034a1e91a50c32523a1a6d1ed06991fae02783868d6b2d2c1e48a9a8c034fa466a43a7874e359a2e5c7610fda460c2e582a10b6218421d3d605074e20cc6c64505812211f425f43a7ac0a06641d38ccf1af21f4c6d28da32036094c68886bd0f161ad463b85050a6618049d146b586660f3cabb943d032e58e45aa4621a82231b21d3c3a7094f3a546c643a78a6658146bc8ccf094e1aa435e878b0d6a1f4c6cf85bd242618ec308847d054246a42bb86db079a18841d347d3ac0a20ca35ac9231afd18063008bf104b2229c1e48b548c031aa430046218d5214cc1968bf10c031b4c1e3857728a62a9a282c81b0e6e205c3788619101e517432d8b5509e20c3c1e495ad154e02441e28197271e2fc2253c533094e1bb435e88210f16141430086b51a2118068c382a1282255646cf450598e6484c31d847d235215dca5944a78a6616cc636833325e510be000944f26f23efa0e1c303049e2464a9c4199838617cc0cc441ba666218ca8841c383863562152c69f0fd5070e6ba81992c0a35e40e182a51ade35cc23f881b0fa6248c6b694b50aee158433893aa854b10b42f3424d88fe4f5a0e1cccf033258140e18d730d7a1e2c4918d6d296a18b490385b70aee11f41e682a1235219e41d341c3833217a46bc9605085a483c3cf94e31af5066e48c8688833309340cd841b1ab6332c6b08d031aae58142f68d631036)))) (q (q (ReplayFast.packedGroup 6 0x3162709ca21135e0f544e64de1886e13125a3c5552c2a2d1a6e5c6830d0a19f408e8da1840a080c36b4d9d834e15d2663c0950ae5315e62b8cc69b37085478d4d8f812e363a6cbc12b15751e0e3c1879d071d0eb619982a3032e0eb26caccd7278d0ee62c183b89b274a342d543b987721b5a6c7c1271e39362e3b7877923c136265a881a50ae9361e05e93c4987f033461f4d859ad61aa45ff8b149b070f9c7cf4d778c82126a6bad343029135c638e8587075135be1028388869b0d349074d6b87ca18e43854d6996a215ba6b3c11128a1358e60685aa9ac3552c6608f791e0e40bc76c90669abf3de483381b92155357620984be831b06340c78079116d356e77a8fd502ee423a6acc4e72c79355e28d850b01a508ce05f80cf0465350e8f5934297ff1aa41f38bfe9a1f10b49e94d0d99a658f2685c4330269143e1f3850e9a131bf42738cd69a0b578caa14d03849e184a66cd3c12a5e1bf266bc5392a9d3356497868899a702ec7094cd187ce0f942874ccd8a721a22665c827005d32fe02285588a4324bc54e450f8a1e14840694c778606580a63ac3e501a531ce29f8541093a49cc2b94c718aaa2c5e0a28b1698df31bc2aa8553086a2d1a637c53b125e2d1c21e855a8b7f17042df4c6d8b2a08042ba45bf8d0616fc5a38554924b0cec39e89252911312e25e95d50981209e413855497df4ce40c84be992b20e0257dc53915f52f1626f95da846f08dc1684bb1840e034a5d0c10d03612c5e09b802e8e3b228c286871c96271aac13f83910c8e29f458b4647867e525a322c6470c8a034a57dc7fb25e92a96089955e953f192c5a94a9982160e1253ec269071918863108d7e94cf145c2d74a4b8932183a519c13f278d23a618988e893c30a5c0c449dba0423bf40ba9094906720cc9b549d9a8720af24d2c33b040a0804a448388931b0854496c0971cdd248e3469034923754ac00047d1a96a31b49034199833217cc3e848c78b224b723b6c6a10c5e56dc37f8207054a18bca2c95b708360c0c21746058b6a1e143c3879f0ec21ffc2e6876d095618123e8c7d11afd228e2c48f7c8fa3066434586ed1042489c2f48d7a854b161c15247cd82be5982362c7b70b06593a2b3c7cd0acd0e9e3e8946a838756dc36981c308350d2620e9676836f1b1436a41999a0e0d24b0b81b7201635e41a48199074e483c41188a317e244b41e086009147489c4518d7a874f483c8f683a68e3b558406943a78c4231dc5f88ba112350d261a4871d237a0e9c6cb89e1154a1a3435e877707322fbca3a839318e90e9e38e8199237a0d244ed88c712461a3490791ed0d7a1e741c983c1125a26941d3898c925b083c20f89d8918f24b4525912d118e0f0451949db953e27741cc839317d257bc63849d995f651d45894923925a1c766be8199036e1c7480586ed17c61e544ec892313c51c761a48a98836f0efc0cccd070d6a46f41ce86b5237a0e4c5d889db0d6a1a841a481990bda35e434681b70e3a14e49e393df00864d0c086952b2a4a578a0dbca7d036e299a5d8c92d0d69276e1a486b5125a06645f391bd153231bc34683930e3b1c74907883123da4a045d883cf2aee48040cb820f13b52ec64d294fd17611c765e28c4b0e3a32aa637c39319a62a7c4ee8d8518e2083c9384a69925e155235ac6b51afd2766534812513b12f9e29c93c7208a160c8044965a9e2010a491c20f124506de5f383cf065a20c49008a3f250225940db950898db081c61f83e88bbf02f48dc45d98bbe1764a024c3b8db207e426b4c0d817e033c117437186e20a7a605c32d2315185e459861697ff162436b4bfd94ae427a1a4c3c306912fcea1d844297cf2f9c5d895f313190d266838d7d069235e41e394b10bda2f8c667832d07922d241898259115e45f46394bebaa92421a5a6c6a1169a1bfa1a4c3c7201635e45f5920f23da2f8c66d832d06920f243004beb87922f8c5d98b4897cb09eca6f46018c022fc25f0c04901ea01fa1a2c3452bb52f7e34186872c55180612c8b5487532d343694199833217cc30081992c0a35cc2f483a8979f025c7a34b8f8762106a000c001299d140e0008502971300047414b538002597a5a8c0012cb92d3e0009592969b0004b2a4b4b8002594a0c3c001030d0c5e0008316968f00045ff44b9800212e2574c00115d11d5e0008756968b00045f94b33800242ba47dc00111f52ca600094228c9700043254b1780022c5a58ac0012ad12bde00093249567000493047ab80021eaa551c0012a292a860009286937300044dc4a9d80024ed2056c00101592a6e0009518952f000490f4a958002497a542c001272d277e0008f58826b000409a49d580024f6a4bdc001232d256600093ca92a700047e9494d800248da1a1c00106851b7600086dc92870004a5349418002509249ec00128012136000884c863b000418e493780024dc249ac001272524ce000937881a70004069450d80021432017c001005d24be000918e920f18bc157890692570a4c334490788361b4a0ccc6011ad634140cc9605120e24bc495961713ad24ae6b88a97041e1bb43ca841f125524be6b983bf17c22ecc495c3c1168d18063008d06920b48347c1945c8c03241c30081992c0a35e448283c12c2e483c3cf881b0e6e2a64495898d12f609649f485ed13bd24ae1078127038e) (ReplayFast.packedGroup 6 0x1284a938cd90fb1474e0b68188848f034405f926b064e091c14f5105a8263372865c41723a6407a7fdcec7271a422a47cc8f91ff53da688290cb058e3da299dd441053d0c2664b933b06120a7a885d3d92279257667685ae8c9f193c4ae46178c2e1e9a812c0d12049268eaa589a292bb02341f58957115223944ae895b197a442aa09cd1518f22d7c1d18dc0a7334e64680540f90fe397291bcdeb246e338a9e9c25326f5151e40b93d30f8a1fb42a3540b8b861246adf8490a7b757fc06892f2a73702f405f8650a53f1024459860901864a7a82ac6ed23a2210c6724efb8b864dd264bc2ff064d313e293926700f2064a3e3c7c7192d20a695893830c411f1eae183d9189e330a399c1970e65121e77d8f6920aa121a358cdef0c3a37c22a7ccf7197a3134215854f0f8e1f243f6882927361ac29ecd3d927b6377a820d20f20823862672ccf51cae352472d92ff1c9d317e43f8e18989b339462f83d307aa3132a00c9490a994fe633e9374a7db4f649f1d3e928263972182c615060a183a9edc427085636ea9ecc429085636b29dfcceb277e2dfa6c8d1811b214f2ea708c569cfb08c473e4d418422083c6a04e7d8d1a243c73e53bb819a02ec99d53b5925e3c329d5c6831d9e24ba3a7c74f144d4e9674a8e04a7473a5465e5397a70e2ac29c9d15b1dfa11948ab538d88c642329c4ca5719ad4e1e66e8c791b624e2c68a4fa39f463bf29c1c2971e214dee346927aa6f3115ca6693dd01a2340a9bad3ed0c1d10464ef93ed0821268e9b488fd13454dce01592e8998326846605371819a02ec19353618626587a9adcefd08c6455a2dbc0cd01760adc2db861105024d8414f4cc18b1e33048ae533b864e55ca99ac9491f214c9624c8cd6a61b117423d52f99bde395c6878dc2a5ef20bc8ea802ea5e70adc93552ef8c3e48b2974c4991f011e266f78cbb15e238dc3c48cfea59b4f4c6e74b57a5662d5c2ff50178b1e405a958c29708f54a7e2e1926523a61942248c4910c294a3e143837ea1c74fa450f4d199a3215c280bcaaf229d28b65168bae9b8b2bac5128de72aca38ca516caf5145a24b46e24f779c6651bc6f34d739ae6396a557caaf1c4135ce5728e2f19ea4a2c6574d65a51e32e25aad29f1eed0e9688e901721c62fac1d24aa789c214a24f1caa71aca35cc4f18d8f16a93e8e8ad846722a53e4e74d8e9308c63cc478e8fa303723e4a7d2d2792bfd3e8e7d184631f491f5634e87d4a55b00ac222517f9dd644a423291249e573cacaf28f46a2f30aec1285113814214b26c8cda51aca13f46c845fda2f245fc2fe9112a53f11947b9528f9cca394c5778cfd251e38d294bc05508854a3e346928a8c2f14a42718ab3018a185a943d1811b8637bc97c8e4a880f45142038ef4a4d7565c3084305860a0ada932c6110c26023c4594d7580a635d2930ced521b2119486a525f80a6111288bd25f1db9445676e90f108ca43da771d117222a118c77141498056006c0a4525fa1d6118c878524f8d564b3289dc41723a6576a779d26528ad232e27085a88fab18743ea47a78f4e232c89d8ef2a49b4464925c23b001e55ea923d31d283e1bfa922d2f7243f3ad436b4e4da43e44f2516ca2d1c9a084457a523d940e38141088acea46f0a8c5b74eed89f2370a2a4c5b50a91232e46584611dd934ee3328d3aa43f3bd42319144a05313fc81451b9885646c634788170f8a1fb433a85c8a357049c521c5b3148546967e6851726fe5964927519794ce145c872918facb25652833c07d0a22419a8a8cbff0d5245442c188850f9613a424e8903231700ac0d5515187be58ba87dc6a91109225e5ff95df29ee25ec44b80d2934b10dc4d250e58a2e12247e64fe58a723f942068574953b4fe43258a9ca16b11f49d250038f62400c8f350afa4ae02a4842c5190b5d41d618486d4a0cf11ec2f79578a0970f34af6503b862a492a81ad14d0cce446280aca6724ae3c92773d3ef0db1236e5cc8ee711b540261528fcc9ffb2d143344ff7882611ea7f4d2ad1a2d3f9629c94210df93f8e20e887e9677084459d4a879eaa2a1c4e24fd3871e4fa2607cd430291266e4cd8c0f13ed34ee2049150951b53741de49a58a22154c25e8fc50b4d243e546904b121e34ea3d7c459082a154a1eec3dd13490a962c182a4837702343d740dd81ba06ea7dfc4e726b50ee634083b89acf15446b34f258a2e1312768c40f2cad2f460c28f24900b03ec402468b8d16598a56ec53b2499230e3488bd08ea3017c3a8489f80c23b42162c0db05891ba6311889e807b00f4461421f81ca087a002c2f900091b9e34886e8810f021c3734a8d951a25ac10b8adc9f3f107c5874f978b2e571a7c1c01b014a014c640427b84f60942684ccd7093a033c0a88d0887731a1c1dc90449eb3014c22349e5885610a44f24cd9819e336266ac6a719a91b762a886dc9eaf1a1c29e853b129a0d72786cf0d0aa533563258cd49ea3030cb324f378d0e493479b4f438a72160c822935d0dad3cde19b8b172b62275234cc68b0dda208494793ab0ce21a644db8c872a0229e278dc58329b63c3eb0686d69e1b10ec2198b1714d13b661cb93ba9d7b05a4976853d0aa93ace9ef93e10a72311c6ca843309393a0e015849c8323064474192449d2f08442d143f389c2138c1f94e838326042c0c84c598656)) (q (ReplayFast.packedGroup 6 0x34365a88d0c8f9758bc5ff858321f60f949bb87ca9f471a0ca4f4f85892609941828a7d066a21ec5a8815f28fa4ea4473d53911cd2356354833517fe160c87d8f8d11aa1f2c5a986df04ca4b427becff709793b96038858307761ea44588f411cce21b4606867f17124112753c8fb027e0234047923f0aa9399e0388583116219ec7be867f208a4fc40a8949a9b270ee43d488b106ba359633f935920892456353863b0b7a52cc7b58d650b12178c1f485ef0e920c0c48a4d65902255626aad5771aca461a65ec13f27ce17e2638c07d29dd31ae21b85f895db14e40a1954e950714e49b9946d00e21a9c2de8ccd066e31c253cc38b00e218bc3db85f512220efc1ac81c30cfe19f42ac95110c1e4c14a208ffe8a4f18bc0e1867d0bea0a6433495171f0a149c2c880bd1fdd28f61ac93c693874ed42fc45638d4e18ec2b1936a838718bc0e149118a2e3a9a415d22323190eee2c188d512220eec5714563ab16158a3c1c20f14791d3e10b820f15bd01c63a783bf00e251541cc8cbd0bd24f2a3a7c3c5078e1e0c635945507321d3c4158caf2b5e29da415c78318d651541df874f00e20e642f4882b138629145728d9315d5270e10783fb0f2a469c707482b99ea56bc5404783a8aa0e5c1cc874f077e31ac03889c1136a287c4c585e91b2628923a7c3c500e20f1c63583bf28aa0e5c2f493ad0e9e26dc65b8a79272a489a3a7c9c30e9e2a0cada8a4715da489c8cd88210f0620aa541d5b315cd1d3e3a78a209387270cad98a8298d70f1c635945507322a446a483bf1992355463480710bd23534346928b1a720ccc34e868d0d7a49f4a45878b0aee14c489b4c6ba75a50446354d938b661a3437686bd0f2a1e2c1c7937a9ae74c248c34d6585420654af44d4194ae3652681cd4111d2085c56f449f9ca636ec7278e5b093e38ba660d3cd1ff118fe3458f870c7e27e2485c8b3199900167659087215a41dc851909b107a118c00248e993a23504548483393162e5c3dec2170cbd1a5e4e887bd1685038e1898f8907f2437c772911b0f32038c23286f1000a2fb231ec68d251117766a8925b168501c6038945507320efc34b83c50c7a395c733868d0bb918f665e88331cb618f45d748338bba1a346728cf5173e3524474884a8bbb32f42ee88330dda483c35e879510861e7c3c58ea11756354c65d8fd319fd1a5e0388696913f02f49cd8d029067353472f8cb5250a2e923d6cd4d1216345234cc05300963ba2038c5ef00e1193e1078a448523049c5b74033806606f4148463f8a8e287a31ed2051aa917862198b1680e351541cc85f928aa0a741e380708bbb2e7c2ee8d49195e0f5472d45dd9cae50346a445dba8a258f426080ed1b25153e2de883284e7287c6ef8e2f19ea2b942a58d488473054437e4071a8aa0a3414a829900e20e641cb8cc1077e18841398555278e156c1a883c50cfe1a0c20e8239260a153c74a8d6510fe50922a7c8330c7e18f415b9279265108e62aa853d0a761a0c33f83c51d7a156c9e383bf087a08e4327802f04a20aec8d183ed81a22f7a11cc1b1106645242ee802f047209443d683eb0f8e3bf4874911d219e3f64810915920ae455c070803705d6040c0f4889e84e709cc1df86210a9e1a62139c351077e0fac310854f0ba20f141398e9507da1a2c20e85db105e111402790e9223a433c9258f6c8bb71a2c6b943eda6b617841f695da84e70fac310854f0ba216f4248827326d60c142ed85dd00324c849ad42738c42153c34583eb21d2447486782eb047609cc0078f6d096e55547d14cc186b25152327c3c50c9d1ef679594f905922faa3a2d0eb23be408c1b18b2484bb287c21589f880e351541cc85f928aa0a742e8945507320e5c14c8295051a33041df83470c420f1c1f5868b0462153c874911d212a433c77e82eb047600dc139874b24a2003c3a286f91eda0974038954d05823f640ba92310f7a4082660c3c7077e08c41ac8555278e14f4660928782d23e1a8b1d28727b2458a85cc4a125952d565aa8ea4a0bf145c262905f2c7916de1ae86870d021a1419b833909223b3cb37802f091a01d42db8b45053e1ca485c8280a6f34f749bc802d1df5547ea3888faaa335124ae68188aa2b528c42a49d78f560d72494c9d712522772a87c14924bd53f665e9132a9ef012403f54ef827e064c0c794eb83ee4c8aa67c07b08ea52daa66d449287952deb2c822f0b5d52d6aa594a7934244caa4bc1452769523e010855904ca09a49d554898b8a3362a40d44d064d51be0a28a9aa8c746dc14f535ba6b6454aa10d321284210faa2bc9df098151561df83eb27ab1f1c8994f69a7aa3c7a243cf69090d514eacd84bca8a3103453d95a91ac6128a327ce95018603143274d739aca21fc6b95447ace60d724aec13f23ae2572010c02106b921567ab85588d3310fc34c86208fb321542d5454f93da31343ec854e8d330fac8a9869927b150f67ab8554a84b36ec5728e57173e352450f820f0626570287ecaef15022a4452290fd15e9508e67a82a3173d5086222867d092136269d585549a1b124c9d48d89269e34329edc4432a56277c2e193da99830fac6604cd3a4b233b403f938d098202ec05f8cd3086a15440a89532a82708c4aa5538da4b233b4262529f95a20c9c07e84c499b322cc94f808d24c91f6609389a08943) (q (ReplayFast.packedGroup 6 0x3a5477287808a4f038c1df838b00e2149c36986d5040e0fa406883031cdb184430985c30935149e1c5807101c60e5c2938afda4de487a293c38b00e219043218619077e0f1c07181af01620d641a8829d051a0a6414a839707323a5480f85270de60fa457e86892862185257ecdcb11651bce6968afd0de506be0d781ff04021b5a293c3bf071601c432182b700520f1c0d882a10c320d6414e828d05320a541cb83991d2a4a341f481f91c3a1a5c7368b7e81c70f1c0588359077e0a741468299052a0e2c038839707323a5433f867d0a4e17d407187450c223b9c75a90389dcf3b9c2b850398b061e061188f87140d1d1633f86cb0ae215bc0ca93f108261e02071c67d01c618443078e990db23ad43a24e99a3960c0c1f4802d20711d1633e86110542183c33f86d92a7e519c2ac802d00561a2c15b81b110da3fd43a28b431662262c5228b8d0a962dba3a2cf2106263aac35e89c1136a1e2c8c340e38cfa186432086cd26121854209849b005605a40d887811a5a1bcc0718b31148a065c5c64527871601c433e83c701620efc14e828d05320a541cb83991d2a3a6431795110cd24de40cc860f0a4e28f43e98499088e4f643678eb50e89149e1c5807103320a741468299052a0e5c1cc8e950a4e573c2c98a79005a00ac9ec91cb02d21d163a2935a9d330e2c8da80708f03186436f86cd1a5a1e0457ec64f01c73a6457e8e1d02ea038c7cec9c1079e26d23c0cf9d16621e0459253098542186432186cd056e00a40b481b1251b1bcc1058ff5251a2d0c327c64f13154a367368f209feb2bc4b2d8f149e433c8468a4e6d86262fb4755880b138239b44da46f38de62d0c5988b25148a49c45c646f39fea370c3798d149feb3c847cec6f31c393c865488c69199234e404b8f209d8b4cac3694eab9d563e7476281731fe90e361c693089f8332040259599015212f405f8fc0954f522c9468aa7296d3c860cb8f20a917581c06795c6a8cf1b2ca8e860ea7f300bc4a6827927b945e65269178886b051409b843493c304fc9d9826515ba29f41e38335125e25340af92d527f2146c4f053f992564f344f0c8b713c14f76333829ea7970c9466053b1815203bc660539f8d52555c8f59404a72b3d445a88fa29ebb171c7ae41bb9e9a06ea9c8c477244d469628b91e523494dde392811d2c1e0dfa77dc4432a56277c77d5329878e09a41328b3316a23e8c9c8923ea64b4b6c2238aa31df54aae14f9259098135862c78d6093a70cd41e383852556274a6a2d3b3026e05144598335078e0efc29c9373162e09e412882b11f4635141bf820526ca1bf2984c6831f4651f49b292a50ae13eb69848fad1e0612f2984c66915a217d4a1084c4a5fb009c04780b7294658f42898444a44f22cc248802e9fbf2ccc45992270cfe553c24c8497005e09e412882b11f460dfc3808161168a0a7a7d1cfdf28ce15c2599cfa31d9d292e017849916652046932808d1166292c017424fa7661aa4adb94590c5e35ac1df833514fa04fc098926522362044a9c824f005a0eac2a142d39b0e099403881c318ba19f4015951102d22044a0e82d323960a5c05e80cd078e08bc4d14d8786b6361a974c62f125650748e580bd25ca17d49e24d8780e222ec3db84a70c5e24ac1349459078e1f4c91f8eb51a3e15b4999824f0bea361a26bc8110c5e17d4968831f288200b426b52d18cd233b414f4c5d8c5e31740e186690cfa5104a884fa580e218bc4958265078e319463381c30cfa5444a0e91cb019a4b9414b88251e3d319e31785170a16319ca88867d2b6e4bf43694c67a83a472c066859125c9319613283c71176319424c8efa98cb1edc317892b28b2253409887d30b16209476c8c4e98bb070cae793f889af547424d86d9019e135a1d5d4590fa6125c2c68b452c5a034a0bdc3c7077e01c4a2c862f07560d7409d813124ca22cc017881123965104adf860f25ca19a414f847d0bea13c4412817b0c424da447e8c6518ce214462e43ab8d021a141d5447781823d44767816728f90bee13c82fb26a617e414f867f08ee154a2f0c5e104f25014128867f0aa63e9406793a11a8917860a2813729123b3ca3785e127b54b3e09b8145005e49b4a3752cb850e4d4a958c3351fde24bc09b8554a51751b49e39325162d274e19a838127660efc94e913685f74dc417d929d13a60942942c50d256149461d485870e3a17e28cdc3350262466c1ae43e58d520f9413e8380a49709f4a269645053d48fe1328b5125d22532918c07d0a3e4b3a913cb5304f24e7c128519b82be191c142818ea31b22cc88d8689005a47123f9c7f3106144de1c28701053d446e459802f1c16183c30a8643056d23ae03e8a7d066a4ecc09888b316a600b413c829f11d6520405f80fd08ba11ec9d88446886b10d42e3802f0d121544a5150dfa51a52da84ad3b3027e0cd42488b1704f250142fc867f0efd1e0e10b878293af3d5c000868923d6275a666d46d199a4f048f587aaa10f4ecc09f8137028a1aa41e38335086a2c5c13c9556886b10d47059452a0ef0f1c810c5390926553c9e34ff78d5224bc00087ab02be4b541c183e7035d3fbe35488b30d12501413c892e921751b448548e7866a5804249835d04ca0c14341867d2a4a4ea49b288e728f93f662d985d69fa713bcaff48d591aa1f2a5efc5ef17bd) (ReplayFast.packedGroup 6 0x83c91242d3823a047c01983c51d2a04dc0a282d30d520f947f795570386009404680b70182432c06385f7051e06644dd8616818f221c43888e511fe253c49f820f018d0b4e01991bd023a0d6c08e8137028a3a5408f8745116600cc1e282d30c5e544426b860e85a73a5408e811f0e8a0f142b492d305a604dc0a288b3078a217c88d8689005a3b4448c88610752183c1588589263e140c2fc850d00f611ea430d2651aee185242fc67f026e051445985f9292e154c016847328ce169a169c2310d2e3c844c6411d80663a541ae8253023a0b4c9f588598d16483c3cf8e0f27d23712169c033023a0d741348265050e555c01192b0823b00cc1e2835d023a46f4556825300663a541698a150d163874907879f21c62b3c1078d8e823b00cc1ae8287052e09a41328253078a46ac11891b50d4259b40d78711023a564442f88591e76218208ec35d04d209941e28f57023a446a8dac0331d2a383c8da937b083a16cc4aa8854a35746ac73581c3237a17e28d5c55b08e64ed405b94b6944b27a4512891313f127064e08cf919ba338c67a91ab15011e2690087892cb51eb634587aca1c7438c5124a15942a27427cac55703313cc6a248f3081c702dc061832701c53cc6ac8888711ca3cec46745499e623e5478e433394ee2bac5408abf15b62bbc572869f066614cc2a44d0f9b5e343c6e74b2598b632bc5928ca128d632e292ecc851bd62dbc1d18ce2a43f1a3482051efa39a4f8a8dad1d11c1d461e8e08f0ea0eb0a04afa90749feb26344e84fdd929210b4567820f29313c869cb8231159e24b63a7892c9e1b2b3c5e7c20f179d3aae4978f0d12350a4650a8daf159e1d3c7a38fa9012e0a42741c7b718e71ea42c18c0d18e6240c2b78e7b9d0649ca2b3ca15041e39cc70c8dd516de36b4671925d08fe065c04b85669cef19f4a884e73824e3c742b48097270d39c61078ace9cbb29145778aeb24b62b926c7c68b0f1128565a18a911a2a363c68e498d931627a44b9898d14291a5e11886969aa72b946a48caf1c5e4e2c67a403386b200ca6a6c58907d11776b3b940e8af721b415d8f4c8aaf1a3435e88170f161fb488294ab2c6616d472e44a19aa635242ee8d4c82ef398c43f8e56815f2e9c43f8b9e80670e2c03880330bea066414e839707323a5405793d9087e3f7477f8a0702ee05cc84d91c3204502be1e380330bea0a741cb839907163a540578231140e3e1c0b481172a56155a057c0330bea0efc057838b00e215ec2c193c109424b222bdc351077e02bc74a839900660e5c503838b00e217d40cc829d1cd62bf4ae2857b1f0d28ae8d192390da915ee1058f0f0af634b4788841d145539ae33f855491d32b9410788e89457317c474ce2f15ca33d49388cae80670f140194793942a25cc7ce920280670f1c01946f387d206da236c1f90dad06c64e08a2b131626d44e887931451038e06180c5110e21c447f88a912ae256c326907a80670efc057838b00e20e5c1cc8e9506a200cc70e903901c500ce14e828d05320a54019829d053238740d88eb523dd06c64748d2c806700cc7a18eb3236900ce2cc85f90aaa156c341853b0a7a11b421d932702d206c40198251005e56444aa895712b6186c3794033836205a499382bb247221b47fa80331e422d0a019d327230e3aac0198f9d0c9d00ce7398e771cf639c40198e6aa30f0c4c5bf40af878a02ba34bc697168528f651e864fa81a193c90040e381c634b281cc68d1c1d038e35e86ed0f3a202c5bf80e32311407ea2e880f2b45317615b91cb019a03443218c5c8f5b35243d68d1c9e37503451eca3d0f113b9e15b91cb103a03340688c5da80e1b6a521c61910e528f63a78f9c91d31a2c3c48a3d04160fd44744a3d8d1650345bf48e99d563e72435cd491a9a34545218d1c8f131af4900879d083e2cc41e78b248e8b221c43888e5119e23fc9c5893e8d2f2a4468a88e9125915a65a18b3113162c94522938b1719038eac3874f083d02be146839707320e2c74a83bf078e0d6405780b701825124ac8888711ca233c1178f3a815f0d641e383bf053a0a3414c8295071601c41cb83991d2a038c00b878902d21d14057862f0bea19a4adb87b7147a1f4c0cc843f09e21c6c34b40af8e8a038c00b838b072e0efc03883c71d2a0e6414a8299051a0a741ac878902d202bc4428780815f1d14071801707160e5c1df8071078e3a541cc829505320a3414e83590f1205a400c83510c860adc62e86830c2a15a496e80bb015e015c4358f1b0f01317634494bf1f011d16071829506b20a741e383bf0cfa3a541c58399072e01c414c828d002e1e243a286110cfe3b9c2c181690f011d1633f862f0d961d142b880af017606aa3c4c01b0032317480f87890da61b54a8e91cb0c251e2680f86430a4e1a0c57e8019056e186400b81b100364d143c4931707521e023c4c6d70de615dc99385590d1609cc3c4903913162d7c5228ba523562dba3c4d65b0f1140e64078a9113a2353468a91ab1a39407e00d867d28ce149c9ff861110673a6436c4527803600643218641056e126c30a40e3878e0efc1a8829d05320a541c58071072e0e6474a80b101c6149c31781c30bea19a4adb81990da6221457e8a3d268213c434bc825079a4f648ef88330d2d149e071852707160e5c03883bf078e2bf41ac829d0732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee6019802101c612ac74a8a3303324f6426b83c50b063e341dc835d04a609941348b510ade11f470793ed0fce1fbc94087bb220a12b427894db125608b41128a8489af00cc01080e3095628cc3458e95078a17e403e8e671a5a20c440b92810fda441492e857b04a6135c21693e289af135c657457baa320f141ae8681066e0ce483a93bb053e05b496e81890b16177c4a0456789d21b4a255ce950ace17cc25585f51c1e373c4a492770f89159e0718033078a3a5425591bd0aaf1a2c6968e1d1b9e397441892810ff2441459284d7085a3e2c67c92631c65135e7298cf507462e7a255c0e3078a008474a839b06a623ea223c7b711a9038e01983c501c61aa40108ea72766099453e83351d2a464c8cd911b06ef249c4aa891f1226253a071c033237a038a0cdc233230d038e1bb80e30066008474a8333094e01f4a8c819b095609a476c949b088e48fc2ef823300564b5c22e80fb105112ae1e2835d0d0e1a043428337067241d4b3793bb053e125c0b692dd289a25040c4419b80423a54071837700660ccc253807d078a1eb40cd84d704a61a2c40b87ed0956148e9f484f489af0f141ae86810d0a0cdc83a831b0973520414f44ab8d16473a253c43f033214948b14377806600841998ee50066008407191bd06660f142fc807d1db2526c1168225289205b4014802b06724b6c1ae95d106ee19f477383a90c26161c321871c86ef12e4307864325090cce1e284a71f4a0d72071d3c70066008463883c501c6129c010839b0bf1066e6dd8cf515ca32bc7208e2f173e025c39940e3878a0d74132826901c631740cd82918d06170c221855881c719fc33e85592a56277c30a860f0c865072010c033237a038c01040779a12382c66b402180ee008419a80330aad008601991bd0042038e0718e95078a08c408f92d309ad0a261188ff4804300cc8de83c500423a540718231278e281c14892590162005c94340e3804201dc6394021806646f419980210d5201dc19a80e3050b57642b340e39d2a01dc01083c506a60ccc969811f0d5200cc19a8db701c608c409b81452aae09e48658b171c1649b450385230ad20ddc2fa84ab2a962d0c14282891e9915a63548383254a1b5a255c74f0332426c74090a721463d1c56784ab08c2219c6da4523940e08c4250874f1c1e1a344188acf16fe1fe473780971b8636fc66e90ff1b810d4e4ab888711ca22a448f88dd127d0cce0198021066a0cca010c02101c600cc8de8e95023e281c1e28d2d25a63c842b44021806600848de8e95140e2b3c6e789492a01008601980e30a4617cc2fb86a1248e0664292831b0042099414b87a72a5626ec1a987aa80431a842f983c506ba0cdc83a802102ba0a7c9dd934723e9148e01983c504623a546968b7f140e2b3c3a78daf012e511c5568f3c81c7038c08ec0332379038e07180770066047419a86a9273e09e4291856782923d72291c11d066a00cc199c0770aad047674a80e3023a047c1e28e0f140e34b42b493971fba373a08ece9501c6383c03b83c5140e373c08e8e1d0bea10fc0cc92772c320cca08ecd2d1b9e281c3458e5d1036159c10781270e6e30c2071c07700663a548de80e3078a281c2fa8199023a15ec19a86a9273e0f945ff944f2b8a09e419a828f25a63a5429180d3045e21dc44388a9179e247a291c0b70a462c5c93687a68af7047408f80e30bea066474a8033237a01dc1e28a071a5a15a46a99397085215ec12993e30fde1cdc567820f0be115ee08e83551d2a047408f8033237a038c1e28a070bea15a469692d3028a16acae2895d237a047c9cb87450bea0664786857b10da3c3c768858912663c422d5c5f5237a19fc2bd8ced23ae01fc2d583250d963fe22bdc11f272e17d4786886d0aa64c14140829f0cce0c94a5b411d81c617d40198077023a0cd42abd3b3050e4e7a08ec11d006646f42ad8033052e3a54503952b02d2535a293c68d23dd038e1e28077006646f474a80e3023e05141ad8355018e149c9cf82791385149e8de811f25a6281c97685691aa63e54293807b0c9252da293d54b10da46dc2bd40e380ee00cc74a8527066a4ecc3548bff04ca09a4a1b89d7011e038a293ce9500ee281c01985270ab65334a6794d68a4f06642ab942485a74cd46e740e3816e08bc071411d8066511a03bc11d06aa047419c833502d20cdc34380331d2a0f1425382d307723e040478499005e46f42fc80770f010b4e08e8337066a1a0401983c518ba0b4c3428e950c22149c05891bd1c1e28946e78e73159d0b4e08e833725160b4a286d34723f10c6e05d80bf118d0b4e08e8355023a0cdc34286810d0e00cc1e28c5d06a659bc30880210c8249e208ec033237a0b4c08e8e95023e343c707411d806646f408e82d300660d7422383c5155a099474a8a150a1a3a0c3e9862f28b2361c14392e9266608c42c5831b0b1a1c2c49583e50826055c5a2819f16060012286ce9500660f141ae8aad05a62854134811d0a1a23541188a070e9e423a286c033078a0d7455682d3023a3a5477282310522281a223c26925b6111c013923e85a704741e28e9505a6047c9698137028a242c3508be70462135e34b8b7f131a2b3c4968dae85a7047429c937300660d7442b93c0823b00cc08e811f05a646f474a8e0f10d62894345881b0e6e270499a8dd5157e) (ReplayFast.packedGroup 6 0x51549d9826514fa0cd4599923f16a24b540af84ad0cfa51f4a428646895b515459993b314fa48fc0af828728aa4ca41bf8633003e18421bcca330001018e74a80630a460de408f92cc86f3018c019802128aa0f1474a868b0a4610fc00093b304a62ab420889e310361eec1bc84ad286e41042d5910c895b09a413282531d2a2ccc9bc8b51247e4e0c27884ad08fa15d42b79365034a4d3c2d282970c7d0de63458dbb0a8e36b2031c0012712018a17dce531c9e16ac3d04063800214e401080632172156208ec3352766099413489d6800300cc010945529623a5408e802106f217d474a8021078a000408f82fb0971127e20e85dc86f30de42ee849e85f73a5408e83c506a600040a282fb04ca4ed474a8021023a0bec129837909e90dde86f85a685f70bec2fa8e95023a00841bb83790a4e2abc2c791648a4f3a54010803328aa0f1408e835300020bec1bb852704f251ba293c001027e05140198021023a4f2c03f93dd296d0de624f8d7f085236ba1bbc001027e3a5401083c5140e4b4c08f8379155e163c118837686f300cc01094551d2a04741e2835300020bec9828335027e4b3c20e93cb12ba52dc9ee83792266177418444479cca35441e98cfc85f700cc01094550002051409f81371d2a04741e28353066a17e417d93b4800300cc010945527d60474019802128aa4ecc74a8447000217d412984f50a474f64470400180660084a2a811d27663a541e2835304d209941298001083a13d6293849f8612127a223c11d00660084a2a93b304a63a5422384d78d161bb440b88430fda15ec67244479d2a00cc0109455078a4ecc08e835304d209944e1411d888e17dc08e437b8bea1a2c376881710861fb4672852309ad047622385f500423a541e2811d06f6047c25cc68b0dda210c40d87c910161eb47108e1d1eee4bfc30f8bed1661111e019802128aa4fac08e837b023e3a546bf93d925990dee25c85f51d2a00840199455078a0cd49d98269088e047449d8aad04a613d41bd86830cfa22cc0af864729224b521bdc4b900660084a2a93b304ca0cd41e2937506f6382c24d95cf0c6224aa1bdc033004251541e293b304ca12e474a811d066a09a4223932504a62ab427a9379052e063c1bd8d7f27b24d6c8e8830889eb278c13993d923a112e608e80330042515419a93b304d2111c1298e950821111e3528287070a0e0400f820307de034418592652b42184a208c68b0dda205c82a88430fda13d49f48ce4823b04742fa803300425154208813f028a04dc23b88b3023a111c13293b4888f04fc09b803328aa0f1419a85e0882300cc010945507574ecc13282691b1105ee34692b8823b00cc0109455066a018c09b813f028a11dc459811d02f50dde34b874f215505eea02868904f24eaa08ec033004251541e2811d00c6051409f813708ee22cc33f817b0822154a184ccfb1cb505ee9828552823b008403181450066515409f813708ee22cca2a8335078a038ca0286a50bf1038e13c827d25e5018e0199455078a4ecc1328269291e3bec9ed4021806646f41e2802100c604fc07185f500663a540cc843f2215038e74a80e30042018c09f811f023a1a2c69692f91c2a407c30d8e18823b038c01080331d2a047419a86a907ca45441a99250823b038c0108063027e3a54733855681c70f1407140fd8c5e3b14adb40e3823a0084031813b0066038c07e844702f63194127417b8d520cd4098813f027600cc74a84a706ee21ec47540fd81c600840318131027600cc07e862f28b23e94932881111661ca415883ab0c1d03f6071802100c604fc74a817b0d16205c3f68e0f1c2a4fa4129813102763a5409f8e6706ee22cc03e811f00660c24696868b25f2407c30c92650c1e1ca425c8413053e03f423d43099eb2103c24c954e82f7038c0108063027e3a5433d84a681c70084031813f1d2a04c409d80e3066a1aa41bb918c81c705ec2fa8309004205ec03e8063027e04ec098868b1d2a047c0198d2d01c620c440b92f925021fb430b93e9203e1864324825324ca1ca499d4649826204fc09d802d066e17148e2868928ce4994419860e8c2f33e45758e3324c632d2184c17b0042018c09f868b1d2a047c01980e30612094c26b806709e9170e71b8af11b862eac67f8097032e3cd226bc81b102e1f243f685cd0cea16cc2a68de6861317d4098813b00fa147c25c92650c86190418480250e3912e60468729116612e2071cd4919ea2b946578e2f01c64c2a0bdc02100c604ec09880330bf2070c3178fa50cfa183c9328e990db2519c016817a8773206c7c587bb095a36fa071ccf5079e32ba031c02100663a541e280e307724ecc0318a33237a094c26b85f50d1620c440b87f90fda0e6c2bdc52327c50e6e7298e571c9e16ac68d4063873617d401083b90d5200cc19a83e507363a5407183c50bee0d4c6b88ed904664704031439b8042038c1dc83350d5229f401993b304ca0e6c1298e95237a135e0cc93d9243e383a1cdc033078a3a541cd835313ad0ee601991bd09ae17d41dc44ab9a92394c67a8caf11a62e7a1dcc4d70042038c2558a330d163a541e28199087e4f641dc857b04a650dc88692370a8e16aea118e528af70084071803314663a540cc93d9087e0d74343868106724cf47c0845b189e11f47078f110536592c70c861927ad)) (q (ReplayFast.packedGroup 6 0x145c1c394b70c5e031e1928ff880cb0f14063819b00ee0cd41f286a900023a54032882f057a04c409f868b102e1fb470785f91276253474a813f026200044178a7d066a00bc13c9137253e107447594e3281d0af6063819b00ca000441786a900ee3a5415e82d3293e249ca5185311c710b4e9d98265066a29f40008b53129a3e148f542bda76609943548335000241dc66640659d2a031c032813f0473047c16940659d2a01dc0cd93b304a6019434588170fda383c9f48e1480cb01dc9d98265018e0cd453e80011d2a54547538ff7083a255c454895511ca253c4ad861b00c9066e15e82530002066c41780c71d2a08e4098813f129a3e341bd4239857a094c000819b1d2a0e0c11c837b8d16205c3f6837b0d16205c3f6838d0d7a1e2c1cd83bb27d2397a1ddd3e915d632d45d28e43079e0c4c6cd439b995e3554255438d99f24fa467a4383857a09a4132825303363a5406380011f1a28cc1dd8b510d16128482288170d7a4fc43f687ff0f160e6c92e93e30856526c0cc42bd818e000403b814903363a5415e868b102e1af4378879d0f162b3c6968ceb1c3a0e0c10a8b7f192a0f3c1fe43839c862e5c6538e3d1aaa392215ec0771b25066e0cd811f1d2a08e4169419b9d2a08e434588170d7a1fb43c5819b04a60af41bdd2751a910ce65788cff2cb632ecaf88e36857b185c1bd93e915c9066e15e80c700ee0d7434083370672066c2fc807d2776474a15ece950472031c03b82bd04a62b3c34588170d7a1fb43c58d2d06f7185c9f48cf5195e498c71742bd80020d7419b83390bf214441bd851f2c7a10e44ef4239818e32f40004149827e511a063c2bd0d520cd403b80011d2a031c129826504d2052442c88e7105e1f2c2e3894516a505260638077057a0cd4354800118d6545409b92ca818f01dc15e833507ca1aa40008e952766047c06395d902920adc1c188e70472171c60785311aea012c7c8929f1e9a2dba1c1c1490d16047c3548e0f238a1a242d88e1d239a172420e929f071a08c499a838326ce34721c6c6a917fe4954ac7868b023e0e0e35e93350f3a347455f8b6f13f20c4c1fb40c79d2a0af403b93b3023e0004843946d018d0dee000835d0d020cdc774907524b20a7c0778c97268e1b521acd23d211d0af603b8e951c3a3a2c15e4077878a01da17dcd5115de33f471a8deb0a9628a2124ca2b114e03f203bc249072e0e2c0008e9505f601dc184c5f50462383c34581991a5a1e4c6e7874f159e10ac093909b2a1e3ea217dc2c7122218bc0319196858f1a2c70e82bd9a5a0a263c4864f1ce23e72124c001072e0e2c74a82490bea0d642ad8555278e10f433f8d2d15fa0a24118903906361e4c03f8f86851329e41c34249800217e41ac93e681932dfc78d8d2c80ef387414c8d2d16fe0c4c7448a3c80c722c42c187a90cfe571c0fa857080030f1c0004033a81236e2010d4ff0c99007e2d584ab1d0e39a42328e8480030efc03185f71d2a000412480330042515419a801f019201dc03185f51c421a5434587ad0cca121c9164239aa9e438434440c99d2a008400f811f00c60324129837b003e000433f954f049208e420693de8193000400f867f2a9e092423e8021078a3a54064868b103620c417d87bb0ff2388470a91911bd62bbc6e08c03174d08e6aa7849d1c02033c0a885708193008400f80010cfe553c209847d0d263a541e2824925a6047c031845f14663acc6848231051200b42198a2d0d2e0af43a78309047239f4848906b20fa424c79f922d058e032470a86e9174d08e67d19221019a08e2184c309088e0f4c9cc903c8493007c1ad801f00660084a2a8335078a00041bc841100c6274c13e84ad0706125408583352a9e1a241c68248895b0f1413e8fa3092b1a0c24a4411803e0d6c00f8033004200041bc9455078a19fcaa784970cfa018c208849506fe4d9408587010ae20a7c95282050b2a17d4a269230892b17d407144118cfa19fcb248fa2803f00cc01094552766007c74a82530002018c20885f509ad007e019802128aa4ecc14380330042000400f849526ca51549d984110d163a541348265066a13d41c08571079a15dc710869524f91256a2a93b304d2099419a8385070609f49ca401f80660084a2a93b3000210443458e95078a2ab413482650cfe19f4349949f247e007c947936502be15c450a8e210aee49f4243c3d319d5007e9ca801f2b111046a36943c87734d940b18d1886f3515429c946d027e4dcc09b894d1a89018e019802128aa52c474a806306f2148c34584110772094c25c43b98822018c2568131023e3a541bc8033004251540008523087e0f1453e80b102de0cd4293827904fa15fc9ca83b90706383c9b281790e0254842438b530d12111c49385311f650ee613e82790bf219fcaa7949f08fa00bc70784950ca64af427885230d160ee2293c0330042515474a800100c60de429185f9095a1a2c4e9867f2a9e527c23e852706fe4d9438081610ae20a7c2738b448a4f3e8c18582fd1c1e19a427883b88823018c25681311d2a00cc0109455078a00041bc8a7d0a4e094c1328411102218cca0e893b1495149e03184ad026200cc010945500020de453e83351fbe17e2256ce9500660084a2a800100c60de434585232766094c20884ad097113d65a88f511a9d12e68f78e0e895b) (q (ReplayFast.packedGroup 6 0x1af43c5920f0f3e12ac92e8ceb027652bc064413b99222bbc9318e34823b000403883c50ac617a40198e95023a23ec0a488a911ca23fc4a7895b12ae094c8404131864e108a08ec00100e21a9c1e28f431d2a17a4707868d1a5a1af43c582890671038e000864b0d4e3354344826517c9032e31d955b10823dac1558d4c819317bc0cc4033878e0d4401940c58d1a517443f84fb1b8100ce00085e9006501de2f784a680673a541c58033072e019670783c51c3a1a340644033800217a414a8001071601c42f38e9507160f141cb82c7071601c400086a7035e00cc1e2856314560e5c9228e95127601942ad855328de1a0c13d4065800210f403281370db901962aa8b4f04f624ba019ce9500020e2c1cb8071078a577c35389150066160c481935d2ba500ce0d88d2d1c3a23a43468288800300cca588000806700041cc91bd00e100764bd84c080030efc1e38001023e031403b801d078a3a543458ceb1c4200cc69683d31f2219e49df4001818a01dc0008065003a01c41e2833507163a549d9826504d21a2c97e80cb01c6047497b8b510772063468f411d90624654557862b107e13c449593cd015258f427494bc81c71a2c065883125024654907882325fa0a1c1188e211a5a038c97b8b510772347c1bf8195034a43f4517829709e2219c50940e38d2a0bec6e28623284d032e9e593b10bea417a062c0c506b6031403b800100ca007403883c5066a0e2c74a868b019604c409d8fdf25fa2e8491388b3005a09e412889d305623eb434985130a2e56649fc8d570b1e2abc38091d70412357c1e69640819701dc032801d00e203141e2838b00023a54b0090170bea543c80a40c580ee0004032801d00e20cd41c583c51d2a4ecc13282690bea508497e9227234a343480b4077818a0d6c03b8065003a01c41c580012a2a1074065951f003a01c474a800100ca0e2c4f085dd129d032e00e8071018a01dc1c582870002099456e85c7066a39aca0240c580ee007403883c500ca00042fa833507160d7c9d98137028a04fc065867d018a038c08e827d06fa058c417946d162d058e5d08163257a145cacc82311ac1058e9e686530cc258f406791e8823b0a7c9ee832515a258f44ef84c481c709e48bc40c5827e05144ae8cd280ef007403883c500ca00042fa833507163a5403b8137028a04fc1bc8477272222cc132827904a2281c06292d10cce0ddc118858f155e340c85540c58cc2182c33192aa80ef0074038838b0755019600e80711d2a01941c58d3a80cb000400e8071078a0e2c74a8065023e01dc34580c5026204eca448ecf01c612444a69227249617e403e829f048e46cc94f841d29ca483c8fd94011b9d0316345811f2c0238749078e2123f63ddc30f8b7f101e34b203bc00100e20e2c1e2813f026e051423b94892722099484a4065803a01c41c583c500024ecc132807700ca239c24983050d0619f4a4f8f8480cb01dc74a801d00e20e2c9d9826904ca094c19a8859018a1a0c33e8cd900ca1f32062c07107164ecc0008335078a3b3c0718491129a057c9bb4077803a01c41c5800118d65452032c16325420a0a00ec3c50039018e31794591aae3ff200ec06300ee007419a83e50d52000403280c501960474417933d06b6093c098813b03364bf45a2802f04f244da127c6a9181e005c029804b0ad2131426183e70a362aca08ec07700ca007435480630002031406583351b6e0a14098813b06b604720cdc6a91b050476354833525fa17d4990811d005e382cacd8c4a823b00b413c8fc104a1032e19a8001027e04dc9a982790869031619a83e50d5218bca2c95b707ce032c6ab824f257a49541c2406380ee007419a86a9000201949d9826504d2031403140cb8c5e51646ab892a818b22ec4178ccd0b8e4bf45a94063803a01dc9d9826904ca019435483350002018c06285f526420664ae293832b32320470584c2818b1aa474a893b0239018e317819a803b01942fa8063023e3a540328001018a22ec00e868b05a60664af384aa80c701942fa8e95003a019400080c5117601dc169868b095620bc0318199019610ac1298269286e111415e42d38d16338c6428d1d246e35ca15ed10d0a8e48da065c35d0d0e1a0419b949f267a41d44ea807503260a7c52689411e1d031600e80651d2a373c2fa801f9d2a25247078b6b03310076031813f278e000403b8063027e545421e80cb1d2a007cacc943d01165644467888711ca23fcae6801c803f01dc0328063027e0af4000801f01120314a5e401f9d2a018c000807700ca04fc15e9515083a17d456e845903323cdc1ae9437125618dca5e92590bba007a15ec0010b6e18bc132819b98ce24aa065c0630002019403b85f50a2e1f04a3888fb0a2e032c2d383550b12161c5a286690c5e1b2c8768c4a8197145c19980cb26fe3c9492c819b0056006c5b087d8833747242518fd701a218dc61d40cba8e223ec28b80cb0056103426092590fd61f62065c4452b5609a48e484a301960d72031c0630336019474a830883373a540328e0f0002066c45d849f27bd066e0cd92ed00c6019400085f500ee3a54707868d046234b467586bd057a1e2c20e938d2a9625cc4da9263141d0af634688170d7a1fb43c594e30c2d066e031823100ee3a54a23855504ca19fc7ab90751e61018e03280630002) (ReplayFast.packedGroup 6 0x15e03a8056888f029421c8ee8886b11f420e93d6804f00540138445294510ce068830b08aa178a02bc0a5027a10f402b443187be1cf2217c08d20fd109e014833d04f24d4a211cd0b153510663bf962927cd105e4978b468823000421b877f27ce3ba483393ae849319fc3418248881b012422244019fa6183a1fec51524510fde2c591fc87db123427184bc87730ee403f43bb9652159a1dcc0f724510eb61ba8611056a00ba124c2492a210eae0629582874f144421b85a70aa6156c2d78fc524ae12fa1d1c0512602051a1cdc32d18b10ce61a08338848f1a0c1234399a8ba1f6c82543978d5235c405e8bff0d520314369870b0b0e31d21c6c42d0a990e2e354863b04fe17bc2a743858d5259aa1c0c6a917fe18bca2c8380870758945fa43819ad610bc36940cb9126032a1bec2a126c50dee2fa819886f316cc30f85d686e710a46b6435d93ce27c421389dc86b72794494435580fa0d4e07b852886a3155441385532a56051a19cc5c52bf100261b18008866f1a0c7df43358a761002199c83b211d0c6ea3887568613228c58a430580024bd217dc04b08610bb6346924285a700fc3a842c784b218120eac04b03a90af61439312856706d441a400985ee0022157c965278d0a268c590c6850b11fc60e42838c763daa13dc9df1ad109ce0bc92a50b5109a646585ae84cb52347f586192a19093eb33860e848f246430742439b2a4f1c9ef840d1a11080e10193c084731aac2bf82bb23460fb44ec4221840a1bf2104c4730b4d080ead38d0883670bb41fa82208327080406940df8326037c0c741b185923dca006c23b001e00320d2c0bb0a5506363308f1082ef254c262416392f6007449b85ae82c30f9c63a4149abae1c6c2d74145941e11fc4f4413b8a4644f209bc62f102104c66dd8e2f08fe394a08ec3e105664baa071c2af1cee241a064c24326990316321864101a502c6292914c80ef50e429a407196fe0e8c6964065992a1a7c70a40338f523594458401f8c5e4ccc307867d049100061df80010bda000401980b1003e019403883350d5609fc520838104063d441f780d1061601dc5ef8b1280ef0cd452086ab0702080c0b381130a823462032c0010bd2019419a80c5078e02c474a801f019200cc000827f0d4e191c53e807701c6099449d8a9e81c70cd4000827f07ca0f143538e95226e17bc2538ab9253d01de000827f0d4e191c03b93b28193000429c946d162503160198065066a000413f8a410d4e0e041018e95022a49542d893b304a64dec7074065878a01940648e950d16000425582d30bde46e43104065878e0f1400f93c7003e14e400086a700ca2764a368137028a2bb407189d5105e17bc52b4065803e2a0c000401f80660004032801f00e20cd4355827f1482493c0b08f5107de2c4c068830b17bd007e74a8001018a17a411c801f00664ecc000827f00ca1a9c32380c5016201de74a80770bde099453e83c7066a0f1400086a703324c8489d8db327062c4c01795990832130a062c065003e29f41e38335078a02c401980011d2a04fc2f793b30bd209947fb91491b660d4a00fc3c51d2a031400080c905a617bc00f40c98ac60002062c3c70066019409f83c5000202c43e88e95018a022c04480b70186564444388ff2b9a04c2062c03300ca02c4638813f0c423a5400087d1018a3cdc70e852523024532062c065027e00cc7ab80b118e20f1400086a706ba1a24134864b063606bc42a8dcb2a564b742c884e11ab10196058803300023a5403280710b1e2abc19a86ab04fe29041c093530366080c7a8802b078e042c08b811507de4e842de80d1061654cca1e85fd05f5019674a803300021a9c0628065066a09fc5209557280a0f1c08582730b624f4c9d940c5800200cc032833504fe555c01181372879019605880010fa20f1c74a8065016300cc00080c9066a1aac13f8381023a02c409d83c714fa191c06289d31ea209945a88a9c818b3e3487d88970c764542058c11d000203243558335006609fc1c08a41040604ec53e86470162274c7a883ef129a192c18584170bc502c600080c50bd202c2062c001019209fc019833514821aac1c0811d0276191c0a495df07ca0f1c1e28e9516862a446a488ff199234e46a88fe9032e03141d38d148163032401983c500021aac19a827f14820e0408e813b0c8e05246db95df07ca29f41e381b31d2a02c406280b7110e22a44728957127e256c9a3819705460c4c82440c584064ce44bd956081631a2c13f86ab06a602c454e864b0a86103c20a85ef0bc6148c0cc86190b86203c0628b9e829316f431d83731f6210542a1413b823a000406486ab066a00cc13f83811482080c74a940524aa4ecc1298e0f0b621a2c93d411d8066032419a800104fe2904355838104060f1c9b2811d14661bf492a953c823b03240198e95023a23ec09f894f0ab642fc9d9411d9d2a03241e380010d560cd4019827f0702290410183c5280a4d4c92a86830b8216f463b8023002e4ecc2ac8eab04a61074a28813b27ee4a741f785db045e0c2c28b811c82771aac13f83811482080c1f295df0bd24ce400e80ef16c2176408ec11d23a2352208ed1d1015e05dc5728e5320f6287a064c3c7000201c41e28e95023a179c34585630d7a1e2c0648b43152231a46648d39075a3542064c68b0ac6)))) (q (q (ReplayFast.packedGroup 6 0x393417a46ef99d6373c7de8c208a0724f428194068dd3055c4b442e185c23ac236ec40705e91ad674a8d5119720f3c67e469d85320a2c00346978d82483234ac3cd0dae1b542bb8619241a0fd432e468b8b561af2342c1a914950f6634e83d9172919ee348921d0cee28fa33ac4b50b26450c982843f2a5653149e3466594ee04ac64246638ada5472329c4e1176115ee346857a8c9f0064aa3464ba1463b2c23290a88c9315742c74647805e256495d4643829650a44cf8fd48c7f159c586463b828224ba318cfb923cd188e19583d5220d167e094859f0c2f1dc43e1861685eb0bd43114617869619e45b442f59af2185c6bd81991b0239543188ccf1a0e18ec17a8d7c8c770f4c34892ee85eb242448686171af606646c08e550c62333c68382f50be635fa17ac3d313323ed45d986f723e61bbc07281e705ea187c87946318332360431d8d7f177618c231dc5f30332360468386171af635f430f88730c630f045a4462380022f8a0f6c39303d9185e2f686b48bc70f7c36a4433860e10ca19bc1d707950b8e21b877f0a2216bc4d293e71dd21a1c2d396590d3212f40eb83cb01da0b8c16d892f066e447cb1345ab8f3a1ddc3c590028aaf0d0c1de44f59b3e369c3118da2890b0bac24242bb87860aea21ccef11dee157c75f404d8a26139421c804d09891396120800104d50df633b837d28f5129e348861d0cd61bb4418884325021b242af87b0894309649984345868a1152248c6911241121e2888de0877302f405d83e886b31aa42cb431f83f207ec46442c5a65a4e6c78b865084eb285c4d683d513950976a9489fe84733f0c770817320250886770911108c64432108d09b2146118c765413ba3b24f12090d31d08b640dc6b14113802e4ab2058c0bd265d029e40283a88133034c96b81f92b39017e7b28e9f08c63d8a01dcfd11d5a118c7e74035827608843548199084e017c2e8838b0bd217b4058809909ea00d4250900f1fb61394726930f1e9500d60da90e7033210c4354835f1faa00d4a698f670a6a0f2401d91030b5648dc41c842b22322f8489e4035806a44f47268f4b04ba137c7d38d5a806b3bd487380b1006a029ca91831e806b3f5401a81b5094a0d7c7b3827521920f24a9140998462423c27a890f2372084202fc2210d52109c0cc813b086208e409091bd0bf2439c32a805f093e451404c94d319da01148eb807f01ea3d9c8a6908f2232511426581130a6a0b1488140998bf235ac1e4809882431aa41ac8601248e01440228053053e1e9c09080ac8473088409d91bd1faa078c2aa8616844304ec1af82210ba21aac2f6842721ce405c0f1823909421244021833b036a0ee4807814d25363f1c89e803121923d9c29184a504ea139477a427584ea035caba874a8773209c3188552847317b480b8fd5278e0ee42f485ed202e26741e186ab084e02c41e484a7090e44f411c91030b5648dc2158556894f0124a918475088a4a5403f8007281652e21dcc5ed202e4f1c7ea899d07861aac21385e91faa3bd401a85ed278e26740da90e706be02c425283c9063e200ca918f67294a035c04d82390e1248ec881431f853e43249b884a72bf6356a110c13b0bc650cc2fc8359202e078c20a83c30442403c89e85231afe393402283b884430d7c413822106fe3e8c9fb80cd063e01fc11a94188c63088413d922106fd1806ad3814712b22a622f1d4330c62405a09dce950bc617cc09d8359079217cc13f827d04f20a3c04cc6a9093e45140cc86551dea0d640da83c3056e440c72684652a4640d48a690c905860ba4951803701323d9a24fd31d283e1b4a09dc5e3027617cc1e4835882770a3c2f185f3202e09fc13c860106b218c424f90c9094e18ec21f813a8c7714e452b822117fa15d49ac954a8c634f1c7ea8617aac6373a300c41506b213ec6e795631faa127c80790c91c9a18046cc435984620d62302c60d05c917f61ef83ca8bc709fca1985f88bc3138c32844ad967a40cc5c840b1895a02c2253d5671315078e33f84a682cf3a54557411782ce045c0bc85548227078c0f0901d0226414a2eec07f02ba32fa255c68d0955176e34894148043008437f45d9ab4e5342295c31705c90e9e28885a7074e59642958596882b4c742098459082a15ba2ebc413206e4ad425e45d5a4aa156a2dcc5b92141170e2dc921c8b83355c26045b7841e2b120cec26b2a4606722bdc68f0d2230222b4c5172979124635584908acf2dbc0958a44884711f48d4433f814603fa19ec687067a0cfc41385550846051a205d5a70815155e6ed8bf0842327e46eb8211157d152e08a91eb02cd151ead38adc89eb1aac213827f066a13d4497802f09421552131c33d04c5150e24684bc8a5702fc24685092c79149e9f386990831147e12c9080894f1a0c34394048443044c11084a68a2b3c2ca7144fb866a04d421e81410ab5128619f810b094113d600b88270d0e4d4a26bc5b328ed133e2ce88130cb112fe026959889731d2426784c288631aa421843739b5210b41b944ad9b22392c7768da484c7098cb1844ab90fe47447c58c1d04b22e8a253c5391a31128613f8a40893f014413544958d520f7c49241c78a2212f4774847d012246a42ea81c6892329040859352890f153c8f294a507da444a23bc0bf0a2a4c32163c2a3058e557203ac3e71aad) (ReplayFast.packedGroup 6 0xc720e0c69f0c3e0f546164035872617dc01a41bd8e7e096418982d10d2209141a781bd237d02be4b6896312ea425c4b840338bce1ea47c68583015e00cc11581c9208a15cc33f878907761e4a019c0af006602bc000858329e21d3c7c68721116219fc2b790450086169c7a08185152a0f8436c82ff018a447cb088719053d02be282858303821edc05786a11eb6232418f92dd00360ecc48140af83821edc2c18001015e07e413b88850cfe15bc822809507720fa406882a70a0109de057827703810a9e04a831b045239ea13bc1f900021edc2c1830b07d20ecc66340af800207043db8e951f1a160c36b86d905fe19fc30c86370c7215bc8228b89152a24d423e80950826065411680f301da235c939839f0056127426283cb04120b94b1c819904a60a9c0578ef3186a049450f41c19f1a160c1db83f711921b5c36c867f0c3215bc822847d27e207d422280c5223e1f0453d93df03823a542fc8479053e063ca6b825314523bcc50f41c191923a540fa81950db211f430c800104160e7c11485f90a2209dc1e081c11cc62e9c72988731aa107065ab88010e72373c56781c1184111162c194e687ef160c7a08f8d0b060fdc57485a687ef07e4442867f208a4fbc1fb80d107c21404442867f208a160c2b7867d0dfe08a4939802b0b4e184424e85110bf10fde442867f1f1a311c06943b79f1a03e417f9403109a0bf41db866d11090ede0fc8f8d0b061b3427487b5045e585c92842ff81f2160c36b86d90cfe0bfc2b784e9076d0efe5438a48876f3e342c18b8913722b8c82243b5a74e59da1d7c00113210e96a1d84b086831af49e8879d09e254c41ff41cfa94a14e49e081cf2a490c360e89524852713e425994a12c650a2635085a904f71694787427785124d5a0d4cb0d16de18fc38b418d82561c5a0c5c18b09a6136c8b6418ba2d613548ba4145931e27144fd9209134d03be0a28a28815f3a5460e86b5242233f2054d2c3258e19a204fc3a51dd501963328bc0809b13d46d38d111e5e336a00dc3c300ca0efc1e080af0926027c272804d00361fec05440af80ca0efc1e0801b035202bc2458f8f1f8a17a42fa8293050e0a5414b87dd01de1c842c18431031a03241da86cf09ca4e0400b80510bbe05b40c5418d83321a041a083af0daa548c0c640ef878201941df81a90be617a42bb8277068203bc40195231e4909de1e08065077e006c0d480af1f1e0a4c2f985e91f8a122c06483b50762142a077c3c1077e402c03283411d2a200ca9184c509e20eda057c1a9078203bc03283bf003617a42fa8293050e02a429c87fb15f636742ba84e5076602bc330830d1aad02be05786cb125502a605487d7097906a603283c1077e006c04a964f198e15bc33f83b30dae02a42f480ae8153144c3eb84bf09850196054809f00c9069e6f183bc813f124c59995e92b76184c34281a70c662bdc6ab809e81df0054a3692fc80cb3a5403240af898203bcb1e40658bd201941e081a9098212f402780af299603be0779434815f01940d484c1097a013c20e9493078217cc2fa85e901521c840cc92b5091e1114089802d0a7e09ec2ba92df07ee532492c8b450cd209dc057864b22fe1b441fa9108891f01940d484bd083a17cc1df964f213e1b142bb900b04ee317c5728f4f1c8109de6a8887f1a9106a62f985f500ca02a41df86670cc2123c390851b28da14e46ab857507c206a41868277066a332a28dc51709e2402c0138d5707c2494c2bf448f8a2e0f0c33086670a3613c42f983bf201617a48ea83b70aee15cc0d388b71aae34b41d99369051a0c321dbc831232a20fc315406581520efc047848b091e02542b683b500ca00641a08af90aae1e041038b450cd2145c6ab83e1269d0ed604a808f0d020ef410386cf168a17a43c086690a2e4d3a032c5e921c20efc04a8fc5091e122c047847d07861a2419d87dd1d2a17cc032900b0aee0ed428b85830b0a2d143348619076e2d5c3ff88470d8638821dbcc331cc90ed674a85f32016205c40d857f0ffe1f8427883b515de35445cc8e48876b17cc5ab86190d3a19a2054c0a90926123c3d18fc5076a17a41db86892872171a1dbc3c10152124c24583b70f463f141d887a5077e17cc80585e9078615dc28590450d963a5433484f10aff20fc702450b8916124c93486690a2e209425a84b709e2402c7e285770afe4d3c35680cd040a0dfc15c8391003200a4a6a81570a151e962f985e90afe02346208b45053250e42c6820511e91e8e1df80948a1720fc56240a987620edc2ba85390a7e02a426084c30a2e144c285844500321e92054c3c107860edc1d887a3015258f400c85170a161e9633085750d0619fc2b994e50daa537406685948f470edc2ba85390cfe0ed428d85f51895062e0c589a28cc74bb47bf8558874f00045df426ba7c20e9a0e6c1cd0cc5073e025810d039e051a03acd6b0cd201d4385401b805a006c13547a19db63be23c9c9350f13160c442830b0dad119e23382f48f0313bc368942e8eff31b42c7475f8aba128a3abc9df0c1d1d462ae85928e9f01140c18001028d1d161958d8b28e51bee37d87a306d104460a581470222154a381c7a50e061efa399c9ef042a259a38dc6a10dfe4cac36a42cb85963ccc3af450d992e1432380c31f046912262448d632979129e1e984a68def)) (q (ReplayFast.packedGroup 6 0x26418f89370bda08bc07d80b70cfe1aec01184450532571ca6c8117078214f4939853b0d060b043078615262e0ab40178199296200c42699075222a08ec9c982f71d6e45fc5aa80ab04e21d2c00787071d1e39e474680dd1ce902ae8158ff3205a264c2544099879208c42aa86830ab64f1c011886d06ee164c30785ed0cc21782047c40b08a9010e01183c90462010c047862d01560264a3885170916169a04cc3c9078202ac02182310132010c04786610792008c1e2860f0d060d42055c023011e0f24118862f1ee202aa047c0230086245c04740ab879208c40198023078a091c1a8408f80860f2411883c1011e02666ca8376811f0f2443683c12622010c6068231078a1694a5492e31f2e151c06081f7009a10f42fc82bd04fe0a12026c3b7014a130a021c3c9046221b4011804d0c160b541568043011e0f04055828d013209fc0659311026102661e4886d181a08c41e285f905023fe47b8809906a102ae1e48231181a008c30582db01560b5414f839f02ba17e44888a5701dd0576355854e81df008c30583c9181a08c41e2891128620d42055c0f30bba0a3c0ae867f0a7250c42a78f250bf10136021804d29a60a6c172404d809a010c04780ab05ca0f2407694b7046102ae1e4886d181a4904426829905160dfc2038620809b010c04783c910da303411883c10b4a03eca5495130b26571c96b82e50aa607e4190828b05e20af2021c3c904620f041e2941704ce0a5436e94a90b260eda011c043079208c401185550a7614f402694b7016e0c5a026c2310b4a571c06083168047013402192bf07923034118817901561694ae381f901de0f24ae383c500a2051c01183b7078254ac2b48181169a2ffc15e418187820604a58829527a9060614a828706fe0af2077c3c9078a014410483b681570f141e4804300a20edc6b3841d181a01341ab811f257e094c11883c10416169ca5b965901563a5407783b90bee0f041e2839f2c7244cc35a818110f2383a077c3c1078a17dc1ac96390d1216c4077834f030330ac2ef8bca81df1dd43f685cd1c1d02ae1e283c92b4e128c26084b0809b010c95f83c910da08c41e0820b1d6652a49e3941702f23a541e483c104863acc29c80331f460a541e0804d28664f52026c4b9078204c4203837f04fe013470a4043879221b4606823107820f140c080ab28da1bf42c28941126e0b949e382bf0052010a057c29b05321e9a055c0ef015e02ac1e4886d04620f041e294b7076e03e400c933681df02bc05583c910da08c41e083c50b4a0edc2ad85532b8e006400a81791f0619fc0fc82bf1d2a0ea417280ef2a6a072c17885f7053253f2077c3c1057e3b7a057c0ab07920f04606886d030208c410580ef0b4a571c0fb81f90412072c057919706424c1499b40af878208241e495c7018211d41e295350a8e10f414282bd169a17b418082990d720b9415f94391ace1f1c8ce8715015d0c061e495c701822d341e093d4857b17e41cf95d302610a161bf89592abe0e4c2fc41cb87820af2098d3a3226503be20e80ab07820f24606886d030208c41e2820b09124db474a81cb01de10ec2d394b701f20b9418082bf00524a940a385550bee58e4805829f073e17bc1788e15079a14d41429677026114d690089d0850b4d2c7578ec081df0f240e580ab07823034436818104624db4244820b260e03bc1bb94b70d4203e417293050a6903be74a83c1078a58e417a8ceb01de30ac9418a0e81df065c2ef85e301de04941428c008bc73b04831846520b9177ea768c208adb46f41bb41cb8ada08c2055c3c9039603b4055936f0ab5072e1e4886d181a24dc0fd8231014a072c3a985a683970f241e283b683032e240e580f9256d045e0fb8181022d171e11690848b07492443f457fa3ce33a2236c58908da53ca17eca8501a61b5417e86688adb03cca5b45338a66257c4bc8215130514ce3c18b3b1461146e39989c48a171ddcac0450582521c5a280cf451dd513e67af80e901b63a8a26ac029004631bc08940358d5e00d2186d3c70a720c3481044b78bee0bd2132c265102d0e7e000839e876f04442ad437d9a822a9a144c98106fa0f0414494b107d50a262f683c105ea0f248de839307720d1c01986a10d220a6414a94b709e2142414485890da2140c17280a50ea612dc08886130ab627f41db945d2cee186c21589f486fb26041be91bd09a90ede4df89f3076e25b226ac3c10bda50cc4d082f51412271c26a84f5854e3a8226ac691136224c424e437d93020f041c984d513420bd414e83c90bda04849ad841d13421a4443f86bd0dda59dc491878b108626fc4e78a2706fa288a26ac3c90d221a8401991f91192440430c858905320a5426a80a328be52da26ac2e52b5a146428144d3852a498225fc7c709674d6c17a44a1ab4e12c224ec6ed10861e54907877d07aa1acc1fd83150615123e84184a0891721b4606851703f6165c4a094b702c6124c6604479a8ca51ca1ddc0cf07751116019876c87ef006c45d43f38d52178a139c04b215d042e085827282ef528c0bb43bb81a20fca1dbc12b0a66065c5328ded0f1d0c6e094879686170cac7e4882d0ece478426d81e71d510bfe6518e4507aa34f2132c6f10f721fb4a5584290b620992153c5b30c3e210c42288470fd21f8c37894e306ca118432c427787ce) (q (ReplayFast.packedGroup 6 0x22248f080e503ce102a185cd27191e0f540008c1b0d1a58fc8d38e9d24021bd442180e5061500f601e8b7922aa3822254c12b08f1128e01e8e15093b3dec35b449b947e19e47c8448b96321b9c57f44898cc204ec369448584fe2fd4552446fa0c2416c2318ec28103020424e430b81020c2a222c0810e750b4e04082d2887702042be441781021332205c0811d51000e040800287e7020437040b5810202d21f6c0810e250046040801086fb0204371437b81021d920c4c7110312281a16ed051209e118c75f42b3887a24ba137c5870a05096e7078e1d16fe06f412c8acf21760f0c6754255ac1607fe2fa82f483fb556c70a41e984b22aaa0b9c1ff040223220a9c6bf0be6016a056caa1015901b66fa805b80da000461482cb00b6374c21581532326283416e8fa104b20cb45c583c119e1054e0368dfd000230a4165805b1ba610ac64f832b1f42585c506406d9a42016c0a98dfd0002585c036868d241e47b460383c907822ad467082b323cd054e8dc82ca80db37f4000806d02a62c041898dfd00020b2c215920b29c601aa0a9cdfd00da2dcc165842b29d237f2036c001180e01b45b2406f8bda389202dcdfd2c2e016c4fe406d8626448c43987951e59016e02d837c80d717b4613405b9bfa46f402d839302a60b2c6fe816f0d4249146fc845f0bda0a649238d2104de1a341658df3079240a4561405b872605bc6fe81531bf20b2c350845f1d7a17b414a828d0532491c690826f085e0ea404082cb1bfa117c9238d2100de016c035825b062201b486a902721e209540b981751fc2428c0fe91a120c2195c8b781e922e613dc38986d10e9a09c49c9406d81020c44165806f00da118c2328c891bee0cac8be844f089a203412a85d322724032137c25b06262dca12dc06b224a5524232910e82a70e4c14e8df9051a0a646fe816f0bda1a84165845f248a491c6fb8c891a420cac8be825b04aa020475b8eb91e023b74775815302aa113c226826f20750ddeb0b8dfc85970b2c74a8377096e38da1bbc37b1bf90b2e74a8dfd06ee3634165837d07da0f04679832d147e24fc20582ad2c720fcc092812b140e375421d8416881738bcaac8e152c6e538c20e83f3823e58e4095855b1ba90fb66fe83771b1a38bc71a85b5000211448d3883110161fe42f78e152cee186ca4e945d083a594423e84f1097a36c21bfc3c119e50b2e6fe8e9506ee2e3469c82cb06fa38bc1bf8b2119410dfe1f98a4317190b2e1bb837d06fe2e347178cf31a7209641968313115e0b2c8be8ca11c6a0e2c70a437f86fa06645b98bb30bde5384715437d800230521bbc5f703310d5e094861686070c0c046894317dd0c3610b8dc6860317dc1cf419389c2064a16dcaf115de187457a42cf8bd2385215fc8ed05e906fe917865c812f300452f80971619021622782f4810712341f6860e8103020c41188370101020e35b808191de0ddc04280810002222a040c08506ee020418688a48103021415f83771272020c04082cf10b6083c09281bf0e6a47b4a3a94b1111d0b3e04283771272464c44796170bee17b4455889512620f5427a88a0810b24e41ab82cf05b6021418094b110b90c0649c8357059e0b6c042837d10d102160408085059a1d8c40a91932c2e17b44988bed0c3e23441be895085b70b6c180837d810202146de42db85b617cc46642db8be6464c43742cf86ae0afc49c8081010a083c09282db059e0c021abc001057e24e41ab85f306fa22e410782da86af000415f8939115a0dfc4c8820f05b60d5a1bfc0012c2e17b42f988c11262070445c437da32626421bbc083010a0f141bb938511690afe15f887c86ef0f0446c430d8be624e215fc30d057d0d66094862285b7020404282da861b0f24000830d11690d5e2f988b8861b226c18683c311b10c360418081010a1ecc789878704b21d8418082cd11ed0c062f9894a85b70b343ae841e824f049c4c842bf800222f415f83c311c50afe041808527090af600a95c8855f15fc60b42859562345410a8db484cf184495786148487038417591db090908262ad855329be18ea022c55b008a0eda0aec15d263107de40f8827202215520efc5cf1379072e8e18eb50b5106062378d5c82bb17ac98f4131817a4a9a08bc4ff1d2d03be2e991608157264431889bc8133479ca398b10811f45c481b917a809b1354a954043a2e6459c2318f08807b000460d4023977204ac538401d815602648eb83c904620f14606808f008621b4011831f119208bc49b85a5016e00742508f1080470f2411883c5181a023c02180ab0132008c43683c50792023c0268053028e00a41e08d9506ee1d4c7cb81df2b4e110c25285171e320b6416a80ef26d652c414087c721d2433c88e8f6d007a455a077c5e10c121a8c9a1404d87920f046ca8377078a154c0268683277a0df2055c09923ae0f141e48231181a023c02183c1015607e40fd9659063e0abc2c980dd8aa619fc35d8393097d02ae04c83c904620f14606808f0086008c43683c1045e24dc07d80f9015603742b640ab87820f24055837701bb0c346a040ab878a569c01986a109361314029814726860a543024099879208c41e28c0d011e010c0118555278e156c33f86870d76026418f822f016e02acb1a843d125e0a54146962681570f141e48c0d011e010c118855510da) (ReplayFast.packedGroup 6 0x38bc49f85f505ea3614b058db10a2e3f342eb9659080e0a6c05440038d223a542f9806d03e637f465080030ba2041a001c06d03e637f474a8e2f1942000c70a41f380b63a54b0b8ca10bd201bc74a805b2c2e38bc35f82cb1c2a16cc0f48b8d03e640246d841f38d3e16cc1958e9515b652ac17687f10a621ddca85947314b63752036c00117aa3a540368d3880b7016c505805b03e6283474a85f3140d07ce000805b132227241bc89ab1d2a281c0a981f286f3016c74a94b1140d0b3e21582f483e711b46fe41ed84d6111c20c405b80b60b2c9d681ed00b612da0f6c05b0596000456d8d391856083c092879719e60f0471781ed000230ac56d805b05961afc17a806f171a09ac5398dd483db38bc0008c2b00b60b2c69c8adb024a083c3cb8cf32c7e1ce41bc83aa80b7016c0f981ed024a3a541678fb706fd0b3e02d8e951c5e07cc69c820f03da04945c68259069e1dd43b887ed0f2a0b3a1bcc5f11b610b3e20f8e3727d20b3a0f6c00100b607b20f9c05b1d2a2b6a02dcac303e60de4a5885f31bea016c0e28c8883e70de4036c5ed1a6a23c434885f3296234dc0368d3318c62b2c0f94379a96217cc0008bb717aa0a9e61485ed184a309c02d82a706c10c2e001810680df079c2f9806e83cf00040f381ed9d2a30aa0f3c49d1bf501be6fc8d21000230540f3806f158608540f6830b059613fc2978dfb0cbe168c3ed877119de0f3c8f38c9b024a464c505430b842a1a448ff8ce683db085434881ed00b6480425b84ff061507b610a869103da47fc74a8cf283db08546fe82cb09fe488c679944b03da1aa465041ed842a443c8d38399240101be0f380011a62305c5698ce91c4607b4713805b0afa01ba0f6ce951c51079e0f68e2303da0de40f38e271a62000460b846d00b507b60f681e706f200042b48bd5042a11448d38c2488a31e543ed845107f515a66908691042a485c90d8451879a0f546fe82cb1bf2232427f949483cf07b40f38001176e318c64c8c9f0d2215a21bcc1ed03ce0de464f94111c6d0de61bc8d392822318a1bcc00108a20de42bf83d52822480c714457f8002114464c856990120f0458d437985960de464c8ca1042a14be27f852e86f30b2ca08837887570f045c643799c520de427f83c10f323e6c5c643799c5208541e0841f171907b60f38a6f03da504456d41ed83ce2b640f6805b15a907b60008a5314de11b454541e79d2a079c6fe8df906f22b6c54583ab078228ec0f68ad70c3e21cc56a441786763eaa1d5c3cd00020de45298691151637e41e0940d14750de66fc83ab06f20f0459c43799bf20de41d583c117050de620b8e9503ce37e41d582150d2237f41e08b8d170a1a948d392010fea0f341c981ed0e7a2e1c136869b06f1105e0008df907560f0458043ab80020eac60b8bd510121a3461243ab8d22455469988091c45079e6fc8e9503ce38a40a98e2283cf3a541d58001082e15a410a81e70d7e0b2c27f83df02a623242bb85a10fca1e7420f83c1170915a656d815315a9105e35f82cb09fe0f7c3ca87db10160f0420b821515b628ec8fc83130c32197220bc6bf059613fc20f85a11c622e321d5cd3902a634ca0f3c4510dd905c663785c50052006445185c7075603142b480d2825f081c1f841078dda1af442181e680071a3435e87770dda210c3bd869b0b6604bc7e4947307aa4edc90086b3020e189c3128171000507ce30f869b241e48b48d3945d18661f8c40581f31fb2196c17b84168afb4bfc2d5884a88db1a44944808085fb17d405842c78c5e145c949846d064a0bf2141d55907620a0a034c069058e1612034c2c70d4201c4019941b0d4e38543548693192a01a470744a99d2a15fa038c071058f00043508ebb26f901c603886a11c1d0666a4382f480e3173403884a903320b1c2be85850d42386435086a71c2a0cac92d8b7f2a0e58e2038c4a903320b1c2c286a100e2371c6f7801b1bbe338c2ee964d16dd177635080011d7658e44808d1680e31a847028199058e15f43508e190b0a12a40cc82c70d42000475d867f10361af439b87e10f16387400d8ceb0bba0f2403845dd959e04ac46d8d2c89531a843548c94858f1a843548c950d4238142c281990d42000475d8dcf09521a846d786a71c2a177470c82c71c3a186c61742c786561a84353867f1b2e2b3c1e18ceb1c1e177c23e8575032a0b1cb1c8b7e8bbf177c70a45dd8d4236bc3538e150cfa177470e862f1c1e183c23e85dfa19a07fa2eec6a11b5e19fca4190b50fed12a66d7842d1c1d066625486a11c3a1734350941b0b0a1a9c70a86a90d2617d40cc8c951c1e0cacb1145cd8d42373a254c6a11b9e195435085850d5232546fd85cd09522b3a2e6c6a10792096c69645858d4215fe0008c208afb19f433f94e50d964ea22b6cc9516fe2b2c7074469885211a4b1945698562499226bce57183e33fc62184d68a9f03cc11a4535ac6a154a27bc6d709de1b5226ac4e325c5134e9198c192886416211bc237092106e679481b91fe113367e286d287cf1aa41f38d6f0dad01d6333866100e912e62c690b2881710bc03a42778e1609dc334403d9c1200f49118e1486171a5ca2e403da96200f49118e1515920c2c70b80011836323c1958a3f024a585c501403d879200f20f3cfc9105a136c1ea832b0f3a1ddc37a83f907f6))))) (q (q (q (ReplayFast.packedGroup 6 0x50e1448984827f129411d82f522fe2d5417582c90c520a242204117822e04fc3758ac714da2b2c51c4117807a59dc60c400f813246f418080010bda4ad418f822f01f60a5414e82f524c20a3488a8c0d10da24dc10585f3022e003c0a0c03d17ee582c60c400f801e2b3409fc12505c1003e007803d1552582c563400f824a3c740398691068248040078cab0e1d045e8de830105ea00042f685f313221a441e080d704b2045a08ec32b0d3e0bb206bc985130e582c4be40c5930a0a244c44099a37a0c0400085ed053a0a3414a82990d4200cc2d780d70976146428485a90b123ad428182e501320f2c08e8f871e9a2602013c6130c2a03143418555004d0476000805300f604746824099a37a0c0400085af01ae12ec14c829500661a8428c85090b52162428182e50b2613c42f685f3083a0f0c09f8141023e3d340a180990eea1fb45bd94ad16ed050e60e8b0516162c1c30d880c82830774acf811b0aaa044a09fd1bd05320a542d485890c2606ec06240d7a37a0c0400085af053a17cc21f95350b5209a429480f101ae04fc8618554827f000435091bd06020f0c1d24117939a2fe450e40d7aa5605a421f84a103ee3e1c374407b857a12844bd85ae80e701ec69585f300e5020e12c848e80f700045e98d2500f6455459b407b80f60bd40418d2309fe3494346807310361f841e48a89022e271cb0b85ed1a5e587401e408380e601ec17a800117a6349406b9617232617b4630803d1596020c1e08b3681af01cc03d800117a634942f6803d01ae2cdc56594b118c1035e03982f51a4a52c403983c1198617b401e89c701061a8401992450792000c0d78a89024a065ca7691bd053a54da041cd2f0f8e13d203ecd250d1a01ec17a842910fe0994694407b8bee01ce69686b710420004a1f8bd280df00cc00140398bee00e2025c691235101165848c8c807300e4415800100de01cc503804b007210dc3318045073e504a039d3e7023e04fc037807327c2000c01c807b18422b3c6758197192a092c696407ba446134a025c04b086e154c341806f00f61044135404ba7ce121c025806f00021062037c073086e01bc1e394a305c501be21b855b086e2d6c03993e1007201bc2c7816707d6020a037c3c9007205040a1807300fa158c0378e1481070e7c9d1913480fb00e441540739d2a01ca03dc9a51d9e05c2039c5ef07823854000803900df15b461040399d2a10dca51800100722d6c03793e70a22121c2a984fb067a075433f808304f2109c2d680732552081caaf406f800205dc21b803916b6073c2fb94a300de0ff41e1855327ce13ec298867f0d06020c08f827904c601ec27885130bde385403e816105e2081436d86190002402c0f1407d8006402c55784232bfd01ee01c93e703b63782039c437053a3df201cc177000210dc03d8527039e17dc0008177086e528c03d80d700fa4f9c039923d046200e45578553067a020c14683e683c7517426b40d780e64f9c03e817700f610dca518c3f2552476406b85531efa0a3432982f081af01ec0008437008900e60008437008a10dc2a2845f1d9a07cc84e8039094a130c7a484130f7e1bec8524073800205dc03d93e70c9e151c21b94a30bee0d7c22f85d10b7a1aac1c5827f0a42554c0f6858f155e0144025923d04623b3483c90731e92035c039418198420494567407d886e156c000817700f610dc2fb8545094a117c2a98419008a078c018804b0d3209fc91e82310302422c8468f3d1d8e1c0c1b4407b886e528c03e839127ce2d2c09e8c6f0aa60cd403d827904c6353c3928ba928a6378424685bb060618420bbc437294605dc03e839116b64f7c9f3813d026631bc2a9833500f632044ac82790d062ea416b8317053d05de21b855b000205dc9f084370a8e32040f9c04b076d05de21b855b0283076c21b8de120de130a041c5390a7600040418437028210640258c80828314e429d80830a7a19fc21b85d5028258eca518647052a0a340f982f080f710dc03d85ef08ed020e341867f000210dc04184d907fa550a041c683086e175400080830832012c0bb80d104fa0bc449e958881071a0c76780830c76034c13c82b12b120bc20f9c437078648e4a51820883cf0f0c1f54153a5320b0c9b1406d8c5e1b4a035d1bb24d5000e690800300023094000800303ce054c6fe85f3185201b430f806a80db000c0f3806b03ce054c6fe868d0d3601b413687f31fb101b6001806d176e079c2f98c290726054c6fe81f309ea12da0f9c1e70d4a000c1e683d30e7a2f1a036c001000607cc61481e702a637f40368b0107aa48120bdc6910615000e00191551be9000e0368b8503ce0de40fe8b8703e62e2c25b800309ea0f4c0bd437983ce37f40a98df486ef1a4490a42a781ca10ea0fec5ed03cd07ce2f981e682f70f0c596410782f6142cb1f40a9885207fa037c5070a8501b61e4800280b7186430f81fc80073a546fd805b06ee01b402d9193000601bc64f8a6f0152326c2f681bd193a2c6c2be83c118a101be037805b0152000c036832b020e07cc56c95071ba60a9c165c3d50ede1dc48ca8795105a51a41fd42a7a8e6047ca3f855483e701b4083846d0151041e1bb805a8153000402d8e951856464c5db800300da17dc15382f480073a5400085f318563a54037805b0be617a470a80030722) (ReplayFast.packedGroup 6 0x16cc23f92b30ffa1e7cb1982f5277214742bb86d10d964284056853106d2350c4138309126a051a063c00f018e027c13740c78066000c23f800f086e038c35384a30bea0bd442884f10b4e00cc001800f0b12161c06340e38066000c007944f0da616242f485f5018f128c23f843705ea2144278866906d22d1204fc4a501c618bc2528033035e01a4036841b018e027a0d7c62f094a00cc0d7806d0daa2e3c0e141af894a00cc31782470cfa14d430740e3806618bc12380e30cfa01a4a88860f0aa60b547ff40e38066038c1c080fd289e06ba0eccfcd14ce439415281d9070d019e033843688bf371c68b920303710a16142920105ad114643f826e889f1d1c001444784b210da085c215021511068aa843688773a54ab540a79d2a029a21bce951c1d02b674a80ac81333a5404c405b9d2a016a0c0ce950301025e74a809684b73a5412d41899d2a0622032ce9500c90b6e74a82da884f3a5450342859d2a0a120d4ce950351108e74a86ee88333a542b344139d2a148a208ce9528350ff674a86b087cf3a549ec43c79d2a58e21d5ce95146d0e6674a9408871f3a5448f437f9d2a22fa1bdce95119d0de674a888286d33a5449d43419d2a249a19ece951b9d0c5e74a8e1c86233a5464a430b9d2a33aa181ce9518410c0674a8cc885e33a546d642ed9d2a31e2173ce9516bd0b8e74a8c0085c33a546d742d79d2a3452164ce951b690b0e74a891c85573a5455842939d2a2b7a13ece95148909ee74a8bda84e33a54608426f9d2a3862136ce9516dd09ae74a8baa84cf3a545cb42659d2a2d0a131ce95175d092e74a88a884733a5468042219d2a388210fce951be1084674a8cdc84133a5459841fd9d2a316a0f9ce9519c507b674a88e483d73a5446f41e39d2a2a420edce951501075674a8af4839f3a545bf41bb9d2a2b3a0dcce95157d06ce2148292836314e400141af855618cc736417782c212e406941698ade000a0a1c6fd0005050618894ba827f3f949e040ad8aaa4f1c298867f015a000a085c8c317f5035e014891a81ab1bb435e90bb0f2a1e2c1c740ada40e1b5c36a8e150aee18642dc40a7800230d2052c6952a11026643f91b11bd502262a8925e801f02640bb813f237a003c05285f705ea17cc14c81b300aa2df40d780f1011102960bb81b90366003c32a80a50a32143428882f52c2e05dc8de86a10a02218c922828d0112035444e81770a220bd488b82eb0a3202b4b0b813f001e00cc3508001014e2d342c4897b1f0e035c41e810b2b4e05a2085d4f91f0e08247ed81d1044208442378f2b190217ec9a440d783b609ca06ac00f0002050c4c840ad8d420234056408982ee140409f86a1035e06c404480ad813e2d32052c65502ee04fc8de800f015a186437f85870bee17b414c828d0366029417a805501e2445c0d7805509e22ddc01e85d308d22d62056c655015a06d40bb813f237a16642fb829903660bd402a85010086138c26a9607014a1b44078935b035e087c10840ad801e1954b0b81770d4200040dd85d90ab6052408582bd169a16240ae81f700aa029c0568587001e0004b0b8177027e46f42fb85ed051a029417a80d5035e445c02180d70da24d6c0f58140837700042bd945f02ee06e602a81b38bee04420d8c1b104420b0c86841b18362118c11082c321a906c676a82c31dc106be28081af1daa0b2475241afa3be118c0d890d482ef0a748de416980020f2c4328c80801f003c09fc29523790476239929680ab3c4423d82f4804f10fc02a811328ad003e00782992379003e350842f004e0b9400783a9013f00cc2c4826e801f0f248de829d2c2e0e4c00785f705ea17b42178027169a4c74788851901f60a3488b8eb50d4217cc06a80bb017a0b040198003000216641e081af0e360fa430c935b03d605044de811d027e027a0a0d4f917d605a478884f102821a44a2e416984760bdc75b8acd06320dec3b4874d2afa09c422781b911f104462f69246804f0f2401340a5a37a1a842fb85ed053a0bd4294849f1e2102668de8393073a003a013d617085e2d342c3858900661a8400082df013213c405387532a2603c428184b708be0f042f98529014a0edc08885ed237a009c1c9816a804f117c2f980011f0e26444de876b004e0cb43768a3f1016266c4b79089132d04fe0f281b2823b23e481f8363032e258204cd18f0b5d003e8de80330d420c0414c829505ea026418f800f04f64b742c3811d10da1c6c1f48937027e56b400e843e827f003c08e80010795047604c91bd060200042f686a1001e0c7c96e8587052a0bd4a1d8299083a00cc1158503027e10fc5f983a50aaa0f2402785310d06099c7a68b7702d2324460e8b5d023a2e8a0b4d4ad0b6a1f9c245803c827f02648de83010bda4ad4350800f04f600cc18f92dd0b0e08ac28181b51d6a0bd414e82950532524c0ec94bd03ae034c2fd82e7027e49848bf8b55047213e493f413fa37a000414a829d06020bd4930828d222a0a6409f8990801f0f0c04c831f237a0c0400085ed052a0a64350841d10da3034117893701f6003c250805307823414aa184c10c1a059e7a68117807a59dc5bb400f813246f418080010bda4ad418f822f01f60a5414e82f524c217cc20e800f0782045c4c88167143a09644c44167a37a0c0400089910d22050c12c8bf91399)) (q (ReplayFast.packedGroup 6 0x52696290250a5904fe4ed8a04827706c42aa4137a15a40c40ba8f08823b13849a84119836205a2080c0990145025e2bb879a80ef190404b807727fd03f62f784a281df113417a40d788c20bd2059c46305e902c623282f4815f108417a40ad89fe0bd2054c55d0b2d029e2ae922a800715c400140a38ae6000a04fc575000502662498002812f125c00140958932000a044c581000501de2c5800280eb068c00140718a7e000a036c5410005007600e82f480cf00540db4063801e1c02010c0150041010e2078088806709cc0a440319d9e0eb200fc0331981006e75d880e802f457c8a990cf21d2114c8ab40158be612a400a8437008617a403384a2802b0f24018801f002e006c036806300e200540ff40718be6029a031c0010be60b8a00ac001006601b460b8031003e005c00d8063002a06cc2f9809680db0054018801f002e006c2f9843700c616cc12a82e703d20bb2031c5e90be6128a00bc5f30bd217d417a84a3086e01b4000900b002e018c36880330062007c1f083e3079a0054b0582851aae19a45a283251ab101b601880150bd20004a2c80ac80c7018c20e843708a2005c018801f00da19f403a4063802e00c400f80710da619f4031807587625442038c0010062007c31780950c3218bc330826f0066005c1e68003000212f48058437050a02a4126405f88520bd200bc0150002005c97288c900bd005e00b8075006618bcadb867d0c1e0a6407e85932889005e00b8031003e0054019800100ea18bcadb80b1034e47e433f867d00e20ad4307819d09ce1644102830300a2401418840758be6018e00a800100bf09bc21b901b0606014621b804384b2073a00bc017006618bcadb867d10e9005e10081ad0056022c00a85e90066472408c86cb187e476400b81932c79005e10081ad002e572c04580330daa01c42fa80d6806300c400a86a90bd200041e583df067642dc1ee8043051a0e442a58388808717a42fa86a900620f7c021866105ea10c420b828f082a101a021c015000217f4385403b829608c448789951f5100c600a8001070a0f2a00ac5e9002a516404c95b700ee010c6689037002a18bc04c806d28b201dc021807500621a0c1274031802a01dc1c2809900da0144372803b0086516403a80332b6e334409d82f51ad6194c07884e124ce027c333862f1fda0b0432a954f0f2218349a18689026e0dac01882dd227e3fec02f8ee305de43ba028c03b05b2005404c95b728b201dc0218cd100da01d4019809f0cce18bc028860f2cce1a241b5837080a300ec16c801500ee010ca2c80750066026403695b719a204ec27092671ad6194c04f83850d0618347c08575002e4d94148805106da17cc0c44051aa560404078866706be17cc20980631f0e43ac77f8f6f0166408a01dc01500ee010ca2c80750066026403695b719a204ec2ae82f51ad6194c07884e124ce027c33383850c5e17a4000951105ca4cccb23868304a60a1c08e81cd00a215647c9803b01450146341829500a2061c777815f0c01010e04c806d28b218bca22827705aa139c999403b807629fc52c8ae106e6173a01dc43f05ea00ec1ca836f222e3e1c021896b06b603ba01dc2dd0f423fec395803a8147128c14a80b8802b005404cc6a900ed005600a80778782007a00ac0af078217cc21b819f267a005480d8253014605dc05d85f500ee30e421f952b19ae06ac09f40778bea02bc00083c10be610dc0cf933d002a406c12980a302ee05842f480990a72080c03b807905ca03c40e14099886e104c04c40a3864210ba00ac437078220bc051801528da3c0ca5140a39ad601d40bb82770176028c30c84c5086a1702057c5f3086e17a42518349015e17cc21b819f03b2198430c96212079076605785f3086e067c80d82530642102a057c0330be610dc0cf901b04a617a42518d6b2cee107405786610cce122436a842f0a1d02be2f480af0bea070e24f8054815f17cc0cf85e9015e11c424f40af8e1a10dc80d825303fe000480585e9094602bc1728669054218642e1419f8be609ba0bbc6a9267a35ac0bb416186461aa499e816109720c7208cc1ad230a04648f840ad894609bc21b824b06fe1d641bd401f8be617a425180ad04de516421b819f003e0fdc0e1867d0b8a01b4adb933d0bea16348e582f5168a4ccca22847d09e2214417041c387ee00cca8881c328820adc17e9444838718bc30783f70066070cadb80710bea295a0e1d511056218bc30783f70fa61b3cb33954081fb19fc2a98070803f067c056826f0bd217d49bc862f003e19a4495869c803f067c056826f003e164c0cf80ad04de0924019855300d203f461f806c815b0004181819f039e02b421b41af885607fa0cfc001201600cc06383c681c70cb419581fc818f01cc18893a512020c2a058c5e90e52544433e85c520e902b66058b2103f9027e058819e80c70bd421f83e7200e42f48588ed3100e41b2019c09f0066018c0ec409f801e027c1704063813e003c170862f0a2e02b433e860f21821234031858929e607e436c40ada8b2513c163409f813e02b4034800f086e00cc001826f0b6a11fc20880c70da615dc2b087cf0f3e17d4a5582f4818f003c019800304de11fc21b86190c6a4acc25187fd0f3e58cc0ff40ad8066000c00784370002031c30c86390c6a18dc31784a304de) (q (ReplayFast.packedGroup 6 0x12a41e0833d00d204ac348881b0f921af43bb950729ea19e4108838d086d01a6254869100821af43bb833d0256206c3e487390022541c44c80690cf2107421b82cf038e14440fc4069878201bc048404180de01042548059094a1afc19e86910d7a1e74034827d0626503420f84470d221af43bb92910ece026a034c3c70083004402c84a5095201a419e806f0d220d1c095818d14aa3edc20e8b9b241e1244a83879523da010433c832906620cbc06a8437037a0b3c21281cf078207ac0f680e306fa0e44384819b07ca02744a98f9903f2071c03e401180020c0c008833c80370b3c8d8401180de05dc03781bb0022000475d826f00e61af43bb947308460c441ef83c10346203c0e7401180e6000c037801b014a12a4347826f0d7a1e2c3bb86ed108602d4043861d0021021ea7a823880231a3c35e877702560d3c40b87ff0e72032c1e983d703d6541c0c6958d1ec219ec33b80410bfe100c04380110e5e1d6c9fd8673271e068461940d5862a084c1ff40cb8d1e48b43399506816b09bc0ea81db05b60f4c3d884a70cd61b240ca847d0399029603781bb00020f0421b8303037a073a00dc26f043e000c1fe80a50782345c1368001003502960f980011a2e01bc0dc8ebb0d1609c2037c00300dd026e0f288170ec212448cc82d1025a0bcc06c809b07b61e3438240a38132040404f86830801025e34880d48007000418180cb0002025c00190bb1d7620c4940943f0f2a0cb400a822102a6073a04bc24f012e0cf40c681ba8007025c00191b1086d000e00a83c10006000475d821f07320f2422f40038196000475d80150006087c13880a504da0f040f983c901450296001800104e210dc04b8b92800700041818109086e025c00a80a50006063494881d504b20f241314003819602941d08599012e000475d865507a603f437693e510361af4282879525021f243d88195000604ac05a80e480071534a3c85310ce2212400140fd886e166432a81b523ce4a4409482590d7a0396196879d0f1650ac94c87b126c603940f082e906321d0410e40a5886e025c07e83c30792029410440fd812e00040c6810703b609641e081a88197000475d86bd0eee10dc0658301000209ec68b94f52522078c12c83c904c9032e000827b012e0f0413280a5972610da04bc0a5012e345a052c001014a0f0c04b81f304e20f240d3826c816b00540ea81db00da0cb40a9407180e206ea052c097014a0004136844104e102960008ebb002a0f041818097043e07cc051c68b0371025e0d7843681234e9418581bb067a0884791807280e304ac085406da52206741a7402f80e2027c036802e80fb10ec1574069884e0cf402fc12909350166000830300be01648d6824680bf017c12382e1065a28fc08f869108921ee412584fd00b210743fb847d0276426413784372cee484c251405985c20cf40008ebb00be016412584fd102e1ee403e806904dd01f684c842d086d01a6124843680b3092c03e800100be166475d881b0fc2205c37880690496025c04881b908be2f5c10a80588123025c12384a9065a000475d805f0d7a1e744189281241e47b440b87b90496029405193150542032c10a8219041a0de451f929102823a74a06812d02460414129823d061e106439687310e5e0b941be875b016a02441548481095d032e0008ebb2402028e04b805f049613f40008ebb0145029612384a900be025c12584fd00023aec41892812a12028e8ee83cd0002017c2cc8ebb10361f8440b86f100d2092c10a83f5033e06fa04bc05f0496000475d881b0fc2025c02f824b09fa091c254832d00023aec35e879d102e1bc43dc8069147e047c0528195014611f4257809103ba082c34a83fa814b091c0008ebb00be12a44189281102e1bc403480a5049501be00083c9032501960af8a3e80bf005418b80cb00ca09bc123800100be10dc80580fd00de11fc418903d23ee186430d84a3296615dc2b28197078d03f616b83c900020b8c1c7806f048e0aacb1f8fb7032e04943c5811f03b2109cabb855504060bb4343839107c9017e0008c1708921bc43ff82c900ca09bc21b887f2a3603f402f40cb80ca09bc123800104aa032c21b4255839e12a4037826f048e0a8c3488449287e4e142ed86bd0ec21ffc3ca83cd0eee068c8cf860305860b5c24183d1059a107c12b85368347186430d81a30da9032e60b8c0b04cd01969d2825500ca0e2c065406580020c0c2518255079201bc1238001065a0f1c0cb843700e63edcb3b93e52a0e047c092841d2502109cabb855b00ca0d041cb841284ab000400a8192848f091c0dd824f87860c2a123c015062e091c0e784a900e606f421b424d862601ca125c015062d080e2aa867f0752161c29e88a3002a034c38e8202849310b448987f72a8a128a123c3c10615080e11685af04d20d4c4484201a6a213dc32441ff800654cc21c80b1228e41442af914083fb026404f41f9813212f20ecc2f102560aaa0e6c5770145070e13580ad04cd06de2588552836707d4a9d41ad815a19620d3d64d086d068e35384a2833f0a4c2bb859c833b076c09581f2812b02542d44193832601ca044c0890b4d025613480a880e301c404a809e8327096c181407580ea028a0c4c10d2a75061e1ad835c82ef04ac0dd41618ab616bc2d484752a7a3e1a0afc1b114b5) (ReplayFast.packedGroup 6 0x1f1a064c05d0a5a03dc479802d010e4cfc53180bd020e0f0c1f484b301e23e9c00c80010212058c0a681651f0e07744d080a700ce0264064405d89be138c2708199019e02fc068801911e60174292884f020e01fc1f884b301370f0c3e3405d89c613840cc84dd09be033c068802d004a0064278850907860fbc02e818d020209e45f4405d810e033c0cc80d111e6540c00c83c307de02fc193800100ba1f1c10584b300fe01cc0b1936880bb15ec40d87e100e600f42d1809a806f01548a68163083a003c043829900ba3c1489490d901c200dc01e880d140101768a68299001e058c782912921b203845028037806e43dc11d82eb229a058c7f39177205a45bc0ba840509a242a402e80a520c906e6a1685a6836f31341678cf6818b13ac22e92fb0081000e0628002801f003c00141118222000a0dad617000505ce0b9800282bb05740014035806a000a0d7c2890005018e0318002835b1c6c00140218042000a0d4c31f0005069ea1980028347491c00141a1a986000a0cfc2df000506768de80028337440400141998dfe000a0cbc8c9000506568fc800283271ae4001418d8d4a000a0c0c6a3000505de350800282e303f455e4163873a000a0afc0fd156d054e07e8a6a828303f44b3413d81fa293a099ccb32cee32b2096ca05007a478c504412b824a2982065c0cf017e034427080ca80634c6c0184127a56a1eba092c10518460494039805901aa264460f8003001e305c35080ad273a1ef43ef83cd0de21b5430c8003001e06b460b4125800617b40019617020a30dc0018105187a01646228bdd024a082c10a8c170b5e13c49e485b317ba19fc33e85530aaa209c20e81330b9220343f486190c36202c60e9189024d04962d98124824f2c3c7f68756824b000c8c98125083a51fc2a9412580b204146228bc317ba1a34a258bcd0b921fc41e0879d1f3d048e2f28002820b000c2f98122803f000c28b96591f9a299c2f294b7020a578400f4123800617b4a588073183e00f460c863d1769045660681fb0151043e09085a70b5e5964a5b81f7181a03cc0548055027606c43c8809e82131aec0014107a962000a082c1fb00063034436800f045e02a405b809902c503f66e4800101f904061c9800281fb000c68b81011b8e003c6e88c0501fa464c4f58125041e45543cb8b630782337a07ec003001e37442f980fc820304046e88003020a345c10a85f700061a340568904820b04046e680151ba1040600180591a2e08543468dcd234e1f6c40592010bee02b4b0985a081fb345c6e68c7b08da3012072c5491d3602cc74940e380061a841dd910080ef026403b80c881bb1a6c01e40d9859e2aea06ac5f70005034e970888d024a29d2065cab30231032663e8524818f06644ff40938126282205acd17061a146a052c1c9046102765108e13135e28743ea8a1a807300e4126853280730004118809d049a01cc1188a3916ea3a048ee8b5900720afa04ec14b1f5225dc1898d17077e3d54093409b9bfe322c703863d1c05024e2bc89fe81234b7410092c126a1021e2f6800280e333a460b8ac527e6381a034c003001e0f041e2801d0b5e16a40fb806914ce01b400880dd0006003c00e85a90b5e0f140fb806914ce01b400883c10ea601c4021816100fb000ca5887c71e2a25a2038c003087a003c00e85af096a16a41e281f714ce01b404a8205019a151c13483c10aaa047c0a3810f00e2094c8dd85ed1e32032435c954b132226f4348834c80e3000c2aa83c5023e003c00e85af0ea616a40fb8a6700da02541028011078201c435d829929620b94150807d0f8e276a03ec9a1015501c600182050d4a1ae4a5a406d8362027c33a855280d3000c1e2800f003a016402b81b106a100761e0801d10da4c4202cc5f30005015e001800f0b5e54d404a40318e920462001c06d078201cc0008303078e0c2c21b868d00061af42d58220800700540018059007217e40188015000210dc039830306160c5c02b8563039e147c137405780060164185836900020c0c039868d079206ec8968fb704a6047c0c08add084e01a402b93a5018e25641c1406980b2000c01c85c7066a01a413780711fc6528a038d5df11461a9c32285bf01a610cc7b54069a29205c2018c031050601640018039002a17e2018c059000600e400a85f90062109c00083c300d212541888303030232aa034c6a7073e0cec13f83df2abe12146d0870b0e4e0452018c3c1086e00c400186a7094619fc1da4031800601c429e8683002a016401c84370d1a01f4767817118de0064018861900e60c5c407806880fb000c21b826f0b06000c0388059078600e409e80430a7606c4a29875f09d21332038c059000610dc2aa83350aa6209c099841d08a2000c02c8039002a01c48a485f880e30d0c462406f8d220f62036c437039e00048aa830280d3070ca2e405b836202643bf8099023101460d881b70275010629d8552802355bc04a400380060c5c008804104ca12a403781e31a2e29cc21b404189520d1c037801107563edc1e08300802301bc254869100a200441e086bd0eee01b2008c05100820cf4254806f002239fc0ea401180de0144254833d0d22004435e8e7f09221e743b1837904fa04a420f918300e20c4ca0681e505420b441eb823700b6024c22284f31d9101462548051078e)))) (q (q (ReplayFast.packedGroup 6 0x35422d8019002e06740d3805b10da0a04117893701f203cc14f802700a9006600b808701aa116c02c819d000201ac118886d0b4e069cb2c94b70152006407c80f3027601a414083a3053d01ae00b819d00d6169cb2c80a903ae04ea035c10700d606747a98017010e035422d808901e601e2044cf5300f253dca7d855a80f31f1c02e406b8786005c06a808700b20674000823110da169c0d381092cb252dc08781f7025e02a4340801901462a3200bc0d5010e01640ce800101f6042433f86810cfa01ac00b85530aaa19d42b595ff066e075c43696430c9e2a3200bc0fb002e0f0cb21808701aa016400b819d00f20f0c8d080010c8501e62f083c310d9005e035805901aa3e9c0d381cb010e116c105819d00020fac00b822300ce0a5c0cf829b051e01e43e38a9710a601cc4c08b2b16c62bfc18d8b8080cf06741f5800100ce403c25f4079834e06741f580870f8e00f489890e6802f035402c8fa7034e06741f580fb0396021c22d800110da005a035c0d500b23e9c07d81a70396021c22d819d00020f241e0886d2c86007400bc6510296019c1478297002d019e0ce94d7294d005e06a819d29ee1f1c00b4047808e1392015c1a70002048422c802b2b4a037a02dc8f300b501768ad8efd0162455a02dc055052e0a3c02d833907d6009202dc055053a0a3c02c8409000d00b60d98088804b1f1c8ab915b01ae454a00cc0210002006409d802d004a019a016c29d0339009600c813b0272009401080f700de16bc0008035005a02fc05d80eb01ea02f42ca92c5089e014402d83c905760a5c3e388531a262dd200cc021053a0064014c5550cfe042200cc05d0aa2067400c8025005202fc016802101ee4c1407584c10ebe22cc05e806b06860ad40728f2724d501ae02e802101ee067400c8025005202fc016930501d613043af88b300de02ec07a80bd014e4fdc084818100d60a3c199406780f2193a02ec0210aa619fc14e81088043016402e8021056a006401280291166019c0168343000202fc04380bb017a49ac0bb800f0d120f0c0d89351216e0382050d12101423baa070c19d005200640da8295051a051c070402180b2008404380bf017a19340ca805d005a00641e080670002115c03780bb0052041c0c6816d0786051c1db813b1f0e107498280a9210a024c080809d89560272010c06700ba0004043806f017e02ec08392c5031a003c010935102760f0c327406780b2019a072c029004a006445982b50c21019e03380bf005a021c22b88f300aa03c402e800100de02ec014801907820f0c1d98107029e03940b6956d1f0e25ac1d7915512bd019e0338295033a03b2033c05d010e02f403380ed80ba00b400c83c1017a021c07688f3017e115c259800100de02ec01483c3020e053c0b6956d1f0e384c25582cf028103b600c8025005222cc15a926a80cf05dc0ce8067051a0ce202ec10700b90286059912480bb02fc016808708ae01bc00c805900ba0284221805100aa015c29240a1817601bc02c805d031a00a40b68001017a0fa405f802d010e115c84280a10c9e04ec7c39351032e024c080812c8143016402e80bb017a021c0148025003202840bb8091079203b2050c0a1017601bc02c818d0052000405f802d010e115c0b2814d01fe0a6436e414d80b219d40a641658142130c260841d02c906360b18f1e82eb05dc048813b298201b20b2c4f1017605b405e83e90792227c0b289db027e264404e807317b226020b2cc572cee33da0a6c05900ba02ec05e83e9017e00b404384570966154c33f81b101221f1a02ec0bf005a021c22b802911e601540a680c900ba14920a6c0bf005a021c22b805501e202ec05e83e9096600040378029003206ac0a780e513da06740b181651f0e26f44b083cf12c504ce76580b12145042e8bd81019e0e02c48b840e1801e05dc05f80bb02761554048935129be0ec40cb406f81f603cc05f80bb017a00b401480250032038422a808700aa0164221806f02ee003c0da810704620f241e1809101db1bcc0d888b3013259ba037c0fb01e600b405f80e108aa015400c80870886000407c80ed017600a4012810700de14ac080810b0b4e08b4054864f0275042e00080f301f6016408392c501764c8c9cd8055083a03b41188163031e04248a6811f0cfa1844260847d029a02b40ba8133021644ca0bac4ab1a8d042e1ea812b15e6042c5d6414d982e381c348913305fe20c48ca87f92322391c65283611a7d040601680e1017e115407980fb010e0164083806f273608ac11392e7020204248a6867f0cfa155430880a503fd040614a828d29be2f442aa406fa58a02ec991808701f603cc02a800101f202fc3948241053e064c0b194390aa206c405485a704620f0c3e3919d132226f44d48a0900de27fa070c0fb01e602fc01688f308aa0152064c8f3005a006400780e10302063408083c307d61f1c25980c9099216bc115807e81930064070818d001e0f0c1f588f3005a060408087c70966053401480f700fe01640648354829b02fc134822900fd03861e1802d010e0384080d33f037103860848101001e0fac14e88f3097d0326043805d0a3200b499f83c30326041c00788f300320fac3e384b300fe0a6c114936900e501760168087267e01744798a630a5a02f407b810707860fa425980c902ee) (ReplayFast.packedGroup 6 0x16a403e8041000d029e09180a301aa0fac81b80a700fa001e00380a480fb0fac03e855a814f00040398c8b1c0e305c0bd8dfe814716bc038c059002f01cc7038c8b0002305c6748e030146005c03883c91bfe2ef45ba40a39c06381c6458073007a4bfc03c80a313fd027e270934f27fa1dfa03ec5a90aaa046c09d847300f201640b080570976077403e400788e6000401383eb023e027c00389db014e01e4044801f015626441d282a10976214c1728002814f145c1d240a5800e12ca020c46b00820572005c0870b4e0314005401780f2048c34885d1002d012608380490c3e016464940498092000430f8059183d0126024861f00b23832024cacb0c3e01640398b7d00f228140e2804881470cac421884510961dc43be879d069654149db400b81aa026c02e40078016001a04fc17d000d026e14e8006804f064c003401f852a001a00ec0530002007400381850392404200ec007010e064c01380010aa2014c0c2801d013e02640eb8d04803b001c00e818503ae2f440078231022a169a00ec007004e15440298179030a021c27880fb097612d440280630ad6027c0c981d7003a2f444369643181a007c14c83050ca20a34042800c811f049401e811701060042042c18b010a00f2013c007000215440c281d706a10036013808f001a157c815912721ea3dd48ac80db103100368239069209a39e4821800d1e71023e86d902f225645747bc8e91243243e2013c02722d1022614c800681030a34003407f827602940a1407982c6001a03bc133215101d61e08b1c80df28741e1825903bd01ae07e8ac080cf01cc12e95290b6d00ae048802a80c33c9c328405b935e006c4d3404d92e20f244c4404987922b32023c2cf1f4100d61e18e2d198900ae00a80770a49005e5028081135100460398b771c2238340e08c8c801316cc376961d2cee1fd4278841d06ca112c02a400781aa041c0398007229a005c02c819d001205242d4820700221c8c0154011800e45340ce8009258a409414b801700b205242d480352afe042433f83eb0022011c2a983c1010e4c0c0978307268e40dc000857b21ce02e4864924d1ecd00d602c819d0012001c8a68149021219fc1f58017002200d2015c01700b2067400492c5000e453481281490a520fac1e083cd005600040c8954b13223e2400140478cea00d61d9809e8013005c0049368805b282401e90011401002614d830f000e453402c828b005a39842638017000e453402c8a631e3e1c8caa58087206e3adc015819d22664074873827503de002417b83ed0432443a016c007010e00ac00b819d0b5215dc7b481cb2a9644cc80e90e706c626dc8f189b08057001c8a68059005606740a480731926067402c913307aa387a015c07300b20674000802b192637347068c1f1c3e0b3c9708b7d07920b2ca858acc8057016464981090cfe155408f807300b206740008c1f0ee6387a014c12514b9008e6cb8b4107922a3a00cc2cf2ced001e06a8017010e006495a908f01ce041c2788059033a451403084cb008e0a6c0248297051e4464864800721ce08ec9cd807f02de013401193032bfa44cc9b4910303ca48d2011c19d019e40940b6913302b6407200cc10709e2005c043819d227a423c06b914508b64c742769025229e16b4a14859b1c0d005e083819d002e40948998019013608ca00cc19d002e409401480cf017e034406a808700b2000400c8c0d02d603241408023227a403ca7b83c9236e36aa011c01701aa00a400c8c0d033a409489983c3036d00660ce8017204a00a406a800104520064015818f005a0a5c14790e722663f5480e90c911fa0b4c0a980af004500ae1148029002e033c06a808702fe05b40158034805b0064114816f033a005c812818f052e0a3c873802d20324314897823b02b500b60848681033a005c812802901a2035408988f3087e103428485a7005a44cc27787c706ea2a3200cc00101aa00a402d817923ae0424340867f033a005c81280cf010e0164114802b00aa12cc8d084dd0f8e05a40c4801880b7044c807822926bd00a60838028808f02c477a4029802e0674812804722661f1c01480670212016c96c4067a65a04e4119405b802e53ac01480cf01aa0424340805b009a04e400c802d2a76032a00cc19d002e4094068808700b20ef41e087290032518a02dc3c31819011e06a91d70051009e047855f20c1009601e84f1083a19d440690012bfe186c70d401985b2011a00bc01701aa021c02c80191f4e116c112822901aa01648d0914f228a009c01291c7034200d602686f6804b018406a8087203a07c401e80ef0049009e06a80592342453c00091d70dee013433a935f229604642af953b20a5009680e816f031e3f5414b828f0206056486490e70e3e08ec01f83f28033005c0b780d5010e453400c817f03060a6c14b828f22323f54074845b203a45340438059033a001c8a293032bfa132c89988fd235e440a00ccef508ce02c489e92f12289005e06a808700b20674000845b002e006401282c528b64b9c01380c1006a016c14080b90079009ea2d823101aa021c0ce8001046a57ec2a780b700de015408580350502044c80791c3053e535c0338aa3012601d2012c019002e021c06a845b033a00040d391c32cb2009c11581e70786009480794f700ba535c4d04027810e)) (q (ReplayFast.packedGroup 6 0x85c00e802100220e9ca258bc8802300dc2cc80ad00220ee49aa852d21510086001859900f200841e1803a8043000c01083c30279008606a801a803b000c06a8017986e006c6094011804e065436b86190aee133a006c3d504c23a8411d8843108a1dc43be9473276e00fc12f823f0e85002ea3987710f2a1dbc3bc9195276e1d144168fc907aa055426d82f907f20a9c1fd400780060502002c0971379000e06a8001020e000c003800f0009001e06180c1011a022c03c800707e20f0c1de82bd2ce5001600180b7000201e400383c3057a002a001c087024e016404d800100f200440018017003a0034002810d202254ec0298a6300a90036250852500a9001600e80790006005c1188087024e026c00680050ea20082002c007078200740088079002e000c0438127003e02040448059013601540508a6302624f3c559800507623d3401c8b7c800b0154531811d032e4e6c11880670009003600880790002005c327800d0a7a010c17d84c2801b01e400b80030462021c093809b001a00860338076801b009c02c8087000600040088079002e569c00e80070782209caa18d050aa600840938025103a02141d881071d7a007c040808909e21d4c0064025810e000c03c8017000e0f042a9841d0462049c00f80890136009403b875302cd009600b800300f2019a010c0070c92008498b88808043001c2ab881d0da90076000801100f2005cad3864f010e009c0d88051104e34148088099005d005e1e180068007001c1e180030aa606c429e86870136021c093805500220084007811f00f20164000800700d2193c019801d2c86303443681b3022a005c1de86510572000404d8087024e003c00f8059004a2b1c51c8a5104b243741a7877500521b045798a930b962b9a014d0d31dae02cc86b4025800204943488921020e32ac022401d8002154c0d885310136021c0078079020e3af400f805904d216a404a80570aee033432884c308fa0074a7c8137004a012c09240258dd6009402485b315cd007602589908007021c09380110042003c08f8059020e000403c8027000e1074021801d00a616bc13485a90a520f0419a834307861a240fb85b100da02540668061005226440018691111a384c4e6940d143900a603c81071d7a007c043805901360004a7c8137011e009637580490256291c59a8ae68043003c0008079000e02f405d80bf1e8202a40d88553003a0f0c03d4011813604ec2ad8555002202ec05f802114d20acc012800f01523d02012c55b009e01e404480590136001c29280ff078608c2008c00707861554341855b083a021c0938079020e016404d80010016003c03494b703a613c48a1802b181a21b42f0860f013a00f408b8011004a034c014402b800200ac03c81610dd100ae2aa853d027601e40fb81b30b51002e2aa853d0276021c0938079020e3af402c809b000208c47c3800b03ee54ec53181730126042a005c079020e3af404d82311f0e156c00383c103a61ba2003c0d50136001c00080790062002c0078c17132200ac031802d00ee085c0394037820e034406783e9033500c60888006805b041c00a800f01c614b2015c0070002041c0bb80bf068a00b402a8087005500b600381770002041c05f8345016e50ec01883a5003a014c010802d011204d419f83ca8063001c0bb8107001e02ec048813a8017021c005402b800e041c00a800f02ee038c5318131005619340d6400b800e03540d1809b005a015420e8007020e05dc06a801500f2491400f809b001e002c1e480310082033406781a9035a19342fd803700ba0964a7c81de80bb26047c3811f06964f0c3ba876f0f0a1fb43bc85c929c619bc5978b3f06ce2c7a01bc00701aa005403c809b005a002c1e48041035200dc08380cd035a18640078177248a1a441229059023e3e1c063806e806f00540078b91095a00dc5ce4041800e003c00a810701aa002c1e4803102ee02440324037815a42a2018c32b065a314c1cd8c5518922c440568bd8805b001c0838015001e298c0ba400b801603540038015003e0204083800f02ee00b40188a6302a20244036403181aa001c040801f001600b404d8079034600040bb8055087a010c682901103fa001c0bb80d5002a020400f800b005a000403c809b0346015421e95431a0a047c0078231020e491404880cd035a1864303803700ce04ca016c007020e005400781770276156c2aa8091087a1a0c34380c1019a02ec0678a63125e09440d6864d0dbe0ab4b1e400b800e041c0bb80d500f2491404d81a3001e000400583a52876110c09d804f012206a40b98f8702ae531c4b4400b800e041c00a800f02ee154c02a81b1034a0242003c107000e166400587c700f24cb4973802d010e03742cc820b00fe15e4363402d800e000403c87c700e628241bb8c2280170354003859907d6002c3e380310c92344c020807909e2107475e805908ea04fc7c380870059010600580070b321f1c1f580310c92344c3a8855100fa04340e895dc8063001c2cc83eb036204ec018809b00ba027c0a1811927fa5302005c027000e16641f585530d0e06c404d86490f8e344c5e284b2800f1f1c1f580d5000e01c400585a5002e04ec2ad85550ea2010403ed15922ba157c82b404183ea518200bc087024e0074052400781aa0fac05180a7002e) (q (ReplayFast.packedGroup 4 0xc003800500b2035401380110656002468b8d47059e4b8401140098656002400685b303d2011c001801d02e100360018ddd1cb2003c2cf8e3e8013012400940078006001402c80d5020e01e400889f71366287419582cf146a365c02640058006007c044809b00b2035408380790ba2001435f804900120034003805a801b000c03c843f030e448477f90d122ce553420486f90bf61d549fa910d2bfa138c2768054800f001c004800500921afc06a810700f2004400b89cd1c2648240e0800d212d005e35f810700f20b3c5658515200206bc0568274800f000c004800500921afc0838079002205144f8800704b20092004c005013600440048003000a0124008869100e6203c00b815f07922d9a00bc0110d2200140248073101e041c1ab884325fe3f2403a8c54800b035400880170006372403c8011000a352c4e6800f006a00ea002c0031b92041c00880050b32003c01090711961001600180111b9201e401d805f020e01e44d783c9078600144c240178006041c03c86910032345c00b8dc7015a4d8410d8217016a00961e4897e802f000c2d9800f002e07a4643402180f228440078a20803b0f245b640178006003c03583c916e1002634880088023041400180d50022305c00780168023000c02c857b00f2264408380d500e6) (ReplayFast.packedGroup 3 0x1aa0004043800700060014004801300e60044083817b002d000e0028007002201cc348800f002a000c00680ad00f22c9c00c400780e60014008800702ee003c03c801b1432167c71d4007820e01e40088073000a001c00e8947143232a4094835908f2002a00ec07900220014167801d0a0a26c200ec00700e605ec008400780f200440028e51196e001c51340038006371a00cc00313e5005e0018c7e8027000c6ec400d80063792004c0031bd1001e094832b01b10016001810700f2004406a805901360224040801f000a001c0048cad190604a4167808316460f240a58fcb1f5e3ac41218fba8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35240 : (runProg 6 (evenMask 217) (s35240,get4 s35240 0) p35240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 43] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h84 h94 h96 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s35240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,Z7203,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R (R Z4870 u43 43) u107 107) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5371,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5798 u43 43) u107 107),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4110,(R (R Z7430 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z4977,Z969,Z969⟩,⟨Z1883,Z5469,Z1883,Z1883⟩,⟨(R u121 Z2957 121),(R (R Z6333 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4469,(R Z7645 u28 28),Z387⟩,⟨(R u71 Z1167 71),Z5200,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z5586,Z2048,Z2048⟩,⟨Z3357,(R (R Z6865 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z578,(R (R Z4775 u43 43) u107 107),Z578,Z578⟩,⟨Z1389,(R (R Z5284 u43 43) u107 107),Z1389,Z1389⟩,⟨Z2429,(R (R Z5679 u43 43) u107 107),Z2429,Z2429⟩,⟨Z3589,Z7042,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R (R Z7261 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z783,(R Z4893 u114 114),Z783,Z783⟩,⟨Z1715,(R (R Z5388 u43 43) u107 107),Z1715,Z1715⟩,⟨Z2832,(R (R Z5816 u43 43) u107 107),Z2832,Z2832⟩⟩,⟨⟨Z288,(R Z4231 u114 114),Z7469,Z288⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z1922,Z5486,Z1922,Z1922⟩,⟨(R u121 Z3045 121),Z6725,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z446,(R (R Z4554 u43 43) u107 107),(R (R Z7708 u44 44) u108 108),Z446⟩,⟨(R u84 Z1221 84),Z5218,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2075,(R (R (R Z5617 u43 43) u96 96) u107 107),Z2075,Z2075⟩,⟨Z3425,Z6901,Z3425,Z3425⟩⟩,⟨⟨Z625,Z4799,Z625,Z625⟩,⟨Z1447,(R Z5302 u114 114),Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),Z5702,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3632,Z7073,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7313,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5414,Z1760,Z1760⟩,⟨Z2865,(R Z5841 u114 114),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z324 71),Z4311,(R (R Z7518 u44 44) u108 108),(R u71 Z324 71)⟩,⟨Z1076,Z5020,Z1076,Z1076⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5511 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3231,Z6773,Z3231,Z3231⟩⟩,⟨⟨Z484,Z4654,(R Z7748 u28 28),Z484⟩,⟨(R u121 Z1279 121),(R Z5244 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5636 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,Z6938,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4824,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5325,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u121 Z2548 121),Z5748,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7110,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3996,(R (R Z7379 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z888 u20 20),Z4951,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,(R (R (R Z5434 u43 43) u96 96) u107 107),Z1819,Z1819⟩,⟨(R u116 Z2910 116),Z5868,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4414,Z7581,(R u7 Z340 7)⟩,⟨(R u94 Z1116 94),(R Z5042 u114 114),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2012 71),Z5543,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R (R Z6825 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z525,Z4736,(R (R Z7799 u44 44) u108 108),Z525⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),Z5659,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3531,(R (R Z6988 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),Z4846,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1594,Z5353,Z1594,Z1594⟩,⟨(R u116 Z2647 116),(R Z5778 u114 114),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3762,(R (R Z7154 u44 44) u108 108),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7208,(R u1 Z14 1)⟩,⟨Z754,(R (R Z4875 u43 43) u107 107),Z754,Z754⟩,⟨(R u1 Z1675 1),(R Z5376 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2758,(R (R (R Z5802 u43 43) u107 107) u114 114),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4190,Z7443,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),(R (R (R Z4982 u43 43) u96 96) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1898,(R (R Z5473 u43 43) u107 107),Z1898,Z1898⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z6517 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4477 u43 43) u107 107),(R (R Z7656 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5204,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R Z5590 u96 96),Z2058,Z2058⟩,⟨Z3375,(R (R Z6880 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z593,Z4781,Z593,Z593⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨Z2437,Z5683,Z2437,Z2437⟩,⟨Z3595,Z7052,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,Z7275,(R u65 Z31 65)⟩,⟨Z797,Z4899,Z797,Z797⟩,⟨Z1724,Z5394,Z1724,Z1724⟩,⟨Z2848,Z5821,Z2848,Z2848⟩⟩,⟨⟨Z294,Z4248,(R (R Z7479 u44 44) u108 108),Z294⟩,⟨Z1046,(R (R Z5003 u43 43) u107 107),Z1046,Z1046⟩,⟨Z1928,(R Z5494 u114 114),Z1928,Z1928⟩,⟨(R u121 Z3057 121),Z6733,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z456,(R (R Z4590 u43 43) u107 107),(R (R Z7723 u44 44) u108 108),Z456⟩,⟨Z1235,Z5223,Z1235,Z1235⟩,⟨Z2079,(R (R (R Z5621 u43 43) u96 96) u107 107),Z2079,Z2079⟩,⟨Z3441,Z6910,Z3441,Z3441⟩⟩,⟨⟨Z644,(R (R Z4804 u43 43) u107 107),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),Z5309,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5712,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3645,(R (R Z7078 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7332,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4939 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u114 114),(R Z5418 u96 96),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2872,Z5848,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z328 71),Z4342,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1088,(R (R Z5024 u43 43) u107 107),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5519 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6787,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z488,(R Z4678 u114 114),(R Z7753 u28 28),Z488⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5249 u43 43) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5641 u96 96) u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3498,Z6943,Z3498,Z3498⟩⟩,⟨⟨Z679,(R Z4830 u96 96),Z679,Z679⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5337,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R (R Z5755 u43 43) u107 107) u114 114),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3713,Z7122,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4027 u114 114),(R (R Z7394 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z4955,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5441 u96 96),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2928 u118 118) u128 128),Z5981,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4428 u96 96),(R (R Z7601 u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5047,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R (R Z5552 u43 43) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4742 u43 43) u107 107),(R (R Z7819 u44 44) u108 108),(R Z543 u107 107)⟩,⟨(R Z1364 u28 28),Z5272,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z5664,Z2332,Z2332⟩,⟨Z3547,Z7001,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),Z4857,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u96 96),(R Z5357 u114 114),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5782,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3776,(R (R Z7167 u44 44) u108 108),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7231,(R u1 Z18 1)⟩,⟨Z771,(R Z4883 u114 114),Z771,Z771⟩,⟨(R u65 Z1695 65),Z5380,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R (R Z5806 u43 43) u107 107) u114 114),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4204 u96 96),Z7453,Z247⟩,⟨(R u84 Z1007 84),(R Z4989 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1903,(R (R Z5477 u43 43) u107 107),Z1903,Z1903⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6689 u44 44) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4490 u114 114),(R (R Z7669 u44 44) u108 108),(R u65 Z422 65)⟩,⟨Z1191,Z5208,Z1191,Z1191⟩,⟨Z2067,(R Z5596 u96 96),Z2067,Z2067⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4790 u43 43) u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1428 84),(R Z5292 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2449 u107 107),Z5691,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3613,Z7059,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R (R Z7289 u44 44) u108 108),Z35⟩,⟨(R Z807 u96 96),(R Z4924 u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1734,(R Z5403 u114 114),Z1734,Z1734⟩,⟨Z2854,(R Z5827 u114 114),Z2854,Z2854⟩⟩,⟨⟨Z298,Z4266,Z7493,Z298⟩,⟨Z1062,Z5010,Z1062,Z1062⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5498 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6744 u44 44) u108 108),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z469,(R (R Z4603 u43 43) u107 107),(R Z7734 u28 28),Z469⟩,⟨(R u57 Z1245 57),Z5233,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z5625 u96 96),Z2083,Z2083⟩,⟨Z3447,(R Z6922 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z650,Z4808,Z650,Z650⟩,⟨(R u94 Z1475 94),Z5315,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2507,Z5730,Z2507,Z2507⟩,⟨Z3658,Z7095,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R Z7355 u28 28),(R u65 Z69 65)⟩,⟨Z859,(R (R Z4943 u43 43) u107 107),Z859,Z859⟩,⟨Z1788,Z5423,Z1788,Z1788⟩,⟨Z2876,(R Z5856 u114 114),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z332 71),Z4367,(R (R Z7542 u44 44) u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5028 u43 43) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5524,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3257,Z6795,Z3257,Z3257⟩⟩,⟨⟨Z492,(R Z4691 u114 114),(R (R (R Z7765 u28 28) u44 44) u108 108),Z492⟩,⟨(R u94 Z1315 94),Z5253,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2171,(R Z5648 u96 96),Z2171,Z2171⟩,⟨Z3505,(R (R Z6967 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u94 Z684 94),(R Z4836 u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1555,(R Z5341 u96 96),Z1555,Z1555⟩,⟨Z2613,(R (R Z5760 u43 43) u107 107),Z2613,Z2613⟩,⟨Z3738,(R Z7130 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4044,(R (R Z7407 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z4960 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1854 116),(R Z5448 u114 114),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2940 57),Z6057,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4437 u96 96),(R (R Z7614 u44 44) u108 108),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z5563,Z2030,Z2030⟩,⟨Z3335,(R Z6842 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z547,Z4748,(R (R Z7827 u44 44) u108 108),Z547⟩,⟨Z1378,Z5276,Z1378,Z1378⟩,⟨(R (R Z2344 u110 110) u125 125),Z5669,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3564,Z7017,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),(R Z4862 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1604 u96 96),Z5361,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u116 Z2709 116),Z5788,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3783,Z7181,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7249 u28 28),(R u65 Z22 65)⟩,⟨Z778,(R Z4889 u114 114),Z778,Z778⟩,⟨(R u65 Z1703 65),(R (R (R Z5384 u43 43) u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R (R Z5812 u43 43) u107 107),Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4218 u43 43) u107 107),Z7463,Z268⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4993 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1914,Z5481,Z1914,Z1914⟩,⟨(R u57 Z3022 57),Z6717,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R (R Z5213 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2071,(R (R Z5611 u96 96) u114 114),Z2071,Z2071⟩,⟨Z3390,Z6894,Z3390,Z3390⟩⟩,⟨⟨Z615,Z4795,Z615,Z615⟩,⟨(R u84 Z1435 84),Z5297,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,(R Z5696 u114 114),Z2454,Z2454⟩,⟨Z3617,Z7069,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z7298,(R u1 Z39 1)⟩,⟨Z811,(R (R Z4928 u43 43) u107 107),Z811,Z811⟩,⟨Z1751,Z5408,Z1751,Z1751⟩,⟨Z2860,Z5837,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z319 71),Z4303,(R (R Z7508 u44 44) u108 108),(R u71 Z319 71)⟩,⟨Z1072,Z5016,Z1072,Z1072⟩,⟨Z1957,Z5504,Z1957,Z1957⟩,⟨(R u116 Z3106 116),(R (R Z6760 u44 44) u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z479,(R (R Z4615 u43 43) u107 107),(R Z7741 u28 28),Z479⟩,⟨(R u121 Z1271 121),(R Z5239 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z5630 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3458,(R (R Z6928 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z654,(R Z4813 u96 96),Z654,Z654⟩,⟨Z1485,(R Z5321 u114 114),Z1485,Z1485⟩,⟨(R u57 Z2518 57),(R Z5739 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z7101,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z3976,Z7370,Z88⟩,⟨Z882,Z4947,Z882,Z882⟩,⟨(R Z1815 u107 107),Z5428,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5861 u114 114),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4387 u43 43) u107 107),(R (R Z7557 u44 44) u108 108),(R u7 Z336 7)⟩,⟨(R u94 Z1107 94),Z5033,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1996 7),Z5529,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6807,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),Z4722,(R (R Z7783 u44 44) u108 108),(R Z515 u43 43)⟩,⟨(R u94 Z1326 94),(R (R Z5259 u43 43) u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5654 u43 43) u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3521,(R (R Z6978 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4840 u43 43) u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1566,(R Z5347 u96 96),Z1566,Z1566⟩,⟨(R u116 Z2640 116),(R Z5774 u114 114),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3757,(R (R Z7141 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4074,Z7420,(R u84 Z184 84)⟩,⟨(R u84 Z945 84),Z4965,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1863 116),Z5462,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2947 57),(R (R Z6277 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4450 u96 96),(R (R Z7627 u44 44) u108 108),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5195 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z5579,Z2041,Z2041⟩,⟨Z3351,(R Z6847 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z573,(R Z4771 u96 96),(R (R Z7837 u44 44) u108 108),Z573⟩,⟨Z1385,(R (R Z5280 u43 43) u107 107),Z1385,Z1385⟩,⟨Z2404,(R (R (R Z5674 u43 43) u107 107) u114 114),Z2404,Z2404⟩,⟨Z3572,(R (R Z7031 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z739 71),Z4866,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5366,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2713 u114 114) 116),(R (R Z5793 u43 43) u107 107),(R u116 (R Z2713 u114 114) 116),(R u116 (R Z2713 u114 114) 116)⟩,⟨Z3801,Z7193,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7204,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z4871 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5372,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5799 u43 43) u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4113,Z7437,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z4978,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,Z5470,Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6373,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4471,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5201,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5587 u96 96),Z2052,Z2052⟩,⟨Z3359,(R (R Z6870 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z583,Z4777,Z583,Z583⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨Z2430,Z5680,Z2430,Z2430⟩,⟨Z3591,(R Z7043 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R Z7268 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z788,Z4894,Z788,Z788⟩,⟨Z1718,(R (R Z5389 u43 43) u107 107),Z1718,Z1718⟩,⟨Z2836,(R Z5817 u114 114),Z2836,Z2836⟩⟩,⟨⟨Z289,Z4238,(R (R Z7470 u44 44) u108 108),Z289⟩,⟨Z1032,Z4998,Z1032,Z1032⟩,⟨Z1923,Z5489,Z1923,Z1923⟩,⟨(R u121 Z3046 121),Z6726,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4578,Z7712,Z450⟩,⟨Z1224,Z5219,Z1224,Z1224⟩,⟨Z2076,(R (R (R Z5618 u43 43) u96 96) u107 107),Z2076,Z2076⟩,⟨Z3427,Z6903,Z3427,Z3427⟩⟩,⟨⟨Z635,(R Z4800 u96 96),Z635,Z635⟩,⟨Z1461,Z5303,Z1461,Z1461⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5703,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3633,Z7074,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R (R Z7316 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4933,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u114 114),Z5415,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2866,Z5845,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z325 71),(R Z4318 u96 96),(R Z7522 u28 28),(R u71 Z325 71)⟩,⟨Z1077,(R (R Z5021 u43 43) u107 107),Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5512 u43 43) u96 96) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6775 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z485,Z4666,(R Z7749 u28 28),Z485⟩,⟨(R u121 Z1280 121),(R Z5245 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),(R (R Z5638 u96 96) u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3488,Z6939,Z3488,Z3488⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4825,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5326,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2550 121),Z5750,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,(R (R Z7114 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,Z7383,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),Z4952,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R Z5435 u96 96),Z1822,Z1822⟩,⟨(R u116 Z2911 116),Z5869,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4415,(R (R Z7584 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u94 Z1119 94),(R Z5043 u114 114),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2013 71),Z5549,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,(R Z6829 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z531,(R Z4738 u96 96),(R (R Z7808 u44 44) u108 108),Z531⟩,⟨Z1358,(R (R Z5268 u43 43) u107 107),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z5660,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3534,(R Z6993 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),Z4847,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1595,(R (R Z5354 u43 43) u107 107),Z1595,Z1595⟩,⟨Z2665,Z5779,Z2665,Z2665⟩,⟨Z3763,(R (R Z7159 u44 44) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z7211 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z758,(R Z4877 u114 114),Z758,Z758⟩,⟨(R u65 Z1689 65),Z5377,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,(R (R (R Z5803 u43 43) u107 107) u114 114),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4191,(R Z7445 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4983 u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1899,(R (R Z5474 u43 43) u107 107),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6553 u28 28) u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4478 u43 43) u107 107),Z7659,(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5205,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,(R (R Z5592 u96 96) u114 114),Z2059,Z2059⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨(R Z594 u108 108),Z4782,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1422 84),Z5289,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2441,Z5684,Z2441,Z2441⟩,⟨Z3596,Z7055,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R (R Z7279 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z799,Z4901,Z799,Z799⟩,⟨Z1726,Z5395,Z1726,Z1726⟩,⟨Z2850,(R Z5823 u114 114),Z2850,Z2850⟩⟩,⟨⟨Z295,Z4251,(R (R Z7483 u44 44) u108 108),Z295⟩,⟨Z1053,(R Z5006 u114 114),Z1053,Z1053⟩,⟨Z1931,(R Z5495 u114 114),Z1931,Z1931⟩,⟨(R u121 Z3059 121),Z6737,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R (R Z4594 u43 43) u107 107),(R (R Z7727 u44 44) u108 108),Z459⟩,⟨(R u57 Z1239 57),(R (R Z5226 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2080,(R (R (R Z5622 u43 43) u96 96) u107 107),Z2080,Z2080⟩,⟨Z3443,(R (R Z6913 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z646,Z4805,Z646,Z646⟩,⟨(R (R Z1471 u30 30) u61 61),Z5310,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5713,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3649,Z7081,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7336,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4940,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5419,Z1765,Z1765⟩,⟨Z2873,Z5850,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z329 71),Z4350,Z7531,(R u71 Z329 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5025 u43 43) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5521,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3254,(R (R Z6789 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z489,(R Z4683 u114 114),(R (R (R Z7755 u28 28) u44 44) u108 108),Z489⟩,⟨(R (R Z1311 u28 28) u30 30),Z5250,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5642 u96 96) u114 114),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3500,Z6950,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z4831 u96 96),Z680,Z680⟩,⟨(R (R u94 Z1547 94) u96 96),Z5338,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z5757 u43 43) u107 107),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3715,(R (R Z7124 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,Z4030,Z7402,Z141⟩,⟨(R Z915 u114 114),Z4956,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1845,(R Z5442 u96 96),Z1845,Z1845⟩,⟨(R u57 Z2933 57),Z5985,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4430 u96 96),(R (R Z7608 u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5049,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R (R Z5557 u43 43) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R (R Z6835 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z544 u107 107),(R Z4745 u114 114),Z7820,(R Z544 u107 107)⟩,⟨Z1368,Z5273,Z1368,Z1368⟩,⟨Z2334,(R Z5666 u114 114),Z2334,Z2334⟩,⟨Z3548,Z7002,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4859 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u96 96),Z5358,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u116 Z2700 116),Z5784,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3778,(R (R Z7169 u44 44) u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R (R Z7234 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z772,Z4884,Z772,Z772⟩,⟨(R u65 Z1698 65),Z5381,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z5807 u43 43) u107 107),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z263,Z4206,Z7454,Z263⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4990 u96 96),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1905,(R (R Z5478 u43 43) u107 107),Z1905,Z1905⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R (R Z7682 u44 44) u108 108),(R u65 Z424 65)⟩,⟨Z1197,Z5210,Z1197,Z1197⟩,⟨Z2068,(R (R Z5602 u96 96) u114 114),Z2068,Z2068⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨(R Z598 u108 108),Z4791,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1429 84),Z5293,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2450 u107 107),(R Z5693 u114 114),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3614,Z7060,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7294,(R u1 Z36 1)⟩,⟨(R Z808 u96 96),Z4925,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1740,(R Z5404 u114 114),Z1740,Z1740⟩,⟨Z2855,Z5830,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4278 u43 43) u107 107),(R (R Z7497 u44 44) u108 108),(R u7 Z314 7)⟩,⟨Z1064,Z5011,Z1064,Z1064⟩,⟨(R (R Z1950 u46 46) u54 54),Z5500,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6749,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4606 u43 43) u107 107),(R (R (R Z7737 u28 28) u44 44) u108 108),Z470⟩,⟨(R u57 Z1248 57),(R Z5235 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R (R Z5626 u96 96) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3451,Z6923,Z3451,Z3451⟩⟩,⟨⟨Z651,Z4810,Z651,Z651⟩,⟨(R u94 Z1476 94),Z5317,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2509 57),(R Z5732 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7096,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3939 u43 43) u107 107),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z864,Z4944,Z864,Z864⟩,⟨(R Z1791 u43 43),Z5424,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2877,(R Z5858 u114 114),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z333 71),(R Z4372 u96 96),Z7543,(R u71 Z333 71)⟩,⟨Z1103,Z5029,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5526 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6798,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z496,Z4702,(R (R Z7772 u44 44) u108 108),Z496⟩,⟨(R u94 Z1319 94),Z5255,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5650 u96 96),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3506,Z6973,Z3506,Z3506⟩⟩,⟨⟨(R u94 Z686 94),(R Z4837 u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1557,(R (R (R Z5343 u43 43) u96 96) u107 107),Z1557,Z1557⟩,⟨Z2632,Z5765,Z2632,Z2632⟩,⟨Z3739,(R Z7132 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4054,Z7408,(R Z164 u20 20)⟩,⟨(R Z940 u20 20),Z4962,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1856 116),Z5449,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2941 57),Z6125,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4440 u96 96),Z7617,(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5055,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z5564,Z2033,Z2033⟩,⟨Z3337,(R Z6843 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z548,Z4749,(R (R Z7829 u44 44) u108 108),Z548⟩,⟨Z1379,(R (R Z5277 u43 43) u107 107),Z1379,Z1379⟩,⟨(R (R Z2345 u110 110) u125 125),Z5670,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3566,(R (R Z7018 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),Z4863,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1605,Z5362,Z1605,Z1605⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z5789 u43 43) u107 107),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3784,(R (R Z7184 u44 44) u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R Z7250 u28 28),(R u65 Z23 65)⟩,⟨Z779,(R Z4890 u114 114),Z779,Z779⟩,⟨(R u65 Z1704 65),(R (R Z5385 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,(R (R Z5813 u43 43) u107 107),Z2826,Z2826⟩⟩,⟨⟨Z269,(R (R Z4219 u43 43) u107 107),(R (R Z7464 u44 44) u108 108),Z269⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4994,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1919,(R Z5482 u114 114),Z1919,Z1919⟩,⟨(R u57 Z3029 57),Z6719,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4510,Z7698,(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5214,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2072,(R Z5612 u96 96),Z2072,Z2072⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩,⟨⟨Z618,Z4796,Z618,Z618⟩,⟨Z1436,(R Z5298 u114 114),Z1436,Z1436⟩,⟨Z2463,Z5698,Z2463,Z2463⟩,⟨Z3618,Z7070,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z7299,(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4929,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z5410,Z1753,Z1753⟩,⟨Z2862,(R Z5838 u114 114),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z320 71),Z4306,Z7513,(R u71 Z320 71)⟩,⟨Z1073,Z5017,Z1073,Z1073⟩,⟨Z1963,Z5506,Z1963,Z1963⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6764,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z480,(R (R Z4616 u43 43) u107 107),(R Z7743 u28 28),Z480⟩,⟨(R u121 Z1274 121),(R Z5240 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R (R Z5632 u96 96) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3469,Z6934,Z3469,Z3469⟩⟩,⟨⟨Z657,Z4814,Z657,Z657⟩,⟨Z1487,Z5322,Z1487,Z1487⟩,⟨(R u57 Z2521 57),(R Z5741 u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3677,(R (R Z7103 u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R (R Z7373 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z4948,Z884,Z884⟩,⟨(R Z1816 u107 107),Z5429,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5862 u114 114),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4394,(R (R Z7561 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u94 Z1110 94),Z5034,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1997 7),Z5530,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3263 u125 125),(R Z6808 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z518 u43 43),Z4724,(R (R Z7787 u44 44) u108 108),(R Z518 u43 43)⟩,⟨(R u94 Z1331 94),Z5263,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5655,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3524,Z6983,Z3524,Z3524⟩⟩,⟨⟨(R u94 Z695 94),Z4841,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1579,(R Z5350 u96 96),Z1579,Z1579⟩,⟨(R u116 Z2644 116),(R Z5775 u114 114),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3759,Z7146,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4086 u43 43) u107 107),Z7423,(R u84 Z186 84)⟩,⟨(R u84 Z947 84),(R Z4966 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1866 u108 108),(R (R Z5464 u43 43) u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6305,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4456 u96 96),(R (R Z7629 u44 44) u108 108),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5196,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5580,Z2042,Z2042⟩,⟨Z3352,Z6848,Z3352,Z3352⟩⟩,⟨⟨Z574,Z4772,(R (R Z7843 u44 44) u108 108),Z574⟩,⟨Z1386,(R (R Z5281 u43 43) u107 107),Z1386,Z1386⟩,⟨Z2415,(R (R Z5675 u43 43) u107 107),Z2415,Z2415⟩,⟨Z3574,Z7037,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z740 71),Z4867,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5367 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R (R Z5794 u43 43) u107 107),Z2719,Z2719⟩,⟨Z3803,Z7194,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R Z7205 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z4873 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z5373 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5800 u43 43) u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4114,Z7438,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z4979 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,Z5471,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6465,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4473,Z7652,(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5202 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2054,(R Z5588 u96 96),Z2054,Z2054⟩,⟨Z3372,(R (R Z6874 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z584,(R Z4778 u114 114),Z584,Z584⟩,⟨Z1391,(R Z5286 u114 114),Z1391,Z1391⟩,⟨Z2431,(R Z5681 u114 114),Z2431,Z2431⟩,⟨Z3593,Z7047,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,Z7273,(R u65 Z29 65)⟩,⟨Z791,Z4896,Z791,Z791⟩,⟨Z1720,(R Z5391 u114 114),Z1720,Z1720⟩,⟨Z2842,Z5818,Z2842,Z2842⟩⟩,⟨⟨Z292,Z4243,Z7471,Z292⟩,⟨Z1041,Z4999,Z1041,Z1041⟩,⟨Z1924,Z5490,Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R (R Z6727 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,Z4582,(R (R Z7714 u44 44) u108 108),Z452⟩,⟨(R u84 Z1227 84),Z5220,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2077,(R (R (R (R Z5619 u43 43) u96 96) u107 107) u114 114),Z2077,Z2077⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩,⟨⟨Z638,Z4801,Z638,Z638⟩,⟨Z1464,Z5305,Z1464,Z1464⟩,⟨Z2489,Z5705,Z2489,Z2489⟩,⟨Z3641,Z7075,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,Z7325,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u114 114),Z5416,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2868,Z5846,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z326 71),Z4322,(R Z7523 u28 28),(R u71 Z326 71)⟩,⟨Z1079,(R (R Z5022 u43 43) u107 107),Z1079,Z1079⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5515 u96 96) u114 114),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6782,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z486,Z4668,(R (R (R Z7750 u28 28) u44 44) u108 108),Z486⟩,⟨Z1282,Z5247,Z1282,Z1282⟩,⟨Z2136,(R (R Z5639 u96 96) u114 114),Z2136,Z2136⟩,⟨Z3489,Z6940,Z3489,Z3489⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4828 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5328,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2551 121),Z5752,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z7118 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4014 u43 43) u107 107),(R (R Z7388 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R Z4953 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1825,(R (R Z5437 u96 96) u114 114),Z1825,Z1825⟩,⟨Z2914,Z5871,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z342 7),Z4416,(R Z7590 u28 28),(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R Z5045 u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2016 71),Z5550,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,Z6830,Z3322,Z3322⟩⟩,⟨⟨Z540,Z4739,(R (R Z7812 u44 44) u108 108),Z540⟩,⟨Z1361,Z5269,Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),Z5661,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,(R Z6994 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),Z4849,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1597,Z5355,Z1597,Z1597⟩,⟨(R u116 Z2697 116),Z5780,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3764,Z7162,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,(R (R Z7223 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z768,Z4880,Z768,Z768⟩,⟨(R u65 Z1692 65),Z5378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2764,(R (R (R Z5804 u43 43) u107 107) u114 114),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4194,(R Z7446 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4985 u96 96) u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1900,(R (R (R Z5475 u43 43) u107 107) u114 114),Z1900,Z1900⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6657 u44 44) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4479 u43 43) u107 107),(R (R Z7663 u44 44) u108 108),(R u65 Z418 65)⟩,⟨Z1177,Z5206,Z1177,Z1177⟩,⟨Z2061,(R Z5593 u96 96),Z2061,Z2061⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩,⟨⟨(R Z595 u108 108),Z4787,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1423,Z5290,Z1423,Z1423⟩,⟨Z2443,Z5685,Z2443,Z2443⟩,⟨Z3606,Z7056,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R (R Z7283 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z802,Z4903,Z802,Z802⟩,⟨Z1729,(R Z5397 u114 114),Z1729,Z1729⟩,⟨Z2852,(R Z5824 u114 114),Z2852,Z2852⟩⟩,⟨⟨Z296,Z4255,(R (R Z7485 u44 44) u108 108),Z296⟩,⟨Z1056,Z5007,Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5496 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3069 u107 107),(R Z6738 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z460,(R (R (R Z4598 u43 43) u107 107) u114 114),(R (R Z7729 u44 44) u108 108),Z460⟩,⟨(R u57 Z1242 57),Z5227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R (R (R Z5623 u43 43) u96 96) u107 107),Z2081,Z2081⟩,⟨Z3445,Z6919,Z3445,Z3445⟩⟩,⟨⟨Z647,Z4806,Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),Z5311,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5715,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3651,Z7087,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R (R Z7349 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4941,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z5421,Z1768,Z1768⟩,⟨Z2874,Z5852,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z330 71),Z4359,Z7532,(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5026 u43 43) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5522,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3255,Z6790,Z3255,Z3255⟩⟩,⟨⟨Z490,(R Z4686 u114 114),(R (R (R Z7759 u28 28) u44 44) u108 108),Z490⟩,⟨(R Z1312 u28 28),Z5251,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2161 u46 46),(R Z5645 u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3501,(R (R Z6955 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4832 u96 96) u114 114),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R Z2585 u54 54),(R (R Z5758 u43 43) u107 107),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3733,Z7127,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z156,Z4038,Z7403,Z156⟩,⟨Z917,(R (R Z4957 u43 43) u107 107),Z917,Z917⟩,⟨(R u116 Z1847 116),(R (R Z5445 u43 43) u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2935 57),(R (R Z6013 u44 44) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4434 u43 43) u96 96) u107 107),Z7612,(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5050,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R (R Z5558 u43 43) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3331,(R Z6840 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z545 u107 107),Z4746,Z7822,(R Z545 u107 107)⟩,⟨Z1372,Z5274,Z1372,Z1372⟩,⟨Z2336,Z5667,Z2336,Z2336⟩,⟨Z3550,(R (R Z7005 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),Z4860,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u96 96),Z5359,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5785,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3780,Z7173,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,Z7241,(R u65 Z20 65)⟩,⟨Z774,Z4887,Z774,Z774⟩,⟨(R u65 Z1700 65),(R (R Z5382 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5809 u43 43) u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z265,Z4207,(R (R Z7457 u44 44) u108 108),Z265⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4991,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1908,(R (R Z5479 u43 43) u107 107),Z1908,Z1908⟩,⟨(R u57 Z3019 57),Z6715,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4498,(R Z7689 u28 28),(R u65 Z427 65)⟩,⟨Z1202,Z5211,Z1202,Z1202⟩,⟨Z2069,(R Z5606 u96 96),Z2069,Z2069⟩,⟨Z3386,Z6892,Z3386,Z3386⟩⟩,⟨⟨Z599,(R Z4793 u114 114),Z599,Z599⟩,⟨Z1430,Z5294,Z1430,Z1430⟩,⟨(R Z2452 u107 107),(R Z5694 u114 114),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3615,Z7061,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7295,(R u1 Z37 1)⟩,⟨(R Z809 u96 96),Z4926,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1743,(R Z5406 u114 114),Z1743,Z1743⟩,⟨Z2856,Z5833,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4279 u43 43) u107 107),Z7503,(R u7 Z317 7)⟩,⟨Z1067,Z5013,Z1067,Z1067⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6753,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4610 u43 43) u107 107),(R Z7738 u28 28),Z473⟩,⟨(R u121 Z1265 121),(R Z5237 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R Z5627 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3454,Z6924,Z3454,Z3454⟩⟩,⟨⟨Z652,Z4811,Z652,Z652⟩,⟨(R u94 Z1478 94),(R (R Z5318 u43 43) u107 107),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u57 Z2512 57),Z5736,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,(R Z7097 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,Z7362,(R u65 Z71 65)⟩,⟨Z873,Z4945,Z873,Z873⟩,⟨(R Z1813 u107 107),(R Z5425 u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2878,(R Z5859 u114 114),Z2878,Z2878⟩⟩,⟨⟨Z334,Z4382,(R (R Z7548 u44 44) u108 108),Z334⟩,⟨(R u94 Z1104 94),(R Z5030 u114 114),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1993 7),Z5527,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6802 u44 44) u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z499,Z4704,Z7777,Z499⟩,⟨(R u94 Z1320 94),Z5256,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5652 u96 96),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3517,Z6975,Z3517,Z3517⟩⟩,⟨⟨Z689,Z4838,Z689,Z689⟩,⟨Z1560,(R Z5344 u96 96),Z1560,Z1560⟩,⟨(R Z2634 u52 52),Z5766,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3754,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4066,Z7416,(R u84 Z181 84)⟩,⟨(R Z941 u20 20),Z4963,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,Z5451,Z1857,Z1857⟩,⟨(R u57 Z2945 57),(R (R Z6153 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4442 u96 96),(R (R Z7619 u44 44) u108 108),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5056,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z5575 u114 114),Z2035,Z2035⟩,⟨Z3339,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z551,Z4750,Z7831,Z551⟩,⟨Z1381,(R (R Z5278 u43 43) u107 107),Z1381,Z1381⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5672 u43 43) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,(R (R Z7023 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z733 71),Z4864,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5363,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R (R Z5790 u43 43) u107 107) u114 114),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3786,Z7191,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R (R (R Z7253 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z780,(R Z4891 u114 114),Z780,Z780⟩,⟨Z1712,(R (R Z5386 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2827,(R (R Z5814 u43 43) u107 107),Z2827,Z2827⟩⟩,⟨⟨Z270,(R (R Z4220 u43 43) u107 107),Z7465,Z270⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4995,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1920,Z5483,Z1920,Z1920⟩,⟨(R u57 Z3031 57),Z6720,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,Z4545,(R (R Z7701 u44 44) u108 108),Z436⟩,⟨Z1212,(R Z5216 u114 114),Z1212,Z1212⟩,⟨Z2073,(R Z5615 u96 96),Z2073,Z2073⟩,⟨Z3422,(R (R Z6897 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z620,Z4797,Z620,Z620⟩,⟨(R u84 Z1440 84),(R Z5300 u114 114),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5699,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3619,Z7071,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7300,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),Z4930,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,Z5411,Z1756,Z1756⟩,⟨Z2863,(R Z5839 u114 114),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),Z4307,Z7514,(R u71 Z321 71)⟩,⟨Z1074,Z5018,Z1074,Z1074⟩,⟨(R (R Z1971 u110 110) u118 118),Z5508,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6768,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4618 u43 43) u107 107),(R (R (R Z7744 u28 28) u44 44) u108 108),Z481⟩,⟨(R u121 Z1276 121),(R (R Z5241 u96 96) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z5633 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3470,(R Z6936 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z663,(R (R Z4817 u43 43) u107 107),Z663,Z663⟩,⟨(R Z1499 u125 125),Z5323,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),(R Z5742 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,Z7106,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,Z7377,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z885 u20 20),Z4949,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1817 u107 107),(R Z5432 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5864,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4408,(R (R Z7563 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u94 Z1113 94),(R Z5036 u114 114),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2007 71),Z5540,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,(R (R Z6814 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z519 u43 43),Z4732,(R (R Z7791 u44 44) u108 108),(R Z519 u43 43)⟩,⟨(R Z1338 u122 122),Z5264,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,(R Z5657 u114 114),Z2295,Z2295⟩,⟨Z3528,Z6985,Z3528,Z3528⟩⟩,⟨⟨(R Z700 u110 110),(R Z4843 u114 114),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1591,(R Z5351 u96 96),Z1591,Z1591⟩,⟨(R u116 Z2645 116),(R Z5776 u114 114),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3760,(R (R Z7148 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4087 u43 43) u107 107),Z7425,(R u84 Z187 84)⟩,⟨(R u84 Z948 84),Z4967,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R Z5467 u114 114),Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z6313,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4462 u96 96),Z7634,(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z3353,(R (R Z6852 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z575,Z4773,(R (R Z7845 u44 44) u108 108),Z575⟩,⟨Z1387,(R (R Z5282 u43 43) u107 107),Z1387,Z1387⟩,⟨(R Z2423 u43 43),(R (R Z5677 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3575,Z7040,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4868 u43 43) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5368,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2735,(R (R Z5795 u43 43) u107 107),Z2735,Z2735⟩,⟨Z3805,Z7195,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7207,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z4874 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),Z5374,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2757,(R (R Z5801 u43 43) u107 107),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R (R Z7440 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4981 u96 96),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,Z5472,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6473,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4475,Z7653,(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),Z5203,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,(R (R (R Z5589 u43 43) u96 96) u107 107),Z2057,Z2057⟩,⟨Z3373,(R (R Z6878 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z586,Z4779,Z586,Z586⟩,⟨Z1392,Z5287,Z1392,Z1392⟩,⟨Z2435,Z5682,Z2435,Z2435⟩,⟨Z3594,(R (R Z7049 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R (R Z7274 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z795,Z4897,Z795,Z795⟩,⟨Z1723,Z5392,Z1723,Z1723⟩,⟨Z2843,Z5820,Z2843,Z2843⟩⟩,⟨⟨Z293,Z4246,(R (R Z7475 u44 44) u108 108),Z293⟩,⟨Z1044,Z5000,Z1044,Z1044⟩,⟨Z1925,Z5492,Z1925,Z1925⟩,⟨(R u121 Z3055 121),Z6732,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z453,Z4584,(R (R Z7719 u44 44) u108 108),Z453⟩,⟨(R Z1232 u96 96),Z5221,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2078,(R (R (R Z5620 u43 43) u96 96) u107 107),Z2078,Z2078⟩,⟨Z3430,Z6906,Z3430,Z3430⟩⟩,⟨⟨Z641,Z4803,Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),Z5308,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5707,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3642,Z7076,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R (R Z7328 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4936,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u114 114),Z5417,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2869,Z5847,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4334 u43 43) u107 107),(R Z7524 u28 28),(R u71 Z327 71)⟩,⟨Z1082,(R (R (R Z5023 u43 43) u107 107) u114 114),Z1082,Z1082⟩,⟨Z1977,(R Z5516 u96 96),Z1977,Z1977⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6783 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z487,(R Z4673 u114 114),(R Z7751 u28 28),Z487⟩,⟨Z1288,Z5248,Z1288,Z1288⟩,⟨Z2145,(R (R Z5640 u96 96) u114 114),Z2145,Z2145⟩,⟨Z3491,(R (R Z6942 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4829 u43 43) u96 96) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5332,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2556 u114 114),(R (R Z5754 u43 43) u107 107),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3712,Z7120,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R (R Z7392 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),Z4954,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z5438 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2923 116),Z5872,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4422 u96 96),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u7 Z343 7)⟩,⟨Z1129,(R Z5046 u114 114),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R (R Z5551 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,Z6832,Z3323,Z3323⟩⟩,⟨⟨(R Z541 u107 107),Z4741,(R (R Z7814 u44 44) u108 108),(R Z541 u107 107)⟩,⟨(R Z1363 u28 28),(R Z5271 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5663 u43 43) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R Z4853 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1598,Z5356,Z1598,Z1598⟩,⟨(R u116 Z2698 116),Z5781,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3775,(R (R Z7163 u44 44) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7227,(R u1 Z17 1)⟩,⟨Z770,Z4881,Z770,Z770⟩,⟨(R u65 Z1694 65),Z5379,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z5805 u43 43) u107 107) u114 114),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4988 u96 96),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1902,(R (R Z5476 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6673 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,Z7668,(R u65 Z421 65)⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨Z2062,(R Z5595 u96 96),Z2062,Z2062⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨(R Z596 u108 108),Z4789,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1424,Z5291,Z1424,Z1424⟩,⟨(R Z2448 u107 107),Z5688,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3611,Z7057,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7287 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z805 u96 96),Z4921,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1732,Z5401,Z1732,Z1732⟩,⟨Z2853,(R Z5826 u114 114),Z2853,Z2853⟩⟩,⟨⟨Z297,Z4265,(R Z7491 u28 28),Z297⟩,⟨Z1058,Z5008,Z1058,Z1058⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5497 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨Z462,(R (R Z4602 u43 43) u107 107),(R Z7733 u28 28),Z462⟩,⟨(R u57 Z1244 57),Z5230,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2082,(R (R (R Z5624 u43 43) u96 96) u107 107),Z2082,Z2082⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩,⟨⟨Z649,(R Z4807 u114 114),Z649,Z649⟩,⟨(R u94 Z1474 94),Z5312,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z5723 u43 43) u107 107),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3653,(R (R Z7091 u44 44) u108 108),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,(R Z7354 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4942,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R (R Z5422 u43 43) u107 107),Z1771,Z1771⟩,⟨Z2875,(R Z5855 u114 114),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z331 71),Z4364,(R (R Z7535 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5027 u43 43) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z5523 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3256,Z6794,Z3256,Z3256⟩⟩,⟨⟨Z491,(R Z4688 u114 114),(R (R (R Z7763 u28 28) u44 44) u108 108),Z491⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5252 u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5646 u96 96),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3503,Z6964,Z3503,Z3503⟩⟩,⟨⟨Z683,(R Z4833 u96 96),Z683,Z683⟩,⟨Z1554,(R Z5340 u96 96),Z1554,Z1554⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z5759 u43 43) u107 107),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3737,(R Z7129 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z159,Z4039,Z7404,Z159⟩,⟨Z935,Z4958,Z935,Z935⟩,⟨(R u116 Z1850 116),Z5446,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2939 57),Z6041,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4435 u43 43) u96 96) u107 107),Z7613,(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5560 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,(R Z6841 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z546,Z4747,(R (R Z7823 u44 44) u108 108),Z546⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u125 125),Z5668,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3563,(R (R Z7012 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),Z4861,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u96 96),Z5360,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5786,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3782,Z7179,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R (R Z7244 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z777,Z4888,Z777,Z777⟩,⟨(R u65 Z1701 65),(R (R Z5383 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2771 u125 125),(R (R Z5810 u43 43) u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z267,Z4214,Z7461,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4992,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1911,(R (R Z5480 u43 43) u107 107),Z1911,Z1911⟩,⟨(R u57 Z3020 57),Z6716,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4502,(R Z7690 u28 28),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),Z5212,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2070,(R (R (R Z5608 u43 43) u96 96) u107 107),Z2070,Z2070⟩,⟨Z3388,Z6893,Z3388,Z3388⟩⟩,⟨⟨Z609,Z4794,Z609,Z609⟩,⟨(R u84 Z1434 84),Z5296,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2453 u107 107),(R Z5695 u114 114),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3616,(R (R Z7064 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R Z7297 u28 28),(R u1 Z38 1)⟩,⟨(R Z810 u96 96),Z4927,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1749,(R Z5407 u114 114),Z1749,Z1749⟩,⟨Z2859,Z5835,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z318 71),Z4286,Z7505,(R u71 Z318 71)⟩,⟨Z1070,(R Z5015 u114 114),Z1070,Z1070⟩,⟨Z1954,Z5502,Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6757,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4614 u43 43) u107 107),(R Z7740 u28 28),Z476⟩,⟨(R u121 Z1270 121),(R (R (R Z5238 u43 43) u96 96) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R Z5629 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3456,Z6925,Z3456,Z3456⟩⟩,⟨⟨Z653,Z4812,Z653,Z653⟩,⟨(R u94 Z1481 94),Z5319,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u57 Z2515 57),(R Z5738 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3674,Z7099,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z87,Z3974,(R (R Z7366 u44 44) u108 108),Z87⟩,⟨Z881,(R Z4946 u114 114),Z881,Z881⟩,⟨Z1814,Z5426,Z1814,Z1814⟩,⟨Z2888,(R Z5860 u114 114),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4386 u43 43) u107 107),Z7549,(R u7 Z335 7)⟩,⟨Z1105,Z5031,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5528,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6803,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z514,Z4716,(R (R Z7778 u44 44) u108 108),Z514⟩,⟨Z1322,Z5257,Z1322,Z1322⟩,⟨(R (R Z2186 u108 108) u122 122),Z5653,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩,⟨⟨(R u94 Z690 94),Z4839,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1562,(R (R Z5346 u96 96) u114 114),Z1562,Z1562⟩,⟨(R Z2635 u52 52),Z5772,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,(R Z7136 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4072 u96 96),(R (R Z7419 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z944 84),Z4964,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 Z1860 116),Z5452,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2946 57),Z6189,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4447 u96 96) u114 114),(R (R Z7623 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5193,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,(R Z5576 u114 114),Z2036,Z2036⟩,⟨Z3341,(R Z6845 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z557,Z4768,(R (R Z7833 u44 44) u108 108),Z557⟩,⟨Z1384,(R (R (R Z5279 u43 43) u107 107) u114 114),Z1384,Z1384⟩,⟨Z2401,(R (R Z5673 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3570,(R (R Z7027 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z736 71),Z4865,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5364 u43 43) u107 107),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5791 u43 43) u107 107),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3787,(R Z7192 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,Z7258,(R u65 Z26 65)⟩,⟨Z782,(R Z4892 u114 114),Z782,Z782⟩,⟨Z1714,(R (R Z5387 u43 43) u107 107),Z1714,Z1714⟩,⟨Z2830,(R (R Z5815 u43 43) u107 107),Z2830,Z2830⟩⟩,⟨⟨Z286,Z4226,Z7468,Z286⟩,⟨(R u84 Z1017 84),(R Z4996 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1921,Z5485,Z1921,Z1921⟩,⟨(R u57 Z3033 57),(R Z6721 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4548,Z7705,Z440⟩,⟨(R u84 Z1215 84),Z5217,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2074,(R Z5616 u96 96),Z2074,Z2074⟩,⟨Z3424,Z6900,Z3424,Z3424⟩⟩,⟨⟨Z621,Z4798,Z621,Z621⟩,⟨(R Z1443 u96 96),(R Z5301 u114 114),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5700,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3620,(R Z7072 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R (R Z7303 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R Z4931 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u114 114),Z5413,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2864,(R Z5840 u114 114),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),Z4308,Z7515,(R u71 Z322 71)⟩,⟨Z1075,Z5019,Z1075,Z1075⟩,⟨(R Z1973 u118 118),(R Z5509 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3211,(R Z6769 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z482,Z4644,(R Z7747 u28 28),Z482⟩,⟨(R u121 Z1277 121),(R Z5242 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5634 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,Z6937,Z3471,Z3471⟩⟩,⟨⟨(R Z673 u30 30),Z4821,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5324,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u121 Z2547 121),Z5745,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7107,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,Z7378,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),Z4950,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,(R Z5433 u96 96),Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5866,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4413,Z7579,(R u7 Z339 7)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R (R Z5542 u43 43) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,Z6818,Z3318,Z3318⟩⟩,⟨⟨Z522,Z4734,(R (R Z7793 u44 44) u108 108),Z522⟩,⟨Z1341,Z5266,Z1341,Z1341⟩,⟨Z2310,Z5658,Z2310,Z2310⟩,⟨Z3530,Z6987,Z3530,Z3530⟩⟩,⟨⟨Z705,Z4844,Z705,Z705⟩,⟨Z1592,Z5352,Z1592,Z1592⟩,⟨(R u116 Z2646 116),(R Z5777 u114 114),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3761,Z7151,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z189,Z4094,Z7427,Z189⟩,⟨(R u84 Z952 84),Z4974,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,Z5468,Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6321,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R Z4464 u96 96),(R (R Z7639 u44 44) u108 108),Z386⟩,⟨(R u71 Z1165 71),(R (R Z5199 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5584,Z2047,Z2047⟩,⟨Z3355,(R (R Z6859 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z577,Z4774,(R (R Z7850 u44 44) u108 108),Z577⟩,⟨Z1388,(R (R Z5283 u43 43) u107 107),Z1388,Z1388⟩,⟨(R Z2426 u43 43),(R (R Z5678 u43 43) u107 107),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3579,Z7041,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4869 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5369,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z5796 u43 43) u107 107) u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,(R (R Z7198 u44 44) u108 108),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35240 ok35240)
