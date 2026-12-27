import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890277923356683) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 8043645207327418089526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476249731208) (lf 675616915825278988) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2040053)) (node (node (lf 9887580933094851559428) (lf 810731504266543128) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 116561118134336) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7453232287984164061210) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 98966248243332) (lf 112162400288796) (lf 98966248243332) (lf 98966248243332)) (node (lf 34638576050203) (lf 119861129461846) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 855774095059959844) (lf 14832853205) (lf 14832853205)) (lf 3211583)) (node (node (lf 4228112407) (lf 1117009267364134996) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 16443326538) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 13556711498) (lf 131407277777063) (lf 131407277777063)) (lf 3219847))) (node (node (node (lf 1597587) (lf 1008922874092453972) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 963870384271835190) (lf 15637815463) (lf 15637815463)) (node (lf 114912724033677) (lf 855760900920426508) (lf 114912724033677) (lf 114912724033677)) (lf 16577781975)) (node (node (lf 1695889) (lf 8265006119719660945432) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1035940077903855688) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822162) (lf 8560145018799807512602) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3408153)) (node (node (lf 118209782161559) (lf 981890277923356700) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 126458870415456) (lf 12685107373) (lf 12685107373)) (node (lf 105785658228184424395685918) (lf 130853024677926) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195211)) (node (node (lf 53328528777241) (lf 7084387492795500675124) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 134706147213400) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835915977) (lf 909831584239665214) (lf 136904835915977) (lf 136904835915977)) (lf 102263909990428))) (node (node (node (lf 13221601413) (lf 15436177510) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 8486367067296275890234) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 87970996813846) (lf 14966989007) (lf 14966989007)) (lf 2105565)) (node (node (lf 3288604689) (lf 8486457120597125791768) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 9150593976835685220424) (lf 12550856883) (lf 12550856883)) (node (lf 48934106505241) (lf 107762877497376) (lf 48934106505241) (lf 48934106505241)) (lf 3227941)) (node (node (lf 88520954929289) (lf 14630469660) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405495) (lf 1103492968507588616) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 999892582073565226) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 864779649745617040) (lf 8486367063997741006900) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14430101699) (lf 87970057289736) (lf 14430101699) (lf 14430101699)) (lf 7449927759) (lf 837768490630152203))) (node (node (node (lf 10268844169) (lf 837764098891923480) (lf 10268844169) (lf 10268844169)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 122055857782806) (lf 114912724066449) (lf 114912724066449)) (lf 3219847)) (node (node (lf 1237139) (lf 136349643374616) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 117661971955796) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 8560199065293870940192) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 981886983751221386) (lf 112162669690938) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926223028256) (lf 1103503965234642976) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564941984) (lf 1071953475720118320) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3514795)) (node (node (lf 12013887651) (lf 981883683269722164) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 122054918258696) (lf 57730333810761) (lf 57730333810761)) (lf 974931) (lf 100064014286859)))) (node (node (node (node (lf 286739) (lf 12886040640) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 864791192469504054) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 720652912099065868) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079)) (node (node (lf 112711552835717) (lf 7822239225953552613400) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8265123235300205346880) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 7453277323980437848090) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 116560313335940) (lf 864793387331960860) (lf 116560313335940) (lf 116560313335940)) (node (lf 1414162721943142426) (lf 9150593984532266614870) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832804045) (lf 999889283538681892) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 10805829783) (lf 14631141466) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 16443572328) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 13959364688) (lf 131407143526567) (lf 131407143526567)) (lf 3408255))) (node (node (node (lf 872488965) (lf 116556688949259) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 123157516910646) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769868) (lf 909804096448970764) (lf 990906280989769868) (lf 990906280989769868)) (lf 2039929)) (node (node (lf 1433759) (lf 918844285347495960) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 116561655005256) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577716439) (lf 1044919782925336602) (lf 16577716439) (lf 16577716439)) (lf 3277083)) (node (node (lf 963857191877664914) (lf 105561572507676) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 864795044787683500) (lf 1035951068054077536) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025162959) (lf 999890383050309670) (lf 123710025162959) (lf 123710025162959)) (lf 3260753)) (node (node (lf 87045020344130017658339344) (lf 8043618184630142189620) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 630578720528236552) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093896) (lf 1044939574134636606) (lf 136355080093896) (lf 136355080093896)) (lf 116553869918219))) (node (node (node (lf 73735) (lf 1138814) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 900822188511789114) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 7453223278585886048278) (lf 16040714443) (lf 16040714443)) (lf 1810621)) (node (node (lf 10805715085) (lf 8265105198911463276568) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 13422805064) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 122056528871456) (lf 53332287332377) (lf 53332287332377)) (lf 3227943)) (node (node (lf 50029859676187) (lf 15435874332) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691372703) (lf 1103512759717183496) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315872) (lf 114361021104176) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)) (node (node (lf 1008911880453030032) (lf 8265042163909842763828) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117661570236610) (lf 91268592222216) (lf 117661570236610) (lf 117661570236610)) (lf 131407076245678) (lf 954862082686615563))) (node (node (node (lf 900803498022609028) (lf 981879286968041496) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 792728653582860428) (lf 918844288031850560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8265082710607389065360) (lf 882787996242837526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3318163)) (node (node (lf 10403111059) (lf 1116976278928293912) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 9150566961834990714964) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 999887084515426336) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473717)) (node (node (lf 156132798865434) (lf 1116998272247857216) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691421857) (lf 134701180977188) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 114361960628286) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 1315079680977813508) (lf 136351522422836) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12101532535098123517960) (lf 855758701897170952) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1666396739890462770) (lf 954865381221548043)))) (node (node (node (node (lf 1138821) (lf 105562445430848) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 13691699254) (lf 15503581351) (lf 15503581351)) (node (lf 14698520779) (lf 7453277316283856453644) (lf 14698520779) (lf 14698520779)) (lf 8523800679)) (node (node (lf 253969) (lf 819738703521300504) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647172) (lf 114359544709146) (lf 186922681647172) (lf 186922681647172)) (lf 3260687)) (node (node (lf 84022336846697872777953286) (lf 1008908577555300380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 1035945570495938646) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 7453277330577507614758) (lf 53332690034767) (lf 53332690034767)) (lf 3506497)) (node (node (lf 12819095707) (lf 16644407416) (lf 12819095707) (lf 12819095707)) (node (lf 1859779) (lf 134703328460868) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 14898937944) (lf 16040911015) (lf 16040911015)) (lf 837753102903230488))) (node (node (node (lf 4630618117) (lf 1117010364661170262) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881714614408) (lf 12214845494) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 1044912086343942156) (lf 5436465227) (lf 5436465227)) (lf 206716307161176)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8265105225299742343240) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 91270202834976) (lf 53332287348821) (lf 53332287348821)) (lf 3440925)) (node (node (lf 1253401) (lf 109959619084316) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 16644030584) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973774) (lf 111062083518506) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424597)) (node (node (lf 87046201075363972785569808) (lf 9150422829054728552500) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 954875284410613892) (lf 7453160220494521352200) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15235375275) (lf 8560226109981379395658) (lf 15235375275) (lf 15235375275)) (lf 229387))) (node (node (node (lf 9739988966106397196292) (lf 900803493189877784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 9150539925943575281722) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 7453250300183650320406) (lf 1712209) (lf 1712209)) (lf 1720444884563640382)) (node (node (lf 11879456905) (lf 8265123213309972791320) (lf 11879456905) (lf 11879456905)) (node (lf 20669964338) (lf 14362968150) (lf 20669964338) (lf 20669964338)) (node (lf 66526963769417) (lf 7674701306558673305632) (lf 66526963769417) (lf 66526963769417)) (lf 3195179)) (node (node (lf 85232590957989897410068490) (lf 112162267037748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 1103509461450686476) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025212065) (lf 130853695766576) (lf 123710025212065) (lf 123710025212065)) (lf 3244383)) (node (node (lf 2886000675) (lf 8043735278220454035508) (lf 2886000675) (lf 2886000675)) (node (lf 126458200178882) (lf 7453277314084833198088) (lf 126458200178882) (lf 126458200178882)) (lf 7449944145) (lf 12080021515))) (node (node (node (lf 352267) (lf 1116987275789402136) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 900825487046672448) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 936831191771381782) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3383707)) (node (node (lf 14161240211) (lf 837768490630152220) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 9150593983432754987092) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 91270471270436) (lf 122610245001371) (lf 122610245001371)) (lf 3408183)) (node (node (lf 1302559) (lf 13423181896) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 134701315194918) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859779) (lf 130854635290686) (lf 1859779) (lf 1859779)) (lf 3375481)) (node (node (lf 12148056227) (lf 7379535399074901999670) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 909801897425715208) (lf 13490495625) (lf 13490495625)) (lf 2007219) (lf 12483387450)))) (node (node (node (node (lf 1204363) (lf 123158993305611) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 9150539923744552026166) (lf 11879637157) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 9395961868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986667575)) (node (node (lf 81605370723245044590002182) (lf 837753102030815256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (node (lf 14832804037) (lf 130852219371546) (lf 14832804037) (lf 14832804037)) (lf 3227927)) (node (node (lf 100615582834835) (lf 102263037575196) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844155546) (lf 126458467762266) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909938767) (lf 114360350015526) (lf 52232909938767) (lf 52232909938767)) (lf 3227973)) (node (node (lf 14966841503) (lf 8043600170231632674868) (lf 14966841503) (lf 14966841503)) (node (lf 11953868501719538221060) (lf 1103509466014089296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121032807) (lf 130856782774366) (lf 8121032807) (lf 8121032807)) (lf 11542953995))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 918839889582620730) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7010456384819777716246) (lf 7449731147) (lf 7449731147)) (lf 140754200477940)) (node (node (lf 5435957261) (lf 13691453464) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 8265123239698251857992) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 7453277327278972731424) (lf 53332287348809) (lf 53332287348809)) (lf 3211553)) (node (node (lf 48930482233353) (lf 1008922871206674460) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 1103473177297993736) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926440472734) (lf 7453340383171314171946) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424599)) (node (node (lf 106113677861009) (lf 7822284277342989189172) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503794371) (lf 7010456377123196321800) (lf 15503794371) (lf 15503794371)) (node (lf 15168258218) (lf 1044949469739286608) (lf 15168258218) (lf 15168258218)) (lf 102266125246522))) (node (node (node (lf 9740205143287027277830) (lf 10200776728) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915728511147) (lf 981886981804605498) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858317001) (lf 104463671476246) (lf 114912858317001) (lf 114912858317001)) (lf 17248821441)) (node (node (lf 14027202705) (lf 8486511163792654336024) (lf 14027202705) (lf 14027202705)) (node (lf 12685058227) (lf 15436709990) (lf 12685058227) (lf 12685058227)) (node (lf 103971162662587912732344344) (lf 8781505950983259668512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178801)) (node (node (lf 120409073868947) (lf 12215222326) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 1103503964831989786) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709890896033) (lf 8191264192615101841456) (lf 123709890896033) (lf 123709890896033)) (lf 3375457)) (node (node (lf 15235063971) (lf 117659824472116) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 860209) (lf 837769590141796363))) (node (node (node (lf 1400971) (lf 7379508360984463310872) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 13691781184) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 7674566195271317061658) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 12147957893) (lf 98964502642716) (lf 12147957893) (lf 12147957893)) (node (lf 1107986125593821334) (lf 14228111444) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999920078253801626) (lf 122056797306916) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391803)) (node (node (lf 6375612447) (lf 963886880033259604) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231151776) (lf 134701986283568) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407277777123) (lf 122058944790596) (lf 131407277777123) (lf 131407277777123)) (lf 3473785)) (node (node (lf 12148056197) (lf 9150422830154240180278) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035269) (lf 999873890375893000) (lf 128107132035269) (lf 128107132035269)) (lf 1859795) (lf 102263910547514))))) (node (node (node (node (node (lf 155653) (lf 1008911876090232839) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 8265006136212335362102) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 7453178237092054122508) (lf 1663051) (lf 1663051)) (lf 2007253)) (node (node (lf 1206973497100812292) (lf 6863008534118911098904) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468967) (lf 9150539929242110165056) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 7674593216869081333786) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 116558434287748) (lf 12214255644) (lf 116558434287748) (lf 116558434287748)) (node (lf 1414164371814629418) (lf 9150566962934502342742) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 8560145024297365651492) (lf 14832853197) (lf 14832853197)) (lf 3244351)) (node (node (lf 6375596055) (lf 116559776301140) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 16443375696) (lf 5033730115) (lf 5033730115)) (node (lf 16577798375) (lf 122059347443786) (lf 16577798375) (lf 16577798375)) (lf 3416479))) (node (node (node (lf 1597603) (lf 14227767307) (lf 1597603) (lf 1597603)) (node (lf 15637733513) (lf 119858981978166) (lf 15637733513) (lf 15637733513)) (node (lf 121509793800333) (lf 8560145011103226118156) (lf 121509793800333) (lf 121509793800333)) (lf 16577781943)) (node (node (lf 1302667) (lf 105563317338136) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 1117004871196672072) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 909811793030365210) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490073)) (node (node (lf 118209782145171) (lf 1008911876090232860) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 136354475212896) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195735) (lf 7453340380972290916390) (lf 123710025195735) (lf 123710025195735)) (lf 3178833)) (node (node (lf 53328528777233) (lf 7379535397975390371892) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747322053) (lf 1103509466953613406) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016103) (lf 936853182003937342) (lf 16712016103) (lf 16712016103)) (lf 105557411463179))) (node (node (node (lf 1351813) (lf 16643981323) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 9150449853951027707962) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 7010483406417541988374) (lf 16040730831) (lf 16040730831)) (lf 2105533)) (node (node (lf 5436088337) (lf 9150539907251877609496) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 1008916276150272072) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882073) (lf 111061412429856) (lf 66526426882073) (lf 66526426882073)) (lf 3309861)) (node (node (lf 10805780617) (lf 15033171996) (lf 10805780617) (lf 10805780617)) (node (lf 106115691405487) (lf 134699301928968) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 1044928579018358826) (lf 53332689952801) (lf 53332689952801)) (lf 3342681)) (node (node (lf 1008894837821472912) (lf 9150449850652492824628) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843523) (lf 7453205256490795139080) (lf 15503843523) (lf 15503843523)) (lf 8523735087) (lf 837768496066019380))) (node (node (node (lf 110511187435657) (lf 900814493675225112) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556881) (lf 127553416003606) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 1269907) (lf 10201579544) (lf 1269907) (lf 1269907)) (node (lf 34638307581975) (lf 9150548947436481200212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 8781559994178788212768) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375413)) (node (node (lf 8043618172539877081226) (lf 12483657786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047604256) (lf 1103509462792863776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005126304) (lf 8560289146082511536176) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539297)) (node (node (lf 15235113123) (lf 123157382692916) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 127552476479496) (lf 48933703852041) (lf 48933703852041)) (lf 974899) (lf 100064887291958)))) (node (node (node (node (lf 548883) (lf 1116998268757737479) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 109963377180726) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 8191075021639542636556) (lf 13893214411) (lf 13893214411)) (lf 8121147495)) (node (node (lf 774698310208405636) (lf 8264961083723387158552) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 119859653066816) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 792718202718519322) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 116560313385092) (lf 900822184887795740) (lf 116560313385092) (lf 116560313385092)) (node (lf 103916399648923) (lf 126458199326806) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197329612) (lf 93469628776486) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3375425)) (node (node (lf 12819112095) (lf 15033794656) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 16443621486) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 122059750096976) (lf 15504007335) (lf 15504007335)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 1008923973604081750) (lf 2483101701) (lf 2483101701)) (node (lf 15637815433) (lf 1008906380545622070) (lf 15637815433) (lf 15637815433)) (node (lf 990904631520952460) (lf 8781559983183671934988) (lf 990904631520952460) (lf 990904631520952460)) (lf 66528440295513)) (node (node (lf 1695903) (lf 7822320290746845429784) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 9150539933640156676168) (lf 12953460881) (lf 12953460881)) (node (lf 14967038103) (lf 1071941381092212762) (lf 14967038103) (lf 14967038103)) (lf 3293467)) (node (node (lf 963870386017198226) (lf 112163608395804) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564735) (lf 1117015861346893920) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 1044926379995103270) (lf 123710025162911) (lf 123710025162911)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 8264979113515059462196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 954875284611965122) (lf 5682272789415183171592) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040878283) (lf 936856480538820676) (lf 16040878283) (lf 16040878283)) (lf 117653515763723))) (node (node (node (lf 188423) (lf 94568200765464) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 13691732026) (lf 12550774955) (lf 12550774955)) (node (lf 1827023) (lf 738672808166719510) (lf 1827023) (lf 1827023)) (lf 140753864720572)) (node (node (lf 11879456909) (lf 117657945423896) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 1117002667207360584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 127554087092256) (lf 66526426865737) (lf 66526426865737)) (lf 3260711)) (node (node (lf 50031738724379) (lf 16643981340) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 1103489670241091596) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 11811881008) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490139)) (node (node (lf 1335331) (lf 109963242962996) (lf 1335331) (lf 1335331)) (node (lf 126457663258818) (lf 7453232278088559411208) (lf 126457663258818) (lf 126457663258818)) (lf 909417) (lf 963869282075574283))) (node (node (node (lf 1138699) (lf 1008900884732313624) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 7822320312737077985344) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 941365585509941392) (lf 909809594007109654) (lf 941365585509941392) (lf 941365585509941392)) (lf 3449251)) (node (node (lf 12013723795) (lf 1409052) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 981901275455766612) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 1044923081460219936) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506485)) (node (node (lf 1279039888305635340) (lf 105564660023360) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 1103509463061299236) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892579) (lf 12751405118) (lf 1892579) (lf 1892579)) (lf 3424627)) (node (node (lf 160531180961796) (lf 12080627764) (lf 160531180961796) (lf 160531180961796)) (node (lf 12101532535098593320968) (lf 8781505937789120135176) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 2023669) (lf 963872580610506763)))) (node (node (node (node (lf 1204357) (lf 1008916274136809479) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 112162400878646) (lf 15503646887) (lf 15503646887)) (node (lf 13893198019) (lf 792710506137124876) (lf 13893198019) (lf 13893198019)) (lf 8523800663)) (node (node (lf 385041) (lf 7084387477402337886232) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 9150593972437638709312) (lf 16040452267) (lf 16040452267)) (node (lf 186922882998340) (lf 10335485978) (lf 186922882998340) (lf 186922882998340)) (lf 3293455)) (node (node (lf 84023517438318590189256710) (lf 12482723868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 1117010363788755030) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 104464745218086) (lf 69825498701915) (lf 69825498701915)) (lf 3522881)) (node (node (lf 14966579355) (lf 1409150) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1103509465208782916) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 15570108504) (lf 16577781927) (lf 16577781927)) (lf 864774695634010119))) (node (node (node (lf 4630814725) (lf 117656200593419) (lf 4630814725) (lf 4630814725)) (node (lf 127554490237064) (lf 1035927978309894198) (lf 127554490237064) (lf 127554490237064)) (node (lf 6376005711) (lf 1071933684510818316) (lf 6376005711) (lf 6376005711)) (lf 206716307046488)) (node (node (lf 1140957193) (lf 9150485864056349065240) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 117661166649416) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 7453232291282698944544) (lf 48934106603593) (lf 48934106603593)) (lf 3490077)) (node (node (lf 18143619768329) (lf 1671196) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211759) (lf 1117019159881777254) (lf 35738356211759) (lf 35738356211759)) (node (lf 8265145767599913156766) (lf 11409227818) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490133)) (node (node (lf 106113677910169) (lf 837768495193604148) (lf 106113677910169) (lf 106113677910169)) (node (lf 954875284611965060) (lf 675614716802023432) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15973761226) (lf 8781587038866296668234) (lf 15973761226) (lf 15973761226)) (lf 1138716))) (node (node (node (lf 79791760533807327459983364) (lf 954846689523630104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550758563) (lf 954865384040333370) (lf 12550758563) (lf 12550758563)) (node (lf 6510223439) (lf 765694405930991638) (lf 6510223439) (lf 6510223439)) (lf 1720444884563509310)) (node (node (lf 14026940553) (lf 119856968712216) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 14631403610) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287234073) (lf 855771896036704288) (lf 53332287234073) (lf 53332287234073)) (lf 3244331)) (node (node (lf 102815008776339) (lf 12081004596) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299327646) (lf 16442900502) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345490641) (lf 7453340386469849055280) (lf 141302345490641) (lf 141302345490641)) (lf 3277151)) (node (node (lf 11208532131) (lf 8265096207105371308084) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 792708307113869320) (lf 1646665) (lf 1646665)) (lf 7449944113) (lf 12080734260))) (node (node (node (lf 614411) (lf 94568201568280) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 954875284074168384) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 999881586957287446) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 12147957907) (lf 864790088797028380) (lf 12147957907) (lf 12147957907)) (node (lf 855784546461073558) (lf 1008922873220038740) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 792723700276658212) (lf 120410684874907) (lf 120410684874907)) (lf 3424567)) (node (node (lf 2214846491) (lf 1117002670294368328) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1103509463463952426) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859747) (lf 111063828348996) (lf 1859747) (lf 1859747)) (lf 3408249)) (node (node (lf 99517413499043) (lf 7822257256844736544822) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 8191264170624869285896) (lf 15638077641) (lf 15638077641)) (lf 2023651) (lf 1116994971498381370)))) (node (node (node (node (lf 1335435) (lf 1671179) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 954863185017077814) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 127552744914956) (lf 114912724082885) (lf 114912724082885)) (lf 16712130791)) (node (node (lf 1187979) (lf 7822284261949826400280) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 12885934144) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364932) (lf 7453340374375221149722) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277079)) (node (node (lf 118207768879251) (lf 900825483422728220) (lf 118207768879251) (lf 118207768879251)) (node (lf 846779546229620890) (lf 136354072559706) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825364451415) (lf 11140792358) (lf 69825364451415) (lf 69825364451415)) (lf 3342661)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459205866317692932) (lf 1103512764549021776) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047274569) (lf 130857453863016) (lf 7047274569) (lf 7047274569)) (lf 98959536390155))) (node (node (node (lf 13221568645) (lf 1117015862219309152) (lf 13221568645) (lf 13221568645)) (node (lf 10994520702000933650442) (lf 7822284280641524072506) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 7453178242589612261398) (lf 7449862223) (lf 7449862223)) (lf 136905708437736)) (node (node (lf 2214731785) (lf 7896161310237346398232) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 119860189937736) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 7674638256163890004000) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 1261056276323049494) (lf 14227767324) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 69823216672815) (lf 1103478674856214536) (lf 69823216672815) (lf 69823216672815)) (node (lf 1004422578034032798) (lf 855777393594843178) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490135)) (node (node (lf 123705863905425) (lf 8043645206227906461748) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430101705) (lf 7453178234893030866952) (lf 14430101705) (lf 14430101705)) (node (lf 130857051963562) (lf 1071971067906162768) (lf 130857051963562) (lf 130857051963562)) (lf 1409035))) (node (node (node (lf 9731907717) (lf 1116976278524887064) (lf 9731907717) (lf 9731907717)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 111060741341206) (lf 123709085573325) (lf 123709085573325)) (lf 141303889002688)) (node (node (lf 7674638256168252833928) (lf 9150593950447406153752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 16644669560) (lf 12148170917) (lf 12148170917)) (node (lf 103972048137830297584074776) (lf 7674755349754201849888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211569)) (node (node (lf 837756402512576650) (lf 1035927981396901942) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 16442982432) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 936845485422542896) (lf 141302345375905) (lf 141302345375905)) (lf 3408225)) (node (node (lf 11476983971) (lf 8265123228703135580212) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 111059801817096) (lf 57730333745221) (lf 57730333745221)) (lf 663601) (lf 864791188308672523))) (node (node (node (lf 1663115) (lf 8043591147639215128600) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 112163071967296) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 720660608680460314) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 14295441541) (lf 837769590141796380) (lf 14295441541) (lf 14295441541)) (node (lf 1107989974220062870) (lf 9150621005030519259220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990912328639266970) (lf 127554355527716) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440955)) (node (node (lf 2080595991) (lf 1008922876307046484) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1103509463866605616) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15638257891) (lf 127556503011396) (lf 15638257891) (lf 15638257891)) (lf 3506553)) (node (node (lf 810742502000967812) (lf 837769594705231926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455598217) (lf 1044909887320686600) (lf 114912455598217) (lf 114912455598217)) (lf 1859763) (lf 900825483422728199))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232843) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 105565330604086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1486230763019452426) (lf 693631314334793740) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007221)) (node (node (lf 1206980094371930122) (lf 7084369463003828371480) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7449600047) (lf 954868682575216704) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 7453250302382673575962) (lf 14430134467) (lf 14430134467)) (lf 3260685)) (node (node (lf 116560313385106) (lf 1116992771199516700) (lf 116560313385106) (lf 116560313385106)) (node (lf 1414164371814629402) (lf 981902374967394390) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 7453367401470543560740) (lf 15101305045) (lf 15101305045)) (lf 3277119)) (node (node (lf 6375858207) (lf 14362706006) (lf 6375858207) (lf 6375858207)) (node (lf 1614019) (lf 2007128) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 127556905664586) (lf 15638257831) (lf 15638257831)) (lf 3359103))) (node (node (node (lf 873787397950750852) (lf 14228217940) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879620745) (lf 9150566945342316298294) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989769924) (lf 7453367388276404027404) (lf 990906280989769924) (lf 990906280989769924)) (lf 16577650871)) (node (node (lf 1433739) (lf 9150449835259330035736) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 7896161336625625464904) (lf 12953460909) (lf 12953460909)) (node (lf 14967038163) (lf 936833390794637338) (lf 14967038163) (lf 14967038163)) (lf 3162395)) (node (node (lf 118209782210711) (lf 12885426204) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 15033417824) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 909818390100131878) (lf 123710025195727) (lf 123710025195727)) (lf 3211601)) (node (node (lf 53330676293661) (lf 918836590645035060) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 1103512766159634536) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257865) (lf 8191291221909447508030) (lf 15638257865) (lf 15638257865)) (lf 109960491499548))) (node (node (node (lf 1613957) (lf 16644137080) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 864793391492759610) (lf 11745468587) (lf 11745468587)) (node (lf 1695947) (lf 7453205264187376533526) (lf 1695947) (lf 1695947)) (lf 2007261)) (node (node (lf 5436219409) (lf 954846692342661144) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 126457259802696) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 114359947362336) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)) (node (node (lf 87971199107208) (lf 1117015860944044060) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691405471) (lf 1103503963624030216) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 104465416306736) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 1008911880453079192) (lf 864790092957876276) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503909059) (lf 720650713075810312) (lf 15503909059) (lf 15503909059)) (lf 16040911055) (lf 864790088797028363))) (node (node (node (lf 13490069641) (lf 954857689203769368) (lf 13490069641) (lf 13490069641)) (node (lf 103915460010125) (lf 12483280954) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 7453340372176197894166) (lf 123709085524113) (lf 123709085524113)) (lf 3260675)) (node (node (lf 1466515) (lf 9150620972045170425880) (lf 1466515) (lf 1466515)) (node (lf 11437512784544503578662) (lf 963886876946251860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 8191291205416773091360) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391797)) (node (node (lf 18143888236557) (lf 102266125140026) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 16443015204) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 107764890763326) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 1008905281033994292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 130851011411976) (lf 57729796874249) (lf 57729796874249)) (lf 811059) (lf 864793387331960843)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 9150485880549023481910) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 91268860657676) (lf 120410282221763) (lf 120410282221763)) (lf 8121147479)) (node (node (lf 918813498284261508) (lf 100065759117336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 104463939911706) (lf 1744981) (lf 1744981)) (lf 3211535)) (node (node (lf 1237015) (lf 112162668757020) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 136353804124246) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 7453250308979743342630) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 14966595743) (lf 1117015864433901664) (lf 14966595743) (lf 14966595743)) (node (lf 1663171) (lf 134702925807678) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 127557308317776) (lf 16577847527) (lf 16577847527)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 14362001419) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 126456051843126) (lf 96768164659336) (lf 96768164659336)) (node (lf 990906280989720716) (lf 936825694213242892) (lf 990906280989720716) (lf 990906280989720716)) (lf 1693419988264484952)) (node (node (lf 1695919) (lf 7896107267041817853976) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 954873080621727816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16577650839) (lf 7453223284083444187168) (lf 16577650839) (lf 16577650839)) (lf 3375389)) (node (node (lf 963870386419859607) (lf 1008916274136809500) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099727) (lf 7453277332776530870314) (lf 122610245099727) (lf 122610245099727)) (lf 3375445)) (node (node (lf 87046201075363972919820304) (lf 102266661453876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 918844288368394372) (lf 6493929528659879837704) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040878251) (lf 1044942872669519940) (lf 16040878251) (lf 16040878251)) (lf 119852807454731))) (node (node (node (lf 319495) (lf 837753097467166744) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 112162669314106) (lf 102816082649251) (lf 102816082649251)) (node (lf 1958095) (lf 91269531746326) (lf 1958095) (lf 1958095)) (lf 69826438225983)) (node (node (lf 14026940557) (lf 9150548914451132366872) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 14228750420) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 130852622024736) (lf 48933972287513) (lf 48933972287513)) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 1032220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 134699570364428) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 122057602613296) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539291)) (node (node (lf 2617548835) (lf 963882482523619380) (lf 2617548835) (lf 2617548835)) (node (lf 126458200129730) (lf 7453250292487068925960) (lf 126458200129730) (lf 126458200129730)) (lf 909393) (lf 981883680853491723))) (node (node (node (lf 106507) (lf 11543969816) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 8043681241621995257920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322190992) (lf 8191264178321450680342) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3514795)) (node (node (lf 14161207443) (lf 136350985551900) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350171) (lf 1071944679627096096) (lf 122610379350171) (lf 122610379350171)) (lf 3522869)) (node (node (lf 156132597514252) (lf 954873083708735560) (lf 156132597514252) (lf 156132597514252)) (node (lf 141300197744817) (lf 16443031590) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 122058542137406) (lf 15504007363) (lf 15504007363)) (lf 3539315)) (node (node (lf 1315079680977813508) (lf 1116991672091082804) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14027399365) (lf 7453367386077380771848) (lf 14027399365) (lf 14027399365)) (lf 2007267) (lf 981886979388424203)))) (node (node (node (node (lf 1335429) (lf 13422911560) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 8265096208204882935862) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698537163) (lf 104463000387596) (lf 14698537163) (lf 14698537163)) (lf 8523800631)) (node (node (lf 647199) (lf 7379535382582227583000) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1008911878103760960) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 122056126218266) (lf 121510330785989) (lf 121510330785989)) (lf 3162391)) (node (node (lf 84023517546408279848181766) (lf 1035930175722176540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855787295844221098) (lf 123159932829786) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034719) (lf 107763280150566) (lf 53332690034719) (lf 53332690034719)) (lf 3547567)) (node (node (lf 12819095703) (lf 6863008549512073887796) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 134703731114058) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 15972810840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 900803497686532120))) (node (node (node (lf 9463472261) (lf 14630469643) (lf 9463472261) (lf 9463472261)) (node (lf 127555161342088) (lf 1116992771602710582) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449747535) (lf 5903651740395191353366) (lf 7449747535) (lf 7449747535)) (lf 1153058410315284712)) (node (node (lf 2214731789) (lf 900803496814116888) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 9150548940839411433544) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882133) (lf 7674593220167616217120) (lf 66526426882133) (lf 66526426882133)) (lf 3522845)) (node (node (lf 48930482233367) (lf 126457528238108) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956087) (lf 1103458883646619656) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708973726) (lf 122057199960106) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3539285)) (node (node (lf 123705863954585) (lf 7379562419573154644020) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893181635) (lf 5903651732698609958920) (lf 13893181635) (lf 13893181635)) (node (lf 15973761194) (lf 1071967769371279434) (lf 15973761194) (lf 15973761194)) (lf 8455946251))) (node (node (node (lf 9740205138888510980100) (lf 963853888912588824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 117660227125306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223433) (lf 7453277321781414592534) (lf 6510223433) (lf 6510223433)) (lf 17249018081)) (node (node (lf 11879587985) (lf 981868290106933272) (lf 11879587985) (lf 11879587985)) (node (lf 20669964324) (lf 119860458668122) (lf 20669964324) (lf 20669964324)) (node (lf 66526963769369) (lf 8191210140623480274976) (lf 66526963769369) (lf 66526963769369)) (lf 3260715)) (node (node (lf 120407194820755) (lf 837769597792239670) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144299262110) (lf 134700241453078) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025113761) (lf 882802289893998640) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 8781442887394336833544) (lf 48933703852101) (lf 48933703852101)) (lf 7449747505) (lf 98964502642699))) (node (node (node (lf 1155211) (lf 6862999526919656341528) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 981896881838440512) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 87971265249306) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 14295441555) (lf 12080021532) (lf 14295441555) (lf 14295441555)) (node (lf 1107989974220161190) (lf 126458065109076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920078253867210) (lf 111061680865316) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522871)) (node (node (lf 2214846487) (lf 1671340) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305052832) (lf 16443113520) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 114362363281476) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 12148121765) (lf 8264979114614571089974) (lf 12148121765) (lf 12148121765)) (node (lf 14027399305) (lf 8781559980984648679432) (lf 14027399305) (lf 14027399305)) (lf 2023635) (lf 102263037575175)))) (node (node (node (node (lf 1597579) (lf 13691240459) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 117659958689846) (lf 15637733541) (lf 15637733541)) (node (lf 114912724082829) (lf 130851279847436) (lf 114912724082829) (lf 114912724082829)) (lf 16712130775)) (node (node (lf 1302673) (lf 7896071238244798824472) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 1116998269160849472) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 855768597501820954) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 100615985504407) (lf 954868679756480540) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559227) (lf 14630764634) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451407) (lf 122056931524646) (lf 69825364451407) (lf 69825364451407)) (lf 3457353)) (node (node (lf 1318945) (lf 9150404814656219037748) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 134705073340504) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755017) (lf 882809986475393086) (lf 66527500755017) (lf 66527500755017)) (lf 100059182235659))) (node (node (node (lf 1155205) (lf 123153758814219) (lf 1155205) (lf 1155205)) (node (lf 1342097980609806346) (lf 8265006138411358617658) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027448523) (lf 693636811892932630) (lf 14027448523) (lf 14027448523)) (lf 140754200461544)) (node (node (lf 3288473609) (lf 8265096191712208519192) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 981894678385999944) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 8781442900588476366880) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 10805780631) (lf 1117009263874179100) (lf 10805780631) (lf 10805780631)) (node (lf 96111964126363120197550110) (lf 16442785800) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 909820589123387434) (lf 1843297) (lf 1843297)) (lf 3178841)) (node (node (lf 123708011454617) (lf 8265006135112823734324) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843529) (lf 7674539163777948139528) (lf 15503843529) (lf 15503843529)) (node (lf 1957999) (lf 1044957166320730200) (lf 1957999) (lf 1957999)) (lf 1409163))) (node (node (node (lf 10268778629) (lf 83571339657240) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 9150593969139103825978) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 114359276273686) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 1204243) (lf 1008889887871205400) (lf 1204243) (lf 1204243)) (node (lf 12685058213) (lf 1671294) (lf 12685058213) (lf 12685058213)) (node (lf 103972048137830297449857048) (lf 909815091565248544) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3244337)) (node (node (lf 981871590588432522) (lf 100067101884470) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356162593) (lf 1103496268653133856) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564942032) (lf 999895880608448560) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440993)) (node (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 114358336749576) (lf 48933166948361) (lf 48933166948361)) (lf 7047094321) (lf 12214255627))) (node (node (node (lf 1155085) (lf 8264952076524132401176) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8043735284817523802176) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 7453223280784909303834) (lf 14698586323) (lf 14698586323)) (lf 3326217)) (node (node (lf 14295670937) (lf 864791188308672540) (lf 14295670937) (lf 14295670937)) (node (lf 9076653868811560468630) (lf 1035944470984310868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 130852890460196) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506491)) (node (node (lf 4228112411) (lf 14228488276) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231053472) (lf 16443228222) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135805726957799) (lf 130855037943876) (lf 135805726957799) (lf 135805726957799)) (lf 3539321)) (node (node (lf 56628540203047) (lf 7379562420672666271798) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 82472767504396) (lf 128106595131529) (lf 128106595131529)) (lf 1728691) (lf 954868683447631936))))) (node (node (node (node (node (lf 155659) (lf 12885426187) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 9150449851752004452406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 7453205258689818394636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023543)) (node (node (lf 112711552868493) (lf 7379517368183718068248) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 117660629778496) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 7674611231267590848538) (lf 14430134419) (lf 14430134419)) (lf 3293453)) (node (node (lf 954862087250788484) (lf 100064014286876) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1414164371814563866) (lf 123159664394326) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 909817290588504100) (lf 15101305037) (lf 15101305037)) (lf 3309887)) (node (node (lf 10805829787) (lf 1035945573582946390) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 16443490398) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 130855440597066) (lf 16040911075) (lf 16040911075)) (lf 3383707))) (node (node (node (lf 1089541) (lf 1117009265149542484) (lf 1089541) (lf 1089541)) (node (lf 15637815461) (lf 981884782781349942) (lf 15637815461) (lf 15637815461)) (node (lf 936861435992506508) (lf 7674755338759085572108) (lf 936861435992506508) (lf 936861435992506508)) (lf 1117028512710705334)) (node (node (lf 1695883) (lf 864774699795087384) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 8265096218100487585864) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 999883785980543002) (lf 14430134423) (lf 14430134423)) (lf 3244315)) (node (node (lf 819742003801809042) (lf 1116998268757737500) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058221) (lf 9150621011627589025888) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195679) (lf 8191264187117543702566) (lf 123710025195679) (lf 123710025195679)) (lf 3244369)) (node (node (lf 53330676293657) (lf 7822257255745224917044) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111478853765) (lf 7453115184498247565320) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016073) (lf 999903577189843006) (lf 16712016073) (lf 16712016073)) (lf 13690437643))) (node (node (node (lf 13221798021) (lf 1032203) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 720658409657204758) (lf 14966972619) (lf 14966972619)) (lf 2007229)) (node (node (lf 9731940489) (lf 8043744270026546003992) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 136352864600136) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 10738139168) (lf 66526963769429) (lf 66526963769429)) (lf 3211559)) (node (node (lf 1269787) (lf 123153758814236) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1103509461182251016) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457315920) (lf 111062486171696) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 1008911880453079184) (lf 918844287226544180) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503909071) (lf 8191075019440519381000) (lf 15503909071) (lf 15503909071)) (lf 16040911023) (lf 864790093830291508))) (node (node (node (lf 13490135177) (lf 963864888458526744) (lf 13490135177) (lf 13490135177)) (node (lf 846773498580123812) (lf 1116994970625966138) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1008921229322191048) (lf 855766398478565398) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293443)) (node (node (lf 1728659) (lf 1035911485635477528) (lf 1728659) (lf 1728659)) (node (lf 11437512784544503578646) (lf 119860995244116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224209946) (lf 8781587015776552484896) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424565)) (node (node (lf 1279039888305635340) (lf 12886310976) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421873) (lf 1103489671851704356) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214430625952) (lf 111063425695806) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3482023)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 7453340364479616499720) (lf 57730333745161) (lf 57730333745161)) (lf 679987) (lf 864793392365174842)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105561572507659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 900819989488533558) (lf 12282355879) (lf 12282355879)) (node (lf 13758980291) (lf 7453232280287582666764) (lf 13758980291) (lf 13758980291)) (lf 8121147447)) (node (node (lf 918828891447050372) (lf 9150404799263056248856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11745452199) (lf 981890280339488832) (lf 11745452199) (lf 11745452199)) (node (lf 186922882998354) (lf 111061009776666) (lf 186922882998354) (lf 186922882998354)) (lf 3244303)) (node (node (lf 47832447000599) (lf 981886979388424220) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 14362329174) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 96768163708966) (lf 53332690034775) (lf 53332690034775)) (lf 3440961)) (node (node (lf 10671579287) (lf 15436447846) (lf 10671579287) (lf 10671579287)) (node (lf 1728707) (lf 1103509464806129726) (lf 1728707) (lf 1728707)) (node (lf 135805726941351) (lf 130855843250256) (lf 135805726941351) (lf 135805726941351)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 14362435670) (lf 2483134469) (lf 2483134469)) (node (lf 127555161342116) (lf 136351656640566) (lf 127555161342116) (lf 127555161342116)) (node (lf 1695823) (lf 999876089399148556) (lf 1695823) (lf 1695823)) (lf 206716307161192)) (node (node (lf 927837191354318986) (lf 8265042148516679974936) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466419) (lf 8043744296414825070664) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 8191093047033168429088) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773)) (node (node (lf 963870386419851410) (lf 13422362652) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356244511) (lf 15436071014) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245099679) (lf 792726998811541546) (lf 122610245099679) (lf 122610245099679)) (lf 3391829)) (node (node (lf 87046201075363972919787536) (lf 8486340042399976734772) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 954873085387358340) (lf 82472499068936) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040681643) (lf 936859779073704010) (lf 16040681643) (lf 16040681643)) (lf 123151744991243))) (node (node (node (lf 1122313) (lf 864774695634042904) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 116560715481146) (lf 11745452195) (lf 11745452195)) (node (lf 16040845519) (lf 7453232285785140805654) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640414)) (node (node (lf 10805715081) (lf 963853891597418520) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856932) (lf 1035944476218802260) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 7453340377673756033056) (lf 66526426865689) (lf 66526426865689)) (lf 3162411)) (node (node (lf 85232590831888008332066826) (lf 136347898544156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7084410014100092207262) (lf 1103503963892465676) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 127555160834096) (lf 123710025212113) (lf 123710025212113)) (lf 3162463)) (node (node (lf 2885984291) (lf 13691682868) (lf 2885984291) (lf 2885984291)) (node (lf 126458200178888) (lf 7010555456314998652936) (lf 126458200178888) (lf 126458200178888)) (lf 909361) (lf 12080021511))) (node (node (node (lf 221195) (lf 1035922482496585752) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 109964048269376) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229322158224) (lf 8781559988681230073878) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3547567)) (node (node (lf 12013756563) (lf 819754091852234780) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8486511196778003169364) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 8781695102167609573408) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 156132798865420) (lf 1008916279237279816) (lf 156132798865420) (lf 156132798865420)) (node (lf 141300197744801) (lf 1103489671985922086) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 127556100358206) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 11611185315) (lf 7084387493895012302902) (lf 11611185315) (lf 11611185315)) (node (lf 15638012101) (lf 882780299661443080) (lf 15638012101) (lf 15638012101)) (lf 2007251) (lf 12482723851)))) (node (node (node (node (lf 1597573) (lf 116561923440651) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 116560447045686) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698504387) (lf 111060070252556) (lf 14698504387) (lf 14698504387)) (lf 7986798679)) (node (node (lf 647215) (lf 102264782405656) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 127553684439066) (lf 14295916741) (lf 14295916741)) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 1116994970222805020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221082) (lf 9150593986731289870426) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 111061815083046) (lf 69825498701911) (lf 69825498701911)) (lf 3195205)) (node (node (lf 14966579351) (lf 7084369478396991160372) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1103503968455868496) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 127558247841886) (lf 1908841) (lf 1908841)) (lf 10200743947))) (node (node (node (lf 1122437) (lf 119855223881739) (lf 1122437) (lf 1122437)) (node (lf 127555161325704) (lf 7379562422871689527354) (lf 127555161325704) (lf 127555161325704)) (node (lf 6375989323) (lf 84672461881366) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284712)) (node (node (lf 3288473613) (lf 1008918476918358040) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 963880279876485192) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 8191102054232423186464) (lf 48934106603545) (lf 48934106603545)) (lf 3178785)) (node (node (lf 48929945346057) (lf 981901273039798300) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576148511) (lf 1103472077786349576) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926708908190) (lf 127554758180906) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359063)) (node (node (lf 123708011454623) (lf 918839889179967540) (lf 123708011454623) (lf 123708011454623)) (node (lf 14430052547) (lf 84671522357256) (lf 14430052547) (lf 14430052547)) (node (lf 15973564586) (lf 999913472794493008) (lf 15973564586) (lf 15973564586)) (lf 98967589650443))) (node (node (node (lf 9740205143286557491204) (lf 1008889885857382424) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 792716003695263766) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249018049)) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995749) (lf 15034056800) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426767385) (lf 8560145022098342395936) (lf 66526426767385) (lf 66526426767385)) (lf 3309867)) (node (node (lf 120409073901723) (lf 864791195556511798) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144030826654) (lf 1103492969715548186) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490593) (lf 909823887658270768) (lf 141302345490593) (lf 141302345490593)) (lf 3342687)) (node (node (lf 12013838499) (lf 954862085505450036) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 104462731952136) (lf 57729796874309) (lf 57729796874309)) (lf 860241) (lf 98965375664180))) (node (node (node (lf 1269899) (lf 7084360455804573614104) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1008918479602712640) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 7010483408616565243930) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 14295670931) (lf 1116991671687872540) (lf 14295670931) (lf 14295670931)) (node (lf 1107989974220161174) (lf 136353669906516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999920078253867162) (lf 114360215797796) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359035)) (node (node (lf 4228128799) (lf 136353133461624) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231151792) (lf 1103489672657010736) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616103) (lf 13154058308) (lf 61029942616103) (lf 61029942616103)) (lf 3449251)) (node (node (lf 11611185285) (lf 102266795671606) (lf 11611185285) (lf 11611185285)) (node (lf 15638012041) (lf 936823495189987336) (lf 15638012041) (lf 15638012041)) (lf 2023603) (lf 102263037575179)))) (node (node (node (node (lf 1335443) (lf 963886877818667092) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 9150548930943806783542) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 7453340366678639755276) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743)) (node (node (lf 1433745) (lf 8043645190834743672856) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 13691846728) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 8191210137324945391642) (lf 52232775720983) (lf 52232775720983)) (lf 3326231)) (node (node (lf 118208171548823) (lf 963875879145439260) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 1117012562812010586) (lf 12685107381) (lf 12685107381)) (node (lf 105784551419033653416149022) (lf 127554489745446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 35736342732825) (lf 819754096684089396) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853827) (lf 134705744511064) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032777) (lf 8560172060188781084734) (lf 8121032777) (lf 8121032777)) (lf 102258473926667))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 1342104577880973322) (lf 105565599039546) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1712335) (lf 8559982887014198624278) (lf 1712335) (lf 1712335)) (lf 2105589)) (node (node (lf 5435957257) (lf 116558433779736) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 104464342564896) (lf 66526426882121) (lf 66526426882121)) (lf 3326241)) (node (node (lf 10268893321) (lf 14362001436) (lf 10268893321) (lf 10268893321)) (node (lf 96114251522628260181950494) (lf 1103489669972656136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 8191291210914331230250) (lf 53332690018385) (lf 53332690018385)) (lf 3227993)) (node (node (lf 123708011454609) (lf 105565196386356) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503909065) (lf 693629115311538184) (lf 15503909065) (lf 15503909065)) (node (lf 8523735143) (lf 1071984262045827160) (lf 8523735143) (lf 8523735143)) (lf 819754091852234763))) (node (node (node (lf 13490004101) (lf 819749700382408728) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059277) (lf 1008908579568877626) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 10067050518) (lf 123709085556937) (lf 123709085556937)) (lf 3195139)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319574692) (lf 8265105231896812109908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 8191264183819008819232) (lf 1794139) (lf 1794139)) (lf 3260721)) (node (node (lf 981886983952621706) (lf 864793394579767354) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 175926223028272) (lf 134700912541728) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 1044931877553242160) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490145)) (node (node (lf 15235080355) (lf 9150566944242804670516) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 9127526408) (lf 57729259970569) (lf 57729259970569)) (lf 974947) (lf 12214951990))) (node (node (node (lf 9887580933094851559428) (lf 98966247473176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 8265096213702441074752) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 91269800181786) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 14295670917) (lf 900819985864507420) (lf 14295670917) (lf 14295670917)) (node (lf 1531963) (lf 1117009264277127252) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 7453340379872779288612) (lf 15101305051) (lf 15101305051)) (lf 3522875)) (node (node (lf 6375596059) (lf 1035944474071318612) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620096835744) (lf 16443277380) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16040927463) (lf 114362765934666) (lf 16040927463) (lf 16040927463)) (lf 3187075)) (node (node (lf 10846928735012479320070) (lf 7822284278442500816950) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035209) (lf 7453160222693544607756) (lf 128107132035209) (lf 128107132035209)) (lf 1108019663920054450) (lf 963875879145439243))))))
set_option maxRecDepth 524288 in
private def p33016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7042b04f7181321c843464f6f84f63ac2390c7810e413db603c8287015d3dae06a81c29ed311040574ecf81323b3c08942ed85da0d627b3c72308ad3d9614480ae9ec70f6422b405980b23d8677981ae9ebf0d7448d4f5d888214ea7adc43f015d3d6601480829e5701bc7954f578cee1b4a7aac64d067d1a2e04c868b0efe19cc02a4f53809204cc0894f518cee1c9a7a7c68b01313d3604c868d0f021b441204f3f9e7e02623b4c7830ed217a27a0c0491e813d2e180833c9e930e141e44f4781763d1602480589e87127429e85309e8300ac0284ebb826602ec13a86cc8db3012436c46cd80923b5c3aa86cd03fe00240028eba9daf012433d869d1dad3cfe34887058eca1c12760c0991d8206ba79eced10d4d3cee3aa86d69e73065417a47198ede1c6276fcedf01313cde34680989e6b3c541b24f339de606a2798c049016601fc0298f2f8cee1a0a796c0df02213cae180823a9e5311e428784e49e4f0a2c1aa4f2580e208ea791c33106bd3c863c486f98f061be278fc7650da93c7639587090d113c6e36b87550d0d3c6630485131d353afe03a80cb04c23afa78bc1bd0acd3c563ba870e9e2711dc2678e968cdb19b43994f1188e21522787c6090c5d3c363c487478f061d1a3bac7770ee91a4e34980988e771cec3b0878c8e5f1e0c3974f0b85660b42738c0c903811bde1af8e710ded3c2610c82f49e0f3a141674f058c26145c3294f0385660b3a780cefd06fd3bfe15b833906093bf60648eac8f0b1e1c3c28e889df70acc18286f70f0e1dc43174ef9888602ba77bc0c71db93aae04e80a31d553b1e11e80991d8e1b42367c77f0d9d3bd63b786c89de71aec33bc76f0ced3bc602580991d9e045a777c7870ded3bb60e88ed89dd702ac1ac4ee99d0a18ba713c0371c4d3b9e743862e8d031e0434046718ce21e14329466180e201343304ee58d8e3b8e3c086d09db7013476d4ee180ea0334045466183a2198476d4edf8d161dfc33f4edd80ea00d4045468f8d1e026276dc1d104013b660ff86618d8e1984368823c9daf014400181109dab01fc14f86810f021b6a769c07b087a02ba370c6e101313b463b786989d9f1a643b7868e8dc31a4471281108cd319a43704ead80ea3aaa34ac77f0d291b6602880991d5a19ca32ec29f0db21974367823c9d6f0fb41d646c59d6e1b12766c17b02213b2e14a82f89d931dfc3624ec78f021a32762c36b06a93b0e35b81aa9d833ab435b4ebf807e022a75ec0e1024d1a6e34d87650d953aee08880511d731a5475bc77f0ce53ad61fa80689d6719a4366415f80ee057a758c1d103fd3abe14f80990db23ab63bf868a9d5700f40454ea9813a3a9e04f83589d4b18243288ea39baa18b20b1c07702c53a860cc8e9f889614ea6ecc6091bb10d4e2cc898e86a30d4c05483509d3b189409082c305ed3a6e26884550b3e391237ac6030746142424d466f8cde1bd231cc6030c7107760ee81df0bfd3a6630085a10c693a5e24787330c6219b6336877a9d033a043c24e9580c20512749c1a10a913a4618285e709c93a3e09082f89d1b052c0b44e8b8e660acc33686eb05a13a2630486529d0f0b44742c7730dcb1e0c372466b8eea19ac741c70f06bd3a0633887710c6139fe14d835e9cfb035c0e34e7b83320d5405685389cf3187c72e4e778bce0b4273ac6090c6139ce0eb80249ce319c43854e6f8e62123a736c47709c939ae30a86529cd3069c1b046ef8f0e1bba733c5471ccb1cbc3c1875a9cc711e427246e78dce0d84335870e9cc31e143c386e29cbf0ac41684e5d8cae396e30086388ed71dac2f44e598d621cc63bb87309caf1d143c386ac8d4719b43514e558e5a394e3c387449ca31d143c387709c9f19ac37982e68e6f1cb43c387369c9b1ac4725c7770dcd392614882549c8f140c20884249c8b18b4721c54708e31dd43bb875c88cf119c05084709c8319043248505038a070c0c583769c7f0b6c07281009bef0e346fb4e3d8c0a0c8c16f4e3b827a38e607081009c6f15ec2ff4e3595b6166456c463d8caa18f2719c6c50efe1b62718c321063538be2258197095614ca716c3250c9538ae05080ab038538a61e586210791389e067814300d138963b2869a9c470f2c710c57b0b0617fa70fc31f05760b7a0ecc0a70049075e0eb81d90bfd387631084450795386e22283c89c33033c0c481410381385e22780ae9c2b141c2144e138be617e42574e118882383e0c685329c1b195c31e4e0b8c3618ea704c02107120e2c08482db0bfd1d3e3bf874e9c0f04f4702c0e102050726283842c838b072404e81c492d325a41908a429c07180431e4e01888211ba6ffc0a9038d37f61b88dfb81aa0ab20f9c0f303e600926fcc28d0b9137de03d84450831154e2ad85590c95153e2a9854f0c9537d625786211be537ae03d83871bd537ce21f83ed0a6b0e141e545318a6a02ac2984de7887e379a6f8c18d0aaa110429b4def887e0fd41e54ded81a60fec0344deb883610f420c4de9887e0fd41e44de787ea11ba6f2c1db04a9378e2f78de18a0e192a6efc5fd0bea084c17c4ddd8b2237126edc45d08ca02ba6ecc62f1baf19446eac7711ba71e1c3c24dd18c1a130c3184dcf81e205726e6c60f0c61372e23f8481004937262f182ce9b8f0adc19683029b8b076c14782169b87143c6e0c47909c5) (ReplayFast.packedGroup 6 0x26432e800f19852fb60ca8ebc801f0744026827300e2387c5d38661047a15d43698f3b1da23bd40ff82e10d562ec40bd80df02261a4c24e842f07a20e041c2800f00622fb2346c68d0479387e0c58143019e38760e880711c1b38340e04e1b85323dd232ecd17013219746614e1181ce1bd232ec1d100e2062c064865d06b607040a18bda9c1b0d6c32e4e0b807e0324132808a9c1309cc038829f0cba1b740028de78cee01426f2c3850759373e1c283ae9ab3073c0158d53847a3d5c0284d39805e073c0408f1b047934b603881cf0cb9349e06b81c29a4b00bc120c1cf048208f2691c71306c10e261c583890bfd34460bf871e98a3014475c8c509a1b0a641ab4cb983160702659c6ef0dc532263a985468f0302dc01787808d3b1a740944c858cea1a04040478382663142380cf251dc61c0234ec62505e90bee170869c8133345c04c82e105f6345c04c82e11a62074413a869c85f7354c6448d2d04fa0c040e88f250da63bd40ff42f385e617dc17d4519830a146202cc04900b11976139865c80ff09f403f478180da3b523bfc06d1efd1dde0368ede8edf183c77d476d808a38223b5ce1d095d07ce07c81f2847709f411d4767817e3d8a3b2c06d1e611d860ba8f528ebf05d475d475780da3d62330c27b0cc10156024805480a3012402840578092015a029c04900a50536037814c83ff01340ff408380da020a11ec0710479053e037814e82a301bc0a8440580e61012101c04d0405081e0268206840b013410241178096045a089c04b0225045602581148223012c088408180da0202042c06d0109101e03984068c6b180431a47558eee1daa39cc7770e711bce3bb86f28d5f1e0c357473f8ede1cfa360c76f0d811c7e3bf8f4e8e2b1dfc38f47138e2a1c4a37fc7150dfd1bb638a86ec8d6b1c5435a47538ec21d7a3a5c7610e951cce3b087328d671d84359471d8ece1c72384c7090ead1d0e38487428e571c24395471b8e121c6a361c7550d851d063b287528e2f1d943a046bd8eca1af232fc7810cbd199e3c087168bd31db42f4400f8cce003a332c665001d197e32f800e8da302ec02486d099030c040be827d067931560268f6e98a3037c0258ecc989f186c74c46398c3a18e261dc0791c9118f6300863c982318047054c0f808638fa5e8c6011c192f360698de6883301ec20c408f80ea023a12ac07904a92f2e03c8de4811b01d4046408b80ea022a24dc60309350b7e30282de8c6f180431b463b8c0218ea3c3c0771b9d057603b815c82b701dc0ad416180ee05823a2c6051c3d1b6e1c68e1a813302646b346d7827206aa368cf3300a102666a380991a6101662a283e300b11b262b880248d33196c325409981321a6468b409981321aae09e81891d7918d630e863484833e14369407f80e20c0412086d70eaa1a1c11d800300fd0cfe13b833e83d300bc0f44699991e074403882770602090436887810db609dc661833f8182303a11dc07102fa0c0411d814c8133026419f8d668d1b1b4c3b786c10d910cfe3468c891a2234b462a806f02fa0c0406f804d050207441718241047e1b4c36886d70ede1e043aa86990e021aac33181171e960cfc0a6813106b6067c28d8cb91ab2033c0c681c08d9300bc0f5468d9a2e34c413b868d18760b8c0e8869d80e2013476c468d83a201c413b830104821b4c3b786c9009a09dc7c48eb08cc705f402682e31e5914762aa8e10813302646b3423f80de3df204cc663179a34446868bcb1902313c13b80710602012405e817d01be14740a8814d09be0264659813306ba08fc693868d0da61b443b787810d321ae47a98f43035d1a3613b8c10847f037c038869d047d0266024807104ee01f40ce8c110da61dbc34c809917a2044c23c84e30e8a1e1c356816e81331b443c0868d0da61dbc34c8098982301c411f469d8da61b443b787810d321a3469c81128a3b0c0403882771e3d146628c8ef1022e147434e8707067d146628d85191e7e0cfa5e6cf891799303e1ae829e979b0a040268bcd190a01c47764bcd850201340378ee502fa0a045e68d2c8cc7348c3318c111a2234345e58c81181e09dc0388301017a08fc36b87550d0e3d6204cc0bd009209dc04c851917a2044a608c2e31f1a30ea331cd231f26348c037817d0cc634446868bcb189e09dc1808049047e1b4c3b786991e5a2f4609b8d248cc705f4037804d050231445e88d2d18aa304418081d101be02cc01482410da61b443b787810cc61a64364868d001e045c1038099070212742ba842f07a13146140804d00de3b946284f8b831a14ea628c28102fa2f365e68c509a73146404c4d239a46354c64d8d3917ce307c13a806f03a202f40148f8b04793e4e6408c03190a0134140806d1dd92f365e680bd0d9a04dc69e4f918a6e14e47c7c48309f53b961808eb11dca08fa78fc23f0d533c7c3544f8d80de0a041718c55176231445ff80bd0602074401482411f171b5c3aa868701051c1e3aa870686fb1904324837686eb0df432183749f13345c7c3c2e318b51a963bf86a49f0b1dbc36081ea9f0701dc0c98f7a9f0306240574ded807637b27bfc0b71d5d080602682009efb054411dc6a90eca1b5411d46918d2202627adc0d91eb53dee06c8f689dbf3b7c0414f79854602ba76ec0d105423b727bbc2991df13dd622680ae9ee7)) (q (ReplayFast.packedGroup 6 0x3b243678c551e4a0b8417f83588f23112c1e846cd8cc61a340b8828b04f60dac36646638d1a31bc33180cb00ea05fc0b9828b0f22337c2258c4898df05cc0b8828b04f63d04339834f06d6330a612c3ef07951a363468c248d9b0d3c3398e0c8d1b09ec366867303a21a32632c0cb1d5931260ca80ae8d9b3d0475f8cf48cc73e3467a433780fe345c007866319361b346248c65066e19ca632cf991805312603f8663001e345c3668c2584f60744612823c866f09ec0e88ec90d9e315419b8f248d9b09ec75f8d5918f9198e03f8d17001e198c06580d50d9a359a615cc8500a51b367cf827b03a20c046128f248d53065c093466380fe345c13d81d1001e1aa40be86631aa6307a331c17d1f3e09ec3318efc8d53003c68b807f0d5209ec0e886cd184a3c941808c1f0052014433986751d921a0462a82e10d56333c0b28080984b09ec038804d0da63b8c33b8ef51e6e01447a28edb085e00b401483d30aea14d461246cd801e345c366807e97ff0a3415646cd8d9a09ec3318eac8d9b09ec0e88071009a0c0479286d31dc63afc33b8ef51e6e3d040288f451db610bc01683d30aea14d468246a984f607443668c6506023c9436986771e82014462480290d511b3613d8c2b0d9a0b8c6b346a99d7e2ffa331c2611ab233fa03fcd17001e01fc647866301a22f6a331cbdb0cc61aa2636c6951d85198e36a827b0cc6059466146d583160dac0a181c08d531b5463686d5182e065403a86a902e605fc66f8e171eee338c66d85d104563382354c195051609ec0e8804d0d5131b660b8791051609ec0e88071009a1aa40558199047a19843698ee30aea3b4479b8cad18da10ec6fc8c6e995b037c0898d83188b127c6c0479182e605ec62246d58daa0dac70c46d583160a2c62d827b03a201340bd8c170d5301c403a80af085e3b1a03fcd1704f60744007807f01a2032c06a8bbb17ce2f0c5d38f9f060205943548f85000619fc040407f991e345c0e8800f0f221b540f48cad00fe2f9a656c27b0cc734e41128cf483d309ec0e881651786333c01b83011e4a1b4c76886c10cc63114070813f044a040465682cd03d11b5613d81d1184e2f9c1808f250da61b5476887050cc63e5c5d881891ae704f40e04c279ace2fd613d81d106023c9436986d51dea1c145fa8f971c312fd67c48c548f23003c68b827b03a201c40268c270f223e7c6b98be7174e0c0403a8f250da63b8c7688f370cc610bc5d880af032e2fcc21d8ed917e935ce60b8f9f04f60744038804d047a3b8c79b8d6700ea10bc05781d104f608f43698ef5006a023475f8edd0842090613d8cf51ae600cc1204edd9dba065c6c184331afd3b767c38c548f23309c68b827b03a201c4026879117ce2e9c180817d00ea3c943698ee31da23cdc331842f1f022ec23c8cd1704f60744038804d001e3b7460f830102fa3c943698ee31da23cdc331842f17fe06240a08e19015e1e441b883189dbb09ec0e88ef7047a1b4c76882a51c32359c3318c5a985705f40bd8c64984f345c0078bdb04f607446138edd183e0c0401b8f250da63b443318bff027e3ad2613c28d04f607440268edd1856309a7cfc17d02e6333a7ceced10cc530ae0388c1f18560c040be84351e993cc605980291e613e6e0598f99805201427cbc35b19020b843558f889f2b10d438f4f938a12192a7c2c30104fa1a943678f8500123c927c6c36b0516032c13082ac9f0b0c040be814c9eff0d5c160831a9efb0d140574f77851606647bd4f758332385a7b7c1030216039416f4ed99db217227b1c56b0b71351e23d86f4801f003c6a34f5981c204ba7abc1951eed3d4e0d580810d021ae2007c00f1a613d3e1c483ae8da300a40b286d09e97113c6d84f4387e608d270bc2991c2d3cfe22584ab079d003e0078c8e9e673d147a884569b0f04e46c045c19de606aa04cc44b0791003e0078d17013205cc06081d100e209d4026823d0cc23b8c2ba8f37085e17046d88d869e6332140284f2d85660c0a78fcf850d053bee21f83c89ddb0b3c372870d06bd3b962a281aa9dbf10fc2344ed98b0e16e276ac09f013a0d52766c2650c953aee01183ac9c7f1c7c7614e1d803e07ea343c2bb0592040232ec38507a1003e32e800f1a2e02f40e88273182e08f479d86870ead38360288029182d0d3e0e88ec90d9e07fc79282e105fe0d3a6a9c0291aa5197632e8cc28d5305343548f248cbb003c05e8d1703a201c404c818b019219740988e0c9c37075c0fd4e098cee01526d9c44d0a6919760c580bd03a209cc32e8e0b1c1208f41ad86d30cee3d145c0c0c91702360475883e31afd1a36367823c8cbb33d405e82731ab1003e68b8099001e19746618ebb03a2013413980710d1a198411e85750da63b8c77a81ff05c21aac5d8817b1e6e10bc2e08bf51b630a642e4468d8262033c346803900d208a46d883f51afd36c62ee8d848d1b07441398c170d1a33d232eccc3001e345c70e8bdb018a032404c8075006a1974114813100d2062c33083f51b6119760648131006a01a4062865c9b6336c42bb8e1b1b65387600780991a2e062c06481311c39003e0078e3f1d7702dc60b4e3f801e330c71f8bda9d63154c0e34e49887e0f4271fc0990316031405880351c4e050c04681c308be35fa70fcd850aee34346c3465d845e0ffc6bf400f9a2e) (ReplayFast.packedGroup 6 0x393e727878a8cdf0b9c337877ca01b08941bf4d878c0a361a805c46f0851402600c80110c0a180c08450078a261392802cc9d19a6059461050038052014c79787569967183c15b82d119660b9a336c66d091d400630e8e5a9fff029c052807b00f23b642db4f9d864a3e727fec64906fd3fee30e8e5c9ff3048423d849b095e112c6124ff78c7e07860f081e30bfd3fd63a3875b0a913fce03882730d2530961c28c249fe3037c7674fef850206143474fed826e04527f5c6110ca13fa606a818b015d3f9e06a818d015d3f966bb83d91b113f8e22683ce9fc310fc2354fdf850e095c7eec1d504a93f6e0108fb71b96040a7ecc03900d11e163c287709faf121425483910bfd3f561db80249fa73f14057807706353f466408dcc9f9f3c342724fcd89b61d0c33e4fcb89c2101a634c3e307b231a27e4c591042d3f1e32a864a829b05ec06f814c9f8b01e414880ae9f870c3c1a84fc185160d5a7dfc0ef02c53b3e0258ece9f7b05ec0a68f3d02253eee02380249f73073c7924fb78ada188c2ff42a985520c94043826a847b09cc0e7823c9f6b063c074812e9f67112c1e74ec3888a3b0a7d8c61f1cb53ebe725870e9f5b0d0416083149f570a2c1ac4fa9889e37e27d3cdd30c9d3e960de850507653e8e23a84b1091d3e7e23a8f9e9f431d4c3c64f9f89623c1424787310f153e76152837e9f3307d416f4f978cae192a7c6c5050c953e26282849a9f0f120c27b410b81c6056a082c10b002604127c2c6af0eb53d3623e86f49e6f0a441ab4edd88fa126a761c38d07950ece2b3856106fe3ddc1bc43ab8756005c1d94eb58a26152274bc411047d39be15d831a89d7146c2754e1f86620c1a70bc62505ed3836158833505cd361e191864a9b0715cc0124d678df6392c7854d598c4a048417b4d53849638c269cc4b51d2d34c619583169a0b140c20884f499ff189409084ae99eb144c2734ce380ce1002670c47719bf39bc3a44ccf85220d52661c75b0eba1cbc3ba848f0bc218c265cc2d10bc618c2656c5d70a99326e23e84f4990b0c843254c819e2a0d8263eceef0d5931be12585b498b7092c18a4c4585660c22613c2a506ed307e037806d182f06940b54c079e521d24601c7750c612fce23b84e897d701cc21c871e97b701d406480ae97ab140c27d4bcf80820232366c6cd179e0a145ea4bbb831a035c7b44ba78ad616ca366c27904ee2faa2b2c035011914b6296848309e9157e0c780e902b513be27787868a331594320855e86e303bc15d815a869f2f4431e81c6822306041718110847f120c27f852309e903c6071818702b502661c284ab0131024605c8031010501fe0ad815f01e213d2007cd3100fe003c11f8091017602fc0598cc31afe04c460b826186e23bf401e826304c207147b786030aa502460488bdb00fe04c411f80b1174d024604886cd047d02461a7809117750d3e007807f1a2e04c41a78bda847f08fc28c8bf300fd2fd601580548d9315cc3644bb181c22ec25f9cd8719852f9e01080e501ce0f4436ac5870b1a17fa11fcc8f001e035468b807f02621b5465c800f00fe345c36a8be702e206240c68d6704f60744026807106023e246c1823f18b52f9e06a8be68dab09ec0e8836b0da92f9e09881c08dab1b546b3437186e2035477e803d04c202347b785090c0609025e1c36b038108fe06f823e970302a40e045198a322e045ed4bb1895604a25c0c07f001e2e0409880d1174f00dc75a4b81991e003c03f8d17026208945c0827b182e330c67a81651a712e06068803700d208945e1808d1ede1424380c3a30849146668b827b03a201fc098800f01aa02445dd87010a3207025abc28b0559146613d81d1009a01c40b8818b031206345f38bb117e60c0406f82e3047f146411f470186d62f9c36ac3010e023e5a048cd1704f601fc098800f044a1b545ab8c7d0122349460146d5801e01fc0988d17069f089406a86d517ea0d3c13d8c1f1a4a33fa36ac037044a2f0c7b7860301210d3e1b58cb885f70e441c785fe812701c413e83011e990246068803700d208945e18efd054a3dbc0e2808d0aa60e8c283842480ff34c403f80910166305c03f80910176024c68b800f05f6330c145836b03163bf41a7826304c233d4339802b1702015a17dc07f012202ec68b80931986074411e86d31dea315417086ab1f12359a120c37306e2192a0f4c43f07950246647807f1a2e003c0f4809117b62e9c05886d4847711ec24d409197b607440498091032a038409f82fb024d0246049823b0122330c06182411afd2f0e1318ef6848301d47bb81d118b6360c06f82411da231140894ba7982e02d466147058eaa1d2427146cd9986030c6bf42418da608f211dc18b06d6074411e86d31dea08ac62a8edb05c2387a0f4c07f1a2e07a438282410d9a08ec5d380b5178508ee01b81d101260c0411d8f2501ba1b4c77a80930162315476d82e11f0e15d409f8cc300d204ac06183b71bde35fa382cc071a2d07a668b800f180e07a41208c168d1b1c146404241801e345c03f8bdb012602c401e808d1d7e1a34070813f020609041d18068980f309c5ed46cd983e02d4667468d83a208f43698d671f3a316a03fc07f1a61198e36281fe866f0ae416f407f9a2e003c03f8337191e1a340b98171051609ec0e886630d9a301c01480510ce6))) (q (q (ReplayFast.packedGroup 6 0x131c583518d863a0b041a08316a317188c870403f807e02328c4c4c72271461e21e855ca273406489c46e7866a1b9a60bc6b50e2606941908e31062a051c1958c1706c601f414d826aa2d340648b45185846e159413751838916056427b5181964612c4586517f85823eda8becd230f1d3dfe0ae8f7ea2f70b041a68314a2f318243088b2ca2ef0c540c8815c9e0f0ac4783517580fa305a8b9c08904d545c625f862ca2df3c2c16882b113ed45b60d2819f11ad446e192911aa2d7052c4975169a12618c28b3c5cf06bd442e8858924a2cb458c55f84d711ad458e26884d5116145860558356a2bf1784329515d8a2e2c02601c6091805456e1928f96a2b3038c080515781e215828aac4550a99454e19a8fd0a2a306441aa514f8042005c083514d88c202ba8a5c6091e253f1e3008fc6a29312140124f359e6a18c28a3c615066a1942742cf0b1d0a3c3a8a2c599212a444e889878aa287397c8a0ce610ca144fe2cf862c9d4b16fc2cc8ea4a27b0bdc89dc18f01d2057289cc631226f1dcc87bc6e50e5e43da89ac0d708dd44be2ec835e8dcf1b9c72f4cdfa25e11dc2638cdea12b184484a5133869a0bda12bc23504ae08ca880c4c9220144c625d84d11549424e8498772a25f11dc822512d804a0b24895c4870bfd44a6289909ea24f0d9478a862e9fcb3f945ef4d3988ea34e2892cf5902893e5e3008f9688e315342388632a2471dec3be87530e2615342ed83648f0b1e1431851218662298a88fc5950b420f2288ec7330ef6412a88dc2a504dd42be25881a5215e3e8a88cc45f0ab934e63068d38a22f12d4743c2b11d0e373288ac5cb0ca1444e3ba8f0e9fd716fc7f55111830e02ba887ce4b1cbd443626284c7158d442e0d088a2a213393416a5107834a05a2882c0e30211440e26284c709622ad2880c4c5096222b287fc4bb117543f60c381c6a1f70a9c13750f986723bfc790cf210ca12d7e5af853f0a8a2d8287bce77091d2d7e5af85431739382605f8e089ea702d47a9409382fa024a02cc0bf00b11e0e05d87829fdf01347f746d781761b5a5f3c44d17cd43d60178082a093140c82450538c06414a879c0b9010143c606c8fe09fd30a2c7f4473788ea1cda7dec0df1f7913ae23c84ea9e5709f479550c38862430a85fc193217d43be0c98ff2a04f141c813505d83124172176c19505d93f2614b8fc8a1db0cd4735475781661d5a86ec2bb21b943ae32a900089df064c2774bcb851e2f2a874c06f00e23112873c44f21cb0a4c05750e38b3218ba870c2c105e9437e2d38bd0a1bb0c7c18a50db8bfa0be286cc2bb063e0c5a86bc44f040f066429b41d183a2081a599c043021129862cc8a6090a7214c42884cb10b5185e30b860d0c262cca2cdc59b0b3e2cb286acac70b322b1274fc4a51d3d434e34d81148acb031c2b250d1806e038409f8102a19f11f427b50cd8326042a865c0b9086a1dda864c5ff0712431e2b780249d471824751864ea18b0e1477d50c38706101a636c57f20d51e0e0bd813318da1e0a6b9c189019235ca860c03307ae0e6a85fc44709e214da85ec571081e16ca830c01720c20ae408050bb83a6085a85cc24b04cd42de020808aa16b12dc25e84c315e142ce01d83fd00d142c60e18e2d038142be397875b0a993a06740864ea15b1b1c0ff4ff389e2057279dc17501823b3a792cf251e763fca855c3650a9a1d4c38850a98a0610a2028c175017601426f3cde70d75170631282fc80a304cc2e08050a14f147c384869ea14b07340ff50a38c1a18c2850cf2f01053b6e13d8eda9ff318947fc4c518052314284fc7851e1d427609a8175035d426e30790999dd2397a810d0211e15425e3728e5ea12b16fc32750938dca0b52848c6090c9d423e20885b2a11b0cc47444ff182f63fc2845c39b0cce19d2844c61f20753bb61588eeca10f169c31d4baf97be04d45d7508582663322841c653191332243c65081866a39ac83fc35f20fb1c4c3c7507b8dca0b4283cce4b0eb941de31282faa0eb17e42fe81e4a0e70c8418b5071839a0a0c1004e0988ae3824393506f806a031c034506d83b20f2a835c44d079541a62b585ba85db0a541765067883e41961c384189eab06141428f54822f05ec06f8116a0c703240455061890a0e561ca85fea0bf026c1c380450049417609e8128840f09ec10344098a061024296505b990218ca82ccddb0ab9415e06b85609caf395c37e4fad863a3eb272bc74b09c905ae72b816aa0ab0c74325505388f6414631285fe9c5b19647164e499c921002827c625095d40662f085e3203141360c58fc4a09718243165049882210aa823c02501ea0702822c51309c5410e19a8360a08301ec03c8f62a07f16fc6b8503d8c3640ee32b8636a07302cc0148776a06f01d470a5035a06a109a368c1730da140d6053809b08dd402e053809b00f601d48055033837a0dfa818c45f0acd40be0338144a05b374c328502780f601d400e8011204d40ae2de8650a0531dcc3728f0aa04f10ac214845f075d40961d1846ea0470b44810c6ed0efa18c280fc3391bb1407623b848ea02701ec03b85012025406e23a84b7091d1cde30c810f096e128c39b848ea033123c80bc2d10dda1cd280ac07500f209aa809c47d09f5404603a807904d915e62bc85fea01f0c9c8074cd9834a3362807c1f504d9) (ReplayFast.packedGroup 6 0x2ba958ce8d1c9b39347854c81990218ba72cc477091e396474652af851a3f9a7d7cfaf24d54ab62898e6aa55701d403d842aa5533b0c0f48424a54f048c952d26f095d4a8e09182f8a4c3375c93052a182320be294fc12119fe17f470b51c78c46084c8e3529d8bf617cc17b529b8416079294cc2f905ee083c1aa458f8b1e17fa94bc50d0ac1220e1988882a52b06641aa5293823e05128d9c045020d2c0e8d98b03162d49b69368a9ca3fb0b0490b4b118c4a47f230bc61716214a4615c8fb6a2830cc48a08f02a51f148c7c3512b8c4244aa946c07700f20c6a326cd651af219346be527580f649d2945c537217e4a260cc831692ab0cd41988954a50f110429c5285865a267a8f7c5f523dd4a0e92286daa0a3120c82852819f2213e293fc287051a16d293ec28704a911a604e8468a4f70cac6ec5279831e04a2879c03121e549de0c780e9024d49d61c38024a4e702b412a40078226001c38f439387261062938c2f905ea06540945227813a489a898d13109f549be22583ca9c1b1854706526d94ce0cb451a526b86620d82934c40d08491a7634e82f29b2b35ac6c8864d1b293cee06f8f3a8cdf18243378e74a4a7188c6eb85fea3cf494c8f35267851216524f8c33113e1475e1c2925e99ab475c66a526585f2498e07685fea4c31894895496d92de131c4b6525f857a0afc0124dd78586375a4b9c973131a13144c0525b832e05128ffc0ab0795375e16280249b5336a445584d5154d36a626784c7115d350e3048dd69953350c6d4830119513a063048e808ebf34745f08d4d18c21d7c66451e794860ce450351dd9ad2151465f4b038a2e2c0a578d1e723ba47fc5784af38c4a121c16285fe95972b2c92d8af2a4bb04841794f3197be3cc460c4f218bfa0bd2183c3311e420c1a565cacb15fe1314595525b8996131c5615251a28e494432852599ad6352c1ae8cc6a3ef0cc418148d1865a2262463c8c711a2146c4645101a20247da92bc8d5119f143c467525594760ce44ff5253866a494619889f8a49f2a342898a92a49b039407385fe943f182450f524b858a0bd2924c18d0a71444e0c583549efb0cc47f54b118c162c42572d113212112de1a18f7c89672b9425b84cd0966233a572cae5118a130455644b7956e12dc45a5243824240ba555caab2486133425b8ab4a48f491c26584cf10c5491e4b684d710c922ee26584d7117525e64bc84b5099e219a4bcc97909862192922c6210b292aae57188c309822aaa921c8b309662332920c6551f6148fe156822ca47b027c04e8356a47701a41165239870a0f327ecc2351fb208ba91bca330c5948d632c8d86a46714348765231a4320b7a917c33506bd48b605d8054943f184c30a8a1ea45741f432852298e421c9274cc61b0caa3a627e7c6130a3611e47e7864ea44f028429d522588c6116c05746718a1a19c2911c8d709862c1a910c4bb09aa232a90fd18f243b12ec57050c78c4217fc39dc56d218d128e39d84a29a631dcc3b887471ba634c427249b7936e351c4da47858c121e12601cf0518061e2a90dc0670465301e25d8c06a43307c40fc8024a42f189474752158a26401c7868e6aa427394c7364f2584e63c92908c4cf096a23228fdd1fb0dc5483e34887410a3d483630984790a363f3c329520b8b4218d27fac4bd1fea370a463c5130a2e231a7d7cfaf05a11a8637286a0a29b11648a652098b4e18d2903c50f0a91481617d83d0a40712bc2258536a3ef47dc55284bd115547e68fc8ab1096e22ba900c0a10a71375e6eb8630a3ff134c5554c078c1a301a234c0ab08d147f624285fea3f7394c27251f98966133446451f78972134c45d51f58a2e425279bc31b1e6e0c5a8f9c32b1fd547c61438314a3df120c8e351ed88a214342a351eb899e44e2721ce430c61170609085c0a00f11dc80351e7a3ce47728f4c4c70996133c45751e7899213345604af395e6134455651e58562183c17251df8d5637d28eec8db116613144615131888e14e2881d1df220644c48ee51e39b7233ac2a18dbca3c3474c18a51dfa3c647848ef51e395be2bc425f8aa6a3c312d42658ab0a3bf2b042598b08a3bb2b8c25c8aaa94671824307860b1465476e18b831900f2474a8ecc07700f20c628ebc4d5097613444564cd599aa130c26b8ab099ab22bc25f88c88a6702842994cd199a236942a28cd499a3150429f8cd0a3ab334c6d185431b4d474e16382c90049474621580cd08dd473e15791cd8c12408a73bce7709c9472e28b84bb1912424283fd07f0ca147261a090e0a38f16548e2c44d0791470e8a3833520fd3a8e28b84bb1d4547062d1903ca37f168c60850c9804a0b1c8644edd8a023b728dec5171d253e9e30885bf0a2e3e9a8ddc1a50a914576289915ca3730cd478251b7833e1b9a8dac6230ade17fa8d9c51b0a262c228bdc2c122f6038c18d51b18582414a893c1a5224d46be28d8b06a35b17ec18a51ab9e2218c28d4c50108fa126c1c391a7808a0eb28d2c6210bfd468e160834b062934c674481471a6119ae335862ea343390c825518b8426462a8cfc1a50dcd46762638a28a2f70b0418d917b02b93dfe0ae8f7f0631466e28b864ea333187c17a4e7f865639fa8cbc62305f13c1e7838dcca02f405c80d51958b7a451a8c9c1bd0ac1464615882ce872b0e4c1ca518f896a)) (q (ReplayFast.packedGroup 6 0x4942574aef8c8a18fc57780aea6db12ac2258538972f07345afc27504012d765af8b5d0a8215145cb4bcf88422f3a9b5c21704594af605f92bca6d3191431f9367836a4d962958560a6c7191431f81b503321582640c60f19014d86300860312e54d7e57b910d16454d6e265935aa6bb2afc8868aa8a6b7134457653598076373a9abc6031b9d4d5626788b0a6a718043018af6a6a317ac2f7818d031212ba577c52920b1230657784d51181236626384cf11b14c762cc931ca69f180c9a6c59915e94d2e26788caa693180c55483bf15e94d1e322863f24af11940dd8566918f231c92b88dca68b188c17e53438ad616d29a0c1871ed54cfe9268024a67b180c17a82f9032a49948298128a6772f5499cd0cd09e93aee00a8eba811f00f40475337819e070a930d26100494abe22792aea513064c944439389060e4a99ac50309e90ad615a82d0835b150c0d64691809202f41398690a667144c8484e458c1a143c72244a38c26128c329533189fe0572997c47b19fd4cb62829327808a126a988c339056e0c0a987c0e301ce13da64fc17302f205dc64f52e185020812790c5f51e41422e0168383211642760598054a0af10fc1e746f79b8e0cb437b5043842608ba78fd07d208530fe82b855c975f00bc78f90f4975b0c8c1bf46df8056014a1fdc6bd0dbd06c605a83fb187e06c435ccbaf027204cc62f44dd89ba04e40998c5689bb2eb409a8bd2836302d426e835b0a7a06c435c868101093d6600f81009de700741d64de781be044a6c3d24d0201323e2e3824f0b6930fe0ce86590a0a159c97085609873078412a4bab83220c4403f48a989be057226ec6590a0a180c82a84dc912b09cc14f44dd8c06141432c932709ba02d41fd819d0ac2125c1ad853d112a0c8c97090cd088201140b2807d033a051408080e5176e4c44010888707a60f9c4548e23187d22a601480b51bce427244ac5050cb2180c325488797562efc0998c3c90f310f4235486382ee30e23cac3ed2189137699385050cb206742b08045016a0fec1ad853d0c0641548668d870f2a0fb426e479582ca04c408080e117563bca26ec4dd0cb2141405a83fb02ca06742b0860320aa43346c3932706b614f42468863265619e435e8717035e05c40bb8175261e136424e8c8d0a0a19642b08497008a180c3ca80f5028a3d6417582f1191e0e246c185fe8f2b1e54454889510f248946598347110d218e32c8505016a0fec0b2819d0ac2180c82a90cd176d137632c8505016a0fec0ce85610c0641548668d871c5a0d6c29e848d10c643340b2807d033a4c4409880b509ba1c5c33c8bb7265700a40294863808a059408080e11de6218c5d5c139026a2eaa779c0b5177e30f4014817502663bcc0d75329813a02ac2355327833a196495c4c37802630da992c2b706094c8e2e58e809f4b064c0ad4c8f814e404c29d43fb833a196428283fb01a6159a61bc02107592ff6011802105960e221fdc19d0cb21414991856107f601dc7d2831d21990fee2828659033a4c8c09883fb0ace04fc6478bfd0a0a19640ce932302620d6c29e8c3702e606bc35c868102ca021261bc19d0cb21414991813f02620fec61b4c8f884215921fdc19d02ea0d6c29e81af0d761adc76883fa97d7110423543fb8a0a19642b384970ac211041fd932506fe0dd418e81991ffe43347b48f7504e22fac20d846a97d7012c27d853b093a044c06f8c8f17d63262992c44107f60a8c23583a11ffe02bc2958efaa64737b42b353218c3e421a93cc6550acd3b960618ee4a3ab33448ea40e981d249e298fc0371c71041e01b8106a63b2c8457a84c716594c6e222838d07a1227628b8855913a069c0d28854913b22740d0891e928f251c54a88a7034224a24a3d31b128e067c46e531b834e069442e5319a0de08b298bc41117a94c56070812aa30f14948c384f4a6270c7425b90dd1eda0dda988cc19198e4c3e0b290cd19254c360908144a6170bd417c8235068e0aac6245309808e07ea983c6550c694c1630e863aa10317648404c038976300a981c0f300494c0615d85fea23b11d425a911d091d4bfe2fe85f7095d4bee97d886b098e219297ec981131a132443852fb89aa133c4bd52918c0a4a4297cc50908594bde237840b08554bd60d992f386920dd2978c323066d4bbe15290b8a5db105c27a52eb85220d62974c04724e94b9e32a8636a5cb138463f4e4f8c2a393c7354665870600cc3324ec583163b12345c0490d154b8e2c28c249ed3034c0cc8f68851f01e414780aea5c30fb404c41e384aa078c2d952df8a8205e436b436f86de0da432552dd819a10f420e808d002e1062867c501219d4b6e68d82e31ad54b662868548a5af183481052d58ad631ba628c0b318a14b4e84b87889cc3398478552d1a1da4b3e83e926aa59b1dec3a985db0a994216630908517c14b2e20185b29e53052c79452c985660c12963c4d520454b1605d81a91de73bcc02952c38a12126a8d5c4c723554b062fd85f305f119b6336862c98b70c8462d52bf98de092c8d651198a0e446285cc321217143d605b90f4a1e30fcc878528f89fe4a3a82ec0e120b93f6e0118fda9d63033475846e180961b827d2c6591f494af61ec802d00a53fc60378ff0a57700e473952b98a0a159a95bc03700d13e661938f98a56b0c9c32552b380c2) (q (ReplayFast.packedGroup 6 0x22ae45584bf117522ae45584c3099e2a92455c8ab096a22b245ed10123f22a9c45e84c115bd3b1e0388ec6a3bb47746b551df8aba477c2b046a1821e1a82a41c25303c952066588c4d02662f22a3fc22d28fb0a5410b547b864651e2903c14b033e0cb47468c7d26493e167468f85240d51e616f85f71cb53a4e2898e92a8ef11ec24d9475808a3792a39c34128e30b046ac546f8372517a815c4831a09177e2b485df205616d2a36d3fb0bf24c5aa35c4d51ce951a63c78652a8cf134473a5465a7ea1652a31c4bb214551861988f04a6ab4d54554545f85560dfaa2ec0430465516e23a860d0cd9516609981351751515e0ba81aaa8ab11f4208933aa8a7195c19183789fab413c0918fd4a8a33a24748c7890df21d1c748544f82b605840c984f4880b10e4202544d85f60f22a25c015003e040a5c0c09f170151260228f4ea88f01047a754458cb24152a21c0cf20995106196833914e150fe21e84189f9710dc7e5543d9d86129c2b585fea877082c90b514981ce45229e7d3cf05e53a560dc8e94a873083c1a3925ca86f14a421f8518a86b048431282131d1e377c17c925d0be217ec1a483c52406494c0de805d02894ce699c8f8ea8670324046c03d01191a8609d86a11cbd50c617d83cca85f181492f85fe9d1f18841098e8f24ba04848fe85fd0be217ec2578ed5089606641e280af24a60a2c02e942d808608b2833c5b904da1124833542b96062caa86ac59b21a950a603394278b4a08daa12c5eb1c59508e0118255052642f2a10c24b064209b2a0fc19f190144ce08e82c122655076320842ca837010c97854198572356282dc19f20b54d9e321864926cd505e15c9216860335bc69b8301192d50563048b1ca8270c9c0fa83369e130c8c15c92f11e120dda85ac1bb0a312b8e01080170201236685a8ae3099e135456f48c191b223027fac50f1fe92b8e85a8ae31611504622f81c895c742d42648ae2a4230c741bc50ff8c920de2461d0ff11b6230c25888cc82c74844a0686251c2e12bc16082c50326058a908d21105ee188c98d521185820b140b050ffa1fe484445e50ff898e43faa07ce2b0a7150362fa85fd05ed502e2b585a8a333195c844919904420dda9e1c6b9278550267458492a80f140c95ac60525695016173849f1cd519be19c82b7021e130c3375403833214e2a00c24b0b714ffe82483a127fb00942b9825327f710442dc53f98c821094770842aa7ef061c46853f58bf617cc17a53f38866061438f48d181c60572441c88311a20cd419c8892a7e3172422485b8a7df102c5d353ed870a0092290c5430a4138ce01683d91c6513b6276815c847b00ac02a86730d9e08f2361c6c30cf51b16057801d0795080e101802b0d894fae2bf85a89b530e146d453e988d6141c2374ef981b23be275cceb9022507fe17181fe8b1f162c2c985fe8b1316242c753e78cfa1cac3b353e587e63bea9f1c43108ad3be61468ef8a7c302ec09c8052a7bf005c03453dd8e3e3d9a9edc69f27b31cac22b4eb99d723d129ebc0bf0d154f562c893d3889a0f429e8c195025d10161c18404a79f087c1ba537d852e4df2931c0eb24c51b1636280548e4715ac92940078e4e1c8c7688006a79b034405753cb80e209f434753c985f637a27ddc3891f7547a60cb81289e7b00ac7194009801207fa719c0bf00a9081671982049acf12ac7da457d9ace4b220a6c1171e7a05322bcc57d0af136a61f78c6c95e32bc46d491e909ae134445e53c785be010c08153c5929a2be45328e591639448626784d515d925ae8908a9892cb2a041988a4e92bf28c454d832d14c925764ab8a05067228fa4abc335066227da4aac95512ae257c19c896a92ab25544ae832d12c9234644188d1114d42ee85d82369107220c44853c3998e2f0409b8c40a4db479c93652fd9b9a28c2501ca03067228f2718c3211c614bee97d92fca783375c70b53bf824a413a9dec133022919967128664a777062409446e180e21b82771c6971dc63caa801c0b320054ee601e8108a76f011408453b580824d5a9d9c15721b138c6718819106294ec60da8518910b06d42b04883910622129d7c5ff061a16e24fac331066a27d29d6c537250202ba9d5c0ef02b5294e06992b693e30cd44f84a1b9436294c1968a84a75305947a953a7834a3a32415c47b234920861098234903f207c25a84c71055207e40f84bb10414e7e23a84b5091d2106820939f0b322102807c07500f2403a78fcf1f21d94e9603d807508514e7e9cf8844a503029c051807b00ee4a029cfc0a7003a165c9cf930507a14e8e03a80790c8609b2370c27d0dc14e8630d9086a73f186c2cb863aa73b0c74946506980f601e4834539b997e04cc62c4faf85663eba9ccc61f0c754e5e160928ca72b01e403b82c11c614e4e052809b05594e4603d80790b714e3e0b281aa984f0c94613538d80f201dc19083189cdf01e403b831f1cdd3e96010848917aa3e9427a538b8642096c145831b032202ba8edc32123b6091c8f051db804a05648ed538984960c8485c938784da4e16065808ca7070cc4915926aa703191431f85669e5f3cbc3ab537f8a1a34129bec44d1f014dee30293798b32279a9bbc18b1c2d4dd67b28594840707341015373889e16ca774c60f1dd2464243cc41d019a21e29b8c24b1f594dbe2f585ef0a5e) (ReplayFast.packedGroup 6 0x1924321852b02be0cbc2b381490eee1f5c46a814b0fea041442ec47b1f111fd66f68bcf177e3014022810101ba038461e86978ec21a5c34087568faf067c547814b020a11ec7c4928b1bda040407088868eef0cbc66341498c92190c1978567298a0c84295815f029a0c9c1928a45113229640cf8c7b0292041423d8f89251637ac6f68bcf020233745e28c0901ca02cc01487830ff21fd4526877704e248923c1c647087233b436a8df289bb10c43bb432f829a531419086430c8e19241928327065e14ac85880c909ba0c84532463582d21ac43568e4b1ca639da26ec52b17020d542aa819d02be14a426e92b1151d13760ce84dd25622baca04839703922b5226ec19d08f63e2494581011c76039426e8c9d029632e458f861d260e53842ff44dd88f63e24159832d2562289c31282fd25c618d458f941520450cbe0a694c5093a0c9c19083250c92191c26e850d0a5614a40af89c513c21f5c44089b30faa067c72c814b13ae31ec9458b810aaa42c40808e3b1fce0d5465280b101ba481c7468c3d191632743568277065e394c778843109cd13760a694c5064e0c8419286490c8653742b08299033a06240c592ff1c2627144f089b31cb2052c4eb8c9d20a64a120a6c32706420c940a688f911e223cc26e90eb11ed1376324864329bd0a6661f8f72829b0c84321894d29ca14340a6832b05321e148008916853353944a6850d053252fc321900112950a66324864329ca14ac1928321298a053476a81c10ace0d5414c8ccf124211ec7c48deb0b6d053619094c529ca14ac0af85290a1a190c3238649064a0c9c4a6885d0a7a24542b3810508f63e249458ded0202006407080e5029a3c2c37186ed0dca374c777877d0e1a39d426e89270c3a4c1ca70924c89bb0cc48768edb24d62fa43c18c66829b127448484dd19a631ec0a68c4689bb13745f4813318cd13761ae833509ba23ec7bd862505120bf248ac32129ca0c94193894d020a14a423d8f892516040471d80e508f6067428686470c8612a42ff94e10c6a539c484891722a63a042df88fb29922452a73c2b31f5e473449354e58c86191c32483270aba30fc2b090b129c706246fa810492432484745891c829b0cd40a654e18af630926fac47b1bea3e2242ec84d10ba43ac427885b29bf521ca5f9297833a4a5a65cc3610e1a1c3c372877519713a2e745901ca297248448e89272296213aa6ec6490c8e190c61f8561030e42c2942d2851365536e4d08eff132d536672594d4a9af07742e054d59e16270aa69c32d26495346198832d120d339e48d84c5124532f60d2926a997732f465d85d319cd32f62ee85d1197935c62fd92989a8b35a46a285d51ae13e1e2418f8684b309646fc85b6a99f0acc8e654cd834a4e0aa65c9e311ea06944df54c98c8e163c17e5487a90e39d2a58d4b121d924460d3819f12213e1e7c384f486c706941b1854aa98f022408054c586425314241864926761044a6252b3a56608b2a62c3210c92190c8ab8321149653141928a7912662b747d781a515ad531619389cea9870a0413e8d0a9f0f120c7c3855f0ed55306730908ca97f0cc43c2495f834a3eba4aec95d12bd455e947852322ad3b6e19892c88d3726b45278a5b2312298a181d3250606379c34d8edaa7a303ac9e851438672450aa27d44f09f552f60778160a9770ce47824a35867239aa510c60f0c12288230cca1f0c3228d2a5ccb03163d524607a80fb00494e3e0b9938ea8d71414a4853bd834e51aa0ffc28103fd466e0ba93bc9f4b184c8cd482b8c0620aa206c40d1f49225605b88948d2301c4348548b817a3d128c3c4ff230d47be2fc91ee9e7b0f9479e54318bda50c2880c0d92201509632c948aa16b119485a53538a0e50929a7c0d917fd4c7e09f931e991f15bc647532da69e4d4a995c0b326554276014909c9d8b0a2c76246178c52185a64dc50119354a2e23d932c979f03345e74fdb803a3f6a830c62520c149a6223928aa4cb0b14932511f8c36447a8f7c48923dd016609c80589557140c93446178c12185a455c8ab155546d62839030957b0b0c8da4aaf955e2af428b8ab8a18b1b6c8628428a1cb16cc2dc844d21c942ee85d82349dbf0fb476f4e73808639ca9c7c0b5271d52de1448fe6a0ef040408280451db9379e0bd8de6822306cc1ba40099da23bd400481108d27012c0c08692861b01e40ea80e10086009461d8195061a3af483b8128808301041c3841f075952d603b818f1bb513b60c980e309d90d9e1b3836d0c95436e2fa90daa86317cc2fd9430a8f7195ca3d434f869e449275bc3851d6d51ae9358f1528d542ae0d290aaa107145c84154b38de60b92a58cfa1237552be30e9086a34317348d054ad86723a928b9c31322e6474a788cf11214552ae2d28400a9531974200503d8b4240f2a07c18d281d529e0d28f1ea94b1414a3b54a38b4e18f2a50c61306623c8c83e8652a93f0e7c24d549d8b7e3762a4dc19f24d5526610982f2a92f141c64254958c36396aa49c5050ab90d8e2ed8362a9234cbc23d948fa3be3e22a46c2970469522e2829192a913067c6e894879e2a49aaa42c14b066251429cdd47d1b8a0c524a7cb1f0296253a8fcd39b17ad4406221846e95bf1b1c34090f4954f1a740934aa588224cec2458103008a00f482448bb8b7216cc456c2930b91))))) (q (q (q (ReplayFast.packedGroup 6 0x132c48d47f9816e0c943fc888709962a62443c32514dd1fe6192845f14f10b4e3219001064a0c8405b811712d228ec2658a3708be28e20a4d4c5064214341938325029243ac16947f5a3f63c2a36ac14b08ee221a169c321064e0c9436a89250fea280416989fe8feb0ce43fa8a830fae29f23fac61506720b4c4dd92d30ca51b561938321064a27bc3fa86e31ba6053473542d388ee052c27287490e9a392c35a86ff29b6311496482b302da09f469282d2829328244948a45138a2a3c5428477029613948878748822f1434a62832706420c9432486430ace067436a8643064a045c05b86490ace0674a62814921d61fe2443ce5726491fe64b48927151a281c0a5816918fa3bfa3fac9ef1cbe26823f9c5d71ad105261928609298a1fcc4928325064e14340a681488fe70c9c190832513de268451d82b109963b9c51b83bf0b3229020a4c14913761f5e0a594508dab24a452289c5151e052c31a46d381120e94a0845c18b7216dc2fd82970b8105267858e850dc6374c2e59090822f14ac32486430ace14a40dd8268816f1b4c08b93670c86192405b855d0ace14a40dd8149064a0c84a62815f0daa09a23c1d40d052a436a36ac12103764a2c42e83850d9a0d54057925d00f221049718ca88da7045c0a481210c8640043128649016e159c0dd855d0a524d9c1938321064a09a4945885d070a1b341aa80af05ee1f0c3f991cf0ff11b360528dd70da909a61928321064e1b347628355199e0a5490b82c527722ccc13446cd82420c9c323929d24ba2bcc147810927722ccc00894b704d113762ed85cd1ac1052608b80b706425314193832521d6190c9b383510c92159c0ce855d0a1a057c0a484dd13de2684743896889bb13744fd89f90c123a042e78f3489bb3c7c4d98e8714cd05260ce814909ba0cb47e88c9d25a2253a26ec14909ba289c483814b19251376a5f8331120a28940a58c9c829305245048a07299e265a0a4cc931ad6052419c814b151d0536190832512b902de19094c5022e4d9c0af8c930c86045c324814d0ac202dc09086aa84cb43546c940b7816e045c3218649029a221461f84dd026214f4a62849d064e384c1fd8265054210fc05786658022006408442659aba355c1328c56816f045c3218649029a22142b08c3f028e14f4a628321064a02dc3668e130cca10fc1fd904d06aa0a5400746cd82420d42332cc5f093a04c40bd8de70d3e1c243328d9084cb05fc3fa40b7822e1924321814d0ac204c429e94c5093a0c9405b92dd04be0994366817d0f061f5c44386d31a821fd462948879a12312c3fac4e1086e429c6f346d3826212740e78f2b0da63b446f38c5e8faf34f46838c6b039e3b8c6f34783893a05046c0827702fa2f7c02480bd1b221dde03784e1086e483a366cda71b4234ec0bf84e1086e147c3a887411da21a446f38be91c32319a05bc0b71ad5199627084370a3d02de08b86430c9205342b08131093a306405b929f0cca1b343558c5e8d9b09dc7f884371b21199636686651b011d5e0f781f70049199608b8643029a531432384ad0cca17ec6fb9119287919963218649110a30fc33246cd8c86045c324814d110a30fca628e130ccb36041fdc6431da60e346fb9119048a16d42e381e8829b053460c811709ba155466385290a5614f4a62832706420c9403a92dd04be09941318bcf019a1b3401a80af277209c40b98131093a008406e811b01ca1b541a892590182315c02586648183030414f83fb035d1b360a2811b277119960378d2f19e6355c6aa8c57039e19946f34149a9a20524494414d8aaa137408b853d02621274366814c8dab189476593c08d9b0c9c098811b198e05940b98f53004e042226ec11702620c84321946b10ba43342aa8bcf09ba04fc6498cc71832059479844dd8c8651ac8668c9310ba2f3c26e8c188d2f02941aa44dd8c8651ac2aa81310a7a12740a6cc5f1bce3b4435d938f198d052619c88fc822f531424e832706420c9432486470c860cbc945885d02022b8c00f801901ba038407280e3022e30f40a48ded179e1e0c5df8c050d2e31ea0a4c04b10ba4a2c23d855d0ace329429585291702411c5ed83551fce02c40678c05193a322c5df8277030200a426e8ca320ca351c8658cab0daa0f2a08bc32f064e4a2c08080e501c221740a694c50c92190c3bb87830aba14a408b8c250af620aa08bc325064e53140a6832f0eee2e04321864902924a2c08080e10f061574294852b17b60c841aa801f15c6006482380cf1fce039442e847b0a7a045c3fa87d720ca351c1e585c38ad620aa08bc0b1093a100c08b8ed90b9216b44154117822e30b461885dd1825045e08b80970d9a221c3ab86890e56115c1f285c31b7d221e6d182771ab51f5e6ab8db50baa36ba08bc8870fae10c408b488782fa05ec633411798e22fdc6dd817b0872045a3fac6470daa17223ebc11717ee2f4c2ee8bfa822f01bc02480290d1e13747688c711b46356c08b83351d5d1e0e6f88df48eef4a2c08080e501c2037400c885d08f6127432486470c8615842b3852b1bd637b45e78df30daa3adc91282710eee311c66e8bc51812012c0bd878320711dde037816502e630046148c331752516421c80bb1d9d0cbe193810482930c9c19286490c8605242ae856129c60a620a4c14d298a12741938321064a) (ReplayFast.packedGroup 6 0x1f5a2cecdd7004a15cc829447180223bca181c3310ea90b9e1908327016e26ac47889a3034a1154172c59f08e109fe75a89b284b302dc31483270d350536196860f0e1a1dcc1af85d90c5d05064e9851313a1045e2248418816f053408b8259065a0adc3218649064202dc0a090eb298a127419382e505ce0b4437186e51ba61bbc777870d1b8e4c94874894f0c2a3ebc92890ed1c1a3c8c21d827f026a3cea173c9ed13be23dc0a58eff0dfa1bfc359878f0b3a4a5c87642e5829a045c12c832d056e53143218649016e43ac24e83270c1e1b9c3fa83030ff20b9c0ce926b27061c3c37982e5077e15dc4f342e78c1e0cb415b849d0ac21434846870b1c9e04d42cc82e68ff30cb447c89e102964c9437c870d225d1fd6307832d190218bc0ce87730ee2158437c8dd30a1a4c9484688f902962782181c49d016e045c0a682590dce0c9c2cf89ca85cf0adc3c4878b0df21bcc172830305cd1b9e307832d056e32cc1688ee70dc61b943778eef0e1a47941b081350b320c0a12cc14d0642190c324814121d6045c19386e704b2299423d885d23be143419a8e890f121b948b789ac84b3045c0a686430c920c8419390eb064a050437394c512ba04149b387f50a1a157461f8561033a1aac6408e13108209623fac32114ca0c9c32186490642045c875832502820534373895d09cf427c2e584e68dcf299c4d886e71cbe067437185611ba648ca273d08115c9053608b832702820c8419294c521d6139c4fc86430c9227ec304814d0ac206743fa87f9222a1d523fcd4c5064205041928327022e43ac273895713f51fd63c789571a45053608b832702820c8419294c521d6139c4fc89fb0a1a053484f8e890fcf1e3c389912e89cf190c32484e706621fd428687f929822414512814b0fce3b6a3fcc99911de1f5c4ce47f58c8619242b0819d06623ebc4cc88ef133a052c74686090d5a374c7298eef0ca20c1470f85bd0bce08e427487e3880616da273ca27120e267c3f1814b05663c2c37186eb1ca63bbc3598305188a05a411c819d033e1584441850d09ca139c23b84031436284c945885d01ea16e41d08d828fcf1bf437f874b0f1e457c272476f8a564efa3aac3611e2a3c3a385c3311f5e0d84386870b0d5e374c744859d93be3a3447b43fb8c8640021c5c23926850cbe082928b020105067ff814084d3008400b81088283192432181410a5604942b092ff26ed05060a08625064e0c84192826925162b8c0808dd701c24a62134c32f02830c9c190832526ce04841fd814107160b1497f859d0a5209a22ced30d006e04221fdc6490c8606ec2b380d326190e2e6ac9217052a0d520a0c1210c4a4a2c42e8d710b81045e1928321022e05041c5859d0c861924a6290eb10ba4a2c1fd82d10dc61bb4777877d0ede1f9c4938a8d101a1d523f3c2d10dda1df437586b30dc6394c7878929151e3a340a5819d0ac2143427285e11dcd1dbe5228f0f12d1167615782b10566414c4f743fb864a0c8451f8841064a0c84a62811721d605041c5885d25163c2c3718eef07f616745468755953a052c96491e70b83414c1c28dd68b3b045c1928321298a02dc0a083fb1e161b8c777859d1a8e29e22cec84114de135c2ce88a315162a5ca1a814b12ba4b221fdc32512490e2e0a08325064243ac1c588410fce20347428810871715cc2b581170be621741c581410c8619241928321298a43ac945847b004a03842578df324de159c6a3819d1c6a28fc1598f0b0dd60fec3598e8d12490fee5468149a82a3b9a0a0c327064a26fa08bd0eb064a050408b86490c8615745428321298a29f419389b9123a05245358a831476052c2cf83fb24aa1dbc4ff43fb864a050408b86430c9202dc2ae8c3f298a05245358a830ffa135c44d93670242384c12cc3fb21c9052622f8a7282830c9c08290eb064a0c8419394c5016e045c0a486490c8615840ce8141110e09644b492b1138509662658a37256226d20a0d4c5022e19243218561223217040a083bf04b118d62e38ba684b3190c324855d0ac2117461f94c50b8237dc7ff8f81048a09642db937d1e85170632186490aba117470983bf05a737dc45d41498c8643ac54684cb14da446453a4117816e53141938321064a190c28681170292227c53e84cf099a2a349048a6c8293190c0a48a3b1372247444d814b21d62a0c26b863514d606748da8a728293190c0a4884f125213348a5920912350526321814905a6224c26784cd12d20c269048a3685a711dc0a584e50e921d2c725878d05a653542678f0b10ed0b4e7858877099a26d490590951381052623b8a45138a052c3fa4117816e0c943218117200205245428a9d099629c422f8a7a82930c9405b86432002045ca628149151a29f42658a6d08be29d20a4c2d30c86400428683250eaa179c23b8a83123a052ca28832b0ff2139c20183250ffa190c0a4900115060b4c29581170a1a170418486ff0f1e42442de85b70b662e9c12283911bb607a22e0c4030a5208e42db85c11db11fe619383251372190c8008a8305a6045ca62850d0e9a1d2c37f878d188a424411c85bd268616dc6f992dd1bee5044761475585a60c9c32190010a1a0c943fc8a831372247430482b3029613943a4874d0e961d5437f878d0ad2311484882390b7a16d23fcc64320021fe408b4887924e)) (q (ReplayFast.packedGroup 6 0x423c2fc8d048b9b3a042e68e42921b094c18d490b88fa1e1a484c55f23923ed2483cc3b0b6924162d985b9052630e2480c2c51ab117462e885dd1ac123fe6af8db90baa36fa47dc95d16f923e603b9110842b2c6c2898b2283bf0fc41c2821511f237141e58ec31b6602b410b81df0b7523e647c83f100760e141d788fb014e0834a4848fb870a0ebc2c9859126ae0f2423d80f503ba41a401248f987e200ec9ab838500d2026c0508e290796162c10687a091ef02dc137421587e200ec10a806900760fc41058385042641b491c848724de33fa10ac38507e200ec9ab809b0142375c1e583c9042a162c46c48f582964832479c0a31cde0d52478c60d144123be21884571e3a020a46ccb1124c1230e46c88c291ab17fc245c48b09120092370c1810dc115762b3818d0ab9227e31a88ba913350042248c6e81b706ec06d4893841608b2443c573049216d2431c1371d7105f60be817b02ea060463b417d90c605cc0be8c4290c7218c61a48819b8a16d243ec321049609aa43dc18105c6434c0ff487780f2439a43ac06f1a21214624f8de6909f064418793aa909b0274055846e902346bc592480d8a26143c55b480b8ae215cca4847fd9c8e47b468247f98c063e4a3e3cdcd1baa451a3e1d26f1c251e9626584c712dd1e8601b933e8ec7120c257475da1aa16a46c9473580ce16a2388cdbb0ba6356a385caff09922caa377c68301051b9e1a88d688c7352f4281840d24bd178606c846e8b83127466a8ac1097a22ca28ad17d1fd5144666a88cd156a134c58444c58bee17ec2ca4491885242dc21243fb83ce3c0a184c2490ae64a6a13ec411174d068e240810082831204a6340b787f605044a580b7028253141fd81a30e220c8413e8a5d162e052c78586e30dd63bbc35985c084fb09f40d18141298a0fec38881a50bc21b9a13ec32107f6050453141a38e22050405b94c506420c943248643034628f454489231526052c31c8a7f1e1611dc37186eb1ca61acc3998bf302da1244201807d072e10ac53b41a3a98a0c94545832502822a640d186430c720c9454041a3816e0c9438883210c86068c262827d0c3a18dc18484e50b4e339a272c14b25623c2c2a092130dc509f60a080b7298a0c9c1928969124e052c3858e6d29b21d220d1c71102820c940d183fb12d2052c49341a38c86400423b8969124e202c377901d25923114396873504fa394c35a86ed09ca05a478185110a2a068c0e78ec68e630684398471187f61c42398c4c91cb11c46193814113d11c2e9278a9c8ddf1bec37e87310d661d2c80e81690a8239b2373cfaf163d178672693a68b833b6c8838b2a84ff11ec55e859c84b311ec24d85c1265d050613f814104b20acc05b94c51e161b8c7298eef0dde1b9c3858e851dce1784305941502963114274823908063d8c594470b8b3e09fa373cf0b0dda1df437346ef816e250c0a082591e161bb43be827f0dcf13442cf863284ff050412c94c5093a0c9c324864704fe1c4478586eb0ea61b9c3ae87630dde08ec6a383a708f624043d9870b0202216400f84d5034e4b647ea46ef88f63c2c372870d0f4a23fc3d08e690dde21423d0c33112611d8e78586e50e1a1bac3598cbd274e2c723aec14104b21c4478586eb0d6609fca628763274e1d723b1c14104fe462449d46e79e161bb43be86e71b991d768c48f0b0dca1c3449b8cbd15d51c4613f8141064a46245378a811a8e0c9453c46efa65e167424d8385157a49ba13fc14104b202dca6283251522250c58a814b1e161b8c7778edb1649096619080b714b60c8413f82588b830e14937427f864a0c8413f8a3e8b3b11eca48854b870a126a13fd4c5064202dc0a086490c8e09fc2a584d11216351c486454b921e1e8423d854b1222213407a80fb093617043b986e505a20abc15888fb0c4a0e242ce45c19cea24622a5c54b2046182448c454b8bc618c43bd87531d6a246213fc141034a09fc2a5836586ca3cd438685e320f5152e2ec81a5259a18ca13fc32109a209fc52342e793e2292213fcd471495050605b94c5064e0c8419286490c8e1bbc1738141135626844d4827f134e11ec24d854b09a2268c6a389a48a9706942e083611fa21c444ca87530a964cba2e0c7c3065617044ca83351365152e28691ba84ff06942638cc304fd050605b832713c6531419389dd05ce1bbc05b94c5064e0c940a58141034a152c3ae89b9098e407472a8e6c8ebb0c9419380b70dde0b9ca6281410a9606943e386490c8e11ec24d875d065617044cb83391389170607d847b0c4a17041c285fb29ae52423aec325064e1bbc3eb89c48a9706943ae41419d1a1ac435a86b30e621d8c38887f5028226e42a5875d8a2627122a5c54909a226da0a0ccbd06c20d9419681410a1a152a0a0c141265e267a2a5c5db0a950b9e37780b7298a0c9c192832105ce21d443d887d10ee052c88386b30e2232f444042e7864e0c9405b94c506421fe44d589a11352244426a82e70eba09fa173c321016e0c9c3fc89ab09aa0c944d087750c620b9c30583bf135d1fe637780b7298a0c9c19287f9137a276c0cf8e8d0d661c4493589e48ff31bbca628327064a1fe44dd93bd13c11fe60d084d51d1a1ac435a87750ec632b431947f5898e4072385c0fb073e1704a488dd703be485a377c32711e905064eb83310282) (q (ReplayFast.packedGroup 6 0xa8c15585c514e629d61a480ae94e721042cb823505e60aac08e80ae94e33a540574913841607c411943538c52165c1a990d50b32084c311856b0b2a16f4315859f148e2b24497860914e22acca668a6f12e2165c1e2884128260a944e59043231207dc0f7934924c118ae2cf8abe86a718ac48983530b2e188c2b582130b2a16f41df8993130a29c628b84bb1d01244e315898a8d374864978462b8d3629c431594130b3218a4420859712262cbc4f38a61054a182415992c711be019c11b81f703de372c4d7c6f51c69244e30188410b2e188c2b58213077229d2315c69b14e21664315894914ee244a315c629135e165c311856b042616542de83bf0c5628fc5328a55034a145c48a462b8bae176453990ab034a12ec3159383161d29c634d86031082165c4a18a5b164a1664590941304260ee4311856b13c616542de83bf160e29c45488a75854a410c932875694e318248a0948903ce486c46b469b90821a6c5388a7506a629ec4be8a7da312254a53dd2f10c0a188c2b583b9249a486253ac98b14e31a6c3148a710b32504c53682a51082165c311856b04260ee482188210eae019c1df926511862e12538c59714b62bb459285990c122c84a0982a50426278c11a830500ce235a34dc69b13160d4c1df85d712fa23ac4b390af13091a6e3148a7128261a6c2cc8a6d14ea29de4a68925077e0cc4601893e94db29b457a4a7594e2165c311856b042616542de83bf0bae1764539921f215529ce54d91cb150d29c6576859916420efc69c8b06935f38d42848d4728aa166454b894916322c2c0d289ae83e70c9c15c81f305bd29b68c489e694d70c8495f4a67857638f40f881f90c0a29762b58a59a2924692526c1bf28bd29260718102948b103c9fc4a3b89ba3622507ca0f147605344b890d5102a0c741528a9f049642e496a856b0b720aa40fb85c5081e290625b91e0941f053451d8a4112e2272c50787730dca282c15882cf03ce4bba520cac9141e05344b887711ba6092c52090dd23e62b12520c24b25aa16f493d90dc947705345058ac9147629bc51ec5d90b96470a51dca6f066a37642de85bf14732b1496a89708cd737642e7866a946f0ce4956851302963a42513c9f910b9281e0c58ea70385280623d8505291d27e60b481b102d927be0de83748faf148c3b1466f955e144c28d8ab0860b133c810414d829a2b1a15bc3391ba63bbc735850d264a051c867414d948e282c5648339060a0adc497814d0fae2aec23e85010cde2afc6018ab3153e104499c466f8a0211f432c915713de5094866866f09f51f5e19c86030fae144c55f897113431414716414d925e0c144e58a0b1592291c15b8a6f236e22c40a6847d0a0203d4a27866f882246a20a6ca211dfe1be40a6438b87163cb2182c2b713f203f45058a4713422b2419c892f116219bc559847b060a28047c485050cb2455c8ef8abb0a1a1f5a182c339060927e615b8a6f140e03f44d28a9f1d2e27e2503c0fd140d26865058a47056e03f456488b1067219bc787909f15661dcc2868a9f08f61be46828a26856f2b1c52382b71341269e32c903293432b243048a0b1396450c2e58e84856f2b1c15b89a7148e2b2430489a093574a3c291855f0ec526865648a0b067226843c49114934f2aa415b89ab096a0adc4d38ab309fe148c11f84171f0d26ae5238ac920961dcc4d0c6f914163bfc9888147047251b454f42e78cb2148c8c942b7958e0b9c15b8597148e2b245058aa906722aec5109215157e19644d08970856f0b9c15b8a471592282c19c8aa9157624bc4d384cf0fae1964458850d037a26ac2b042b79416291c564904b06720ada513ca212649289628392b485cf291c173835112e23e64a5e8c8d144345ac55d43058b96350a15bcabb056e0c12507c62f1e1e183c50749fd8b8a171c05742e785ce27f41739441146d27c62e28445174d0b9e173832d13e2283a509c6db174d27be4eb89ee935f12ec4d7416b82d613a2350c1a1097a1a824fcca0113f1282623d90c6940f291c49788b11576481c5054a01958e458c55f49f9925e27e455f85d90bae42aa4ffd30f20ed26964eb89a493f7176479a49a5948e2b1c537892f156622c46e8819f13de1df4389836112e20cb44d249f9958e29bc4978abf0c66069489149ef958e2acc96b89ca93db0a844f2c2a7015d27865eb90031829277e04f8dfe93b7062409649d7958e22c42618ab293a72ff41d649d18b522716119822f01a201a24e1c28d2919270611793cd046526f62fe944c9377022c21349b985563de24dbc1bf0acd26d607482f693670aec7cc49b18d9231ba4d7c50f1e2126ae2838a9e80ff01fc27c49a98c0a0ae4a2649a7a21a2afa4d2d4131415268e0cf92b093430c8c15281f513410c163b986f922d60c124d0c2371c4e0dfa4cfc24b235a50024ced3ff07524122188c99906224c5a4ccc41127f616dc2b58f4a932f34142fc850308224fec5d584f8932b122c976802492df0eb498b815927f925a607992308b83071c89245118b8214424abc075277200946e5894f87424b0a49bd433039f0404708810482bf0c440af4081805e073c0408f1b1e5524c607081289253498c09449238646248632c81bd06f124762839234923712ec722491981be137c0a749178562405a48ac4bb1e21244696d8c5e921f) (ReplayFast.packedGroup 6 0x36425d4d31b084d2cae31292a688d311a473e4b1f807e09aa58bc0a10156071a55acab526962b823f3c7e71db92c46544849091af235c26388be95ff13fc3254aeb80fa09aa572c95312fa2b568c4898a9023204458a4ac1a0ba0bca0f1c1e30b6d2ac623e8501289e038c27d4aa992620be254ec5f909e92a2604e920094e7180c23e85fe94db4c9c0124a618c06372c9294a21a43a2bb24fdc34b069a02ba4fcc2f505f20d2c62449d7816e09b24dbc0171fb5197607f865c935f14244d2849b074252424d2c47f2921252629c819309f524fe2129447085124ee55984b51551244e6248144921311f454748df887e513244bcddb136e02ba351c0e302c118ae1608341227a463209dc3bb015d046609d862911be435408c862b0b32225c08241198b32237c08c813b0c5243540908067261a2cbc0de8a970c4a1f5c9fb819d1212279c9bd82b905f61a8a484c5991f5e29844c782c11aa5237e2cf813b0c4a046442088df12122b241098609078a244c5378a7d1512291c4e5902126aa4a2c6eb92a30201244e2cb813b1212084c1e281190b3e237c4588ac9122621040cf893b08f64a2c42e876f1bae0eb474b88d1127e272c07b9219138924fe7d789711aa6291a49dc59f159218249aa89fa922716644a4859f125e24261df813a91bf189409087d7108250d2351c59700ce244c07c88412605197607b80248277166409d8b2f0b3204ec58589490c52435408c86a30cba237c261890914da2c62484c5990cba13fc484923513cd24262cc8b0b11be130c32c860d108240848118a61055e0d048c6831d02ae0564074837906ee1a74a0681bf230e3d9232ec8410b2e06f40338145023a24246ed8ce30a321e441da865c92130d1c15189ee8d4718342cc8a970d46237c261819f13f51a8e2cc8a970c52435408c86a31632146ca428a611a722bd448485f5135d242603388410b2e44cc484820f0416376c3f38ce2921308d4870829b06560d7c83e8e88912f504c4c746a38c5243542cc8d3915ea3d3471a44a3837e0c1615583748277188c2cf8119108204ec251893f15662c3c1098a7d077224ec3048a551512232c4ec83051e162b8437586a30d662c040a589f902da2b4403e94108a4f0d0490844c589fe159c2b085271bb5128e306813b0c46167c08c86291082165c1098a7d134a13145648a4713ae40844e582b91512225c2518aba912f47bc94844c594fa084c31188410b2e0ee45448909098a288444b89dd153a26b244bca7d14e6130c4698897153b052c54e4a7394fa29cc19592d71562295a539c2130c1a188c17a82af2045288630689eb11c629942619020898b188c4a688591282130c28d84a31d0216f426249099082188c10983b9151229f430686a3144224241958a7313aa4e7c39685cb205929ce5398ab5898612d445f4a7394fa44e496b8a4e921313fc109862329320bd49fa8f21121217c4494852709ed28864f58af911c60c1453249a5827629f42cf893b1592291c4d28abb14422a724d2c1191276188c1098ab714fa165c27f91ef0db6513a49dc62304262adc4208597077229cc03385f90bda0d4e73982328277188c2cf8119027624fc5598a87161e084c30483531196067c56089d91f5e29544c2893b06560d842e5922a92770b0457282fc86a72ad449d413b8c46167c08c813b159224bc537821306a6269455d851b153a52140a38a470582354c4b849a589fe2b521a9c59f14de18a456489a513ae0b041a9832b05fa25c4572c0e920e52b56109859723de167c3118841156e34e455486031dba2af40229275292245fca274a9d8b963f3a251c51b08f20bd417c832b021a128a3f3c39f292104ee08c813b12761f9c54d88a31516130c536c51b26451f9e09d81191276084c306862314da130c47188d30a362a7444b87e705820bf4074907310d929b6851877d0e262b541958a6c95ab0d4c1b0894d033e238a560c2130c460ae417a8ad505f124ee1dc82130c4621042cb8067156e2084119875712760ab491390b49277188c560413b8426188c55a8ae51a721a8c4ea813b15011a8e30190770ad6493209dc8bf12762be40cf84c31ba247341a9877b055e0cac35182fd021a04ea572cab50426188c15c82f914da2b560ca8930956b0ee410986231082165c0338233156a2adc90c8b3295830a2c1469464956f0b149504ab58c0611f407a8e729563146c3c247e786561f9c3294a9d8a361764a504a8f8c06010c70d4a7380ce29ca536c21305e6188c17a924b0b2e21041dc83bf1bae04a402f80a9013a20841198757055918ae6a38e3486a739d43be87131a86174c1af411986a629b4315859916422a3c08c4a7d8682462a08cc5991642084c31183b90582165c17c811901c24c7ca2e8100823321042cb8067023208cc3ab898a94db0d4c2cc8a6d28262a3c4c74a6d86a6166453e8a6d0c5243542cc898f1c6a0c841258f4d22f529f6109862306a60b0453e856b267a041253ed18b0656188c160821305f2167c0908a7d1592300c5594a7d8772462c1a6834b0c460b0410982f91082165c08c8067104208cc2b5875714fa3d6c4be86030bfe125c2004a8f863e181416088410c46084c17c80e1151b0bec9184a8985721a6c542c0e105f129ee932927094e721042cb8a7294ef175c2e591ca94e7188c10988210b2a)))) (q (q (ReplayFast.packedGroup 6 0x34bc7ef46c3909a44047698ba686db089c5e84265844e08641789089155222ac13242f181f20bc49788fff1c7a497c15e832306da08dc116880d0d8606e40d98a0d0b51203632b91c11dc50db617892f11c7a0af42fd8745054a0a8c93e836d0466085c36d85910b750db61788e3d0bf60af43a282a524fa0db42d486db0afe16ea1b6d47b05e307c407c832313520bc44d3823506da440c40686c31ffe06e40d98cf30042283485d8dc5052e36b2506c9fd04222e9c20980ae901b0c8c0f8836d104209921b6c6572112470477842f1935203e4191821919ce0bc40de81b306d6440c16d905d101a24447ff8cf306da283c506436d85563bfc91c90d51e550bc667382a3043226a40fa80f9028a316416d82f10cb20db4881880d1ffe3ed436490d91fba1b6c2dc480d9de60992178c14506460de466e82f103e203e462c880c9f0f4ca47ad4f799fc616ea673c1f519ce25c26dec0bf1e89339e673832301f226a47ff8cf319d647046afd2391d0133ae2339101217926a60f880f919d626a42d44d2b987616e2675c323044e03e432b8dab28de3ffc679857103661b6c8724c319b7a478c6188d5f1b7234ac6758179086601b413a804d1d813cee79d8fe29547283c5514f77a7e216d27b9c29304a93da66d68df927e215c40ec4dad8b6a16dc03d86c89b570c8c32b837e97df36b46d583e517dd3d967f2814c9ec701141d74f438b223f8a693c5531a4d3cee8e2858d05f53cd671e82bd1dc53b0605a8ec098c335b463082e31a393b6e76d8bd09e6333741bc49a98c0a0b6c07989a89e5736b45fd83d920ae36e278fd41b1492463278ec021002e040a78dc09f0152070a361ccdd06e907b636181ec9e2f181473782bb11a93c567b485609e230c8c98a82b91c093bfe15183c3015d3bce31182f4958710fc2f04aa98572188c17a83490572188c5544aaf813e0274068835906e926a62c182fb03b25132406c2b90c0a26a417d81d88cdf19bc557880d15853bc611a947d06ed3bae05d81ae9dc751fc1bb4edb845251ea767c37f140e0dda740ce811d9e0f941eb8bd89d9f2f8c1ec8d7a9d972c3458d851b16613ae607f8068949b19645264b099dfa517c04548cd9612134c25c88cc9613236c2608b0896bf0c8c68892c3074203dc56fcd25246123fe0e68adf16bd17462e888fe8adb15b42b7865c8dab252c5318a2f0daa2c6a673c323134e19649209479044a339a757c0ad1dd53a9e06b846c9c0b0b7c0218e049d23050c8064e8d9c5644d2740cd8d17ba0f7c6ba47d78c4a04843eb4e7da44e1462738c55d1ce129fe53f8a809cef135c25f88ca9cd3117c7344a7f896a2a1a44dc89b09aa133c53f4e73899644e2736c2df0c8603e4a089063236939a667185a51cb34c6c2124e57a33a285a72ac3391fd5393e263854c9c9b11ec9614c3f95f212d4587493b987e24ea123c321251a091ca484e459cbe26fa718c321048f0b1c123831b1c62234270dc5cf245d226e44d84c7114138661db925e9c2337141164e0d8512085a6ffc26704de371498c4df1998e250e4a1916d22162a426eac3cd071e126a4b4c2bb12d1299e7378a668c33183430c4c4b89fe455a290c4330a4106b606181ac9803300462547e7a0261f9a0afc19102bd267e190899e9b9b14ac9d8440d8a0610326dfc2eb27a136ee30994049b6b419c2da4daf80424182552c50315490c2e18591729b430ae49e340078096001a6c1c0752715360673793128a4305e4290499da02626724b9c503267506b60bc81ac8f4b1e944b9497ba71a476a4b6d1d923c1250e4928859034e250a3d2c96d0f4a13444bd4d71808a3dba6aec211054208b26adc08721f5355e1e2925e9aab3e6407f85fd129e497a6a1cd091f11231626584d7118934f673782bb01ee2822479c0a511e534ee436905b11d534be15d86052891349615e865c9a4708441564cf3a4be33ca688c3230bfa1204686c47f246134261cf865c8e230a9411b45d18ba21c42143c20d045e08cc0f2828700ca0ab265ec20d1979341e910922299e74c0c00f923099db019c66e4969863e25a2673c1bd1246337689281950289330e15281f5285132f612381e49973196478b4a158cb206f48da4889942a131c26a888899670c9415289a6995b06842a64c5981c205125ebcc59026e2f5a655c119142d32a60c88d0c99470e8c2164c8d86a207140cd4c8b9b96040463bd49f29212c1680e939f160931ce8ae881098d7295c2878a5498bf37141334baba7862eaa62bc40107720ec257ec15709f528868c78a20942b222c2678a1491cf2bf426788e696532bf42638b2891af448446b4c538322042a628c3a7073e497a520c31d14812c7e58f826684d703241354a0f8c52283a625c52b140128263018a08989311ec4a79490988f2c742878b0e988718243284bd589fe513a0aac48b02aa2f5261fc4bf09962b8261ec09f04223f6261ace87146122fe26b84cb117d30ce39d8594985f02841564c2d854e018411b4c29a49a040a612c087085103b607682f6982b16644604c13890e2caa604cdcb093530160de89a718070de42b08f770acd2ea68a68ba8980311ec3b74bd3847614045e984ae97f34f0c4638c2f17f231cc6288ca697fb30bc653816519d12f4e0cc9202978b04741a682f2939b0b3c4e64bbf869204741794bab918e) (ReplayFast.packedGroup 6 0x24745f58c29002e3abc20c890497d714145f54aaf85460c8c3a28e3d057a49f42b68a4d1ffe17ec32c811106f206dc05783c71d860f0483585ba8adb04447fd8aaf282615b249ed04114b915b649e8aaf0ada31a46954db980ea01ec81a4d2b8222189415c83230c0a506c7a792f103e234ac3258d2f1d2236e446c4e9180f6026c05393e9084d36e62b885f916561b22695cec327f131a655781110572506c2b6850920a603dc61cd00b0d9124f649e8aaf9b7215b45578c391d860c8c69581f503e207e42d48dcf27f23bc261ccfff02222abc2c5c60506da010c16d81f114b215ec2c58234955f15b46dc8ac318d230e45574c69802201d403d8dcf084d2abe76182a3054a319455781f91b9e109c4268f5a987304441e385e1022218846dc83230c0a299c15182a5029a30e416f9449044e3a0261cc11114ce053431086050bfa17ec6348c391d0215fc2da4e3786463cd2557caaf1a5536e62b68fff16bd35861ba8efd085915b62b682b90222189430282fb28364bc40f8893d182641b2504c21906e924f619182b90222084ca0b91970b863812388cc5d1ad20b8c68c456d8ada3fec088456d927a0a8c152856d1ac2282411387a50e212fde5fb84ae9ac315b4761893d1ffe04446b081f10cba0f041c88df90b6535862b6893d155f0a8c504c5a9105738f411982bd042d15b67ff893d08ce044453383c50ada20ac1d58aae905704441518a670c420a9430282270af64fac71e85fd187216d22b6c56d1a4a20aa49eca09127a119c1918d2b05b607c41d585a9046a4e6c5574d2b8b5208da49eca091ffe0444302836d00860b6c0f89149218e03cc578893d0e2133567158eaf06e9282607e8a09057a0b6c1168cd519cf51f4673821699ab282407f8fff24be0f140884a0981ee03fc7ff80fd02220c8c16f8a0903e216a47954c719d5e38aca294c69808a475a5f5c5670ac203645f5408182ca020261ecda307b2367249ec6211c6d214e42984cd09ae24f2388c46707561c425fdd065117526069238981099a21c25fbc0ab1d792fbe01083ae976718841e2873b285d1c463888aa295534bc43a28358936f31c46348bb28e232fbc38883d707b22fea388cbf707be36e21c3d3f721b10806838820104ea3582088c11101fa0c8c1c38eb9013603dc3888023057a48c2388c11101fa0c8c1c38eb90556033c1bf86410136344475f849a870f34ac02283871c7a3ffc8eb43879a5604440f8838708e2247466a43879d220c8c0888d2b03e20e1c55482350e2203f43028d110cba15c44db8f2b187a3c4415d8589174d3c467ee85b8936f15c401083230c0a0ae44db8fbb05de0dd41bb86591c5622ea1c3c07b070e197275fc3850cb934ae74887111d7e4bc471e8237046617f415e82a31a56085a75fce91022203f4191860503f207c455482351d7e3cac15c8f1101ee01ec3648d110bfe0bbc1be849a9e5708d477890bb28fa19646734f11846a3c4400e83cc9e2303dc3648f430b653afe7488aa9046a1c4408880fd187a3ffc6888d2b8db615ac302858f0b263d0c15d8c390b752aa636d82a3043207c40fc8e910e223afc088860515523ffc688865d0ae23c447508d2b24f93c462b88605174e16e479d82bb24f92aa607e8aa901ee3bfc780cfdf1ed13bfe8c683411db703a4179471183ea1c4275fcbd11d2304443028e91008a3afca058edb01ee38f43a285fd0bee0af493a85a91dfe24126dbc531116e231c6db4eff854a2e9c771c58104593b6e74881111d7e3ffc0f8865d070e34442d4860505b615e45d34ebf86463a4408884991f2d22de22a88b69d233a442d489a98db626a2748ce9128f53a8636d8f789d2304448e080fd03f207c41138fff1b9636ac7c48e2b079d3a361098aa89a5f3afc7804d2b8c4e4c02466c75d0a2323342884ce79e360dd266ac4990742402c32e4aaf9d020532466ccd511990bc6284842a84cb1b6c48241118db6099408886051c7a17ec2fb87450bfa2412132c323022209943028e3d0bf600dc2fb8c2925e21d147138aaf1ffe0af43d082a51966446c1bf85650c820f0c60183850849044636d82f104ca044401c8605174e2f9c081411184ca07d477b8110980701ec2078cf282230c8c11289a71db6440c11481111806119c7f185d098070c8c11289a700c200e41e18c03075e0e1c21486411d21300e36d8426878711bc0538443217a33ca088c323044a01840fa81f100723ffc67986db0ad60f0c5fe811121c92ff625b8d2a941b346c09b8c4c901b0ebc010810284cb0994178c6db1fc650c42d9426584ca0bc41b6c2370b0a08b2178c36d05e2470445582650db626a44068234935315fc5d3480d843a16442e8436d86460db448e8a4d1fc10db60fa81f905e24704455856b0646099478886051d1a119c1bf93c310b230a408185f50042038c1d7931727f24b7429889a884cb0bc419182a504ca512c71e87450bf649f47b780170db647142dd426585e20db4455875d05e20db41328fff044e086415182ab0ad620341b58a0d036e27f49418ba6941b22ac0e186c31c56061c86c814d07920e147f2480d85e20db41328fff05460aac7888323101a247432c8c031f0e0de427f8ea10a3120369e188b30d862032459ca0f116520364558ebf0db620341d58fe49353231c5fe480d8ad62e9c2dc84270b1a)) (q (ReplayFast.packedGroup 6 0xe407b885f1cde46341a0869b1a220e7c425849b09da3f5246ac5a72111217e1c385ad1d1a00e458186f516be11fc05383d0909703dc1ac82db064600e4425869b073e126c320837d06f20864560484b8136028c0e18a090d391f8e20785b88b5b0e1c1ac82db03f207d40f883230c4a241c70282f706920c8c6d080210d9a09542438625209e480c4cc89748b1704644c8456d8ae216cc2dc82931e2114be89884f6870f14bc7ff835905b607c40fc83230c0a217c425810301ce038c2c58b270c4e0e1c46a8beb063616c427d84fd0c82503c5d6438790be162c1ac82db0a5e07e4425810301c62c9c3138fff03ea0c8c302856d063630a42d886050c4e30a4191810301c60b6c18d85ad070e0d0c3f188c3004200e460983b1229a28ea609c039064625d4526d3f9229a34bc213456d9096162c1ac82db0a5e07e408180e3164e33541ac81f103ea293461d8db10ad9293666a835903ea0dd478d8fdd14992c9e1ac81f100720c8c32b8dab0b4e0ddc7678ef11c56510c18d458b86b207e4425810301c6217c29782db00720c8c302858b17d643643f180e306360a442b58b2724992fae66a8ecf0c824c3ca07940306e92eae2878d90964f164c03283bd1fa5162e425885f007240f41ac81f90206038c2978fff0c0a15ac926858b0fc6230c2d2859300ca0fd44fe85d08b2716942c982348b17212c1ac8039207a07d42c58a678ad618d4788484b90be3ffc1ac82db03e200e43028d110cba299c86f884a94cf3ffc1ac81f10cba0ee401c4387870e0dd242fc52f1ffe0d6416d81f103ea07e401c83232292217c53389070206038c18d90d90fc60a4419590df164e165c795806507763f4a593cbab13212bee4728afb09922c9a5e8c70b11d12eae97d80e312ea4c5c91b87730e5e2f445d58af897a33a944c74baba03a2c72483c3591ffe07c401c83b70cb9217e1ac81f11ffe0c8c2978ecf0c82217c01c81f505b638141df8907154a2c0e1ac8aa983ea25d2483cecf0c8233544838f2b1dee2f341f88a8c920f190455485371c260fbc1f989751ac236c44834aa99d5625d41f783f308592a362168974949b17242b6485f807219741cf823a8a5f0d641558227044a3ffc0f8885f2432197407080e701c614bc52690d906d612dc222844b09fa2f44546413397c6332c0998c62951b230c5d54a4d8a5e217c01c8a4d207a31c41e84a4d86b23f7c2978fff10be486407180e703ea07c40fc865d0556089c11280390c0a2f9c2b68a4d26361e4427e4a4d877a2a94491c46d18ad218655289748a5f0d647ff885f2432038c0fa80e105560a8c1128039077602bc3f18861031a14bc1c4486991ae2382430c3591ffe217c90c80e305460aac01c83bb015e1f8c7ef83bf01c2384c7bb47e3868a43622b6c7e30ad90e269e18388902320448ae8c4690bf0d647ff82db03f200e430280210206344486f83b70772212e1c886270bfd143e581942b2972143c5894359807238f4425832325e23ffc1ac805f0bfa1d147678f6f0c82314424d484b807238f42fb8fff06b20a9430285fb057a1e841dc8745054620ae12a8f7686b300e471e92f1057a0d6411b822d0b4a339a1acc35904664bc4151882b0e8a38f415e82a504aa17ec3d2c5910b69162e201856d9312262c4c9897d19be26421c4c85f109621844358869146e21ca1acc2a50e8a38f415e82a304aa00e42d285fb1eed074e0cc84ae822328cc31740398072074c0888323149a4adc07e89a7037a089410f822b054638f48688fff25fe50dc29589c08073074c08883230c0a00e4978941b0572189410d941705f201a4091809b151900e601c81d3022218147ff81f51f320a942fb85fb057a389c3d08ffb06ea15b4491822e807304440e9858b04520e240f8821b044a00e47ff8ef706460d6c3028e2705b645241bf864106b2188486a8aa9026203f49818bcd1fae1e946184aa98c4201a405083cb00420e1424d810286b3074c2c580391ffe07c416d860506b20bec98143598c0a074c2c580391ffe04440f8914905b617fc1128e2706ea01a404f809d01420d6453385710795162e0888ffb1ffe38f40e9803724be0af471381110ada162c117837512470f14a3e458b9ffe1d1471e81d3006e497c15e85fb0222034493e8069078a04fc97f8fa91d8616ea2b6ce3d03a600dc0888d570b510e2630e903a83a7162c97881110c4a0ae42b6892315520be40e98323134e506c10983891b422abe0108c128713181442e80f7071241b2554c3230222269c9788625057218140918e0508f621740eb8fbb123a11c2491c1110b1618942b6865912460dac78449238b1615b432c8111064618147c6930d0c4a0ae497883231c0a086417c458b8ada248c7ff8aa90646196408890eb03e2162c2d48ef095470f04057492395523ffc2b6892306d62fac551891d07552a8e2b68fff1552248c11382a3022243ac629891d068a2abc5514c538ada04447ff8aa91246089c48e90eb029a3a049948faa9247089c15183230ada29340218659022243ac4918379036e02bc2948a010206008407183af21b20534557cf5b1d012aa62b68111155e0a945544aaf9ffe19642c58e36955304441518aaf06d6314c0a2811f1551314e2b68c53155d2fae32c8b5f17d5314e088874518a64a3c1b58e3d0bf617dc2fe86590c0a) (q (ReplayFast.packedGroup 6 0x2a0c50c8a51240e2ba2013c8c71e3a09947b18a4504ca18142bd8553004d014630292ff1c2648c489581e8804f231c13284132786009c28388b8804f0c141a888c708264f0c441857b1e3a512c132853d0c0a25d4231876b0026009c01e81f9246217f42c18cd318ce2fa402890050686056a3b5c4631e3a040c04580e701c6216480285839156153c3b5842a8af7053474088c7289618142d4857b0afe160c61481f9116649f42da4a4592ea28262838fc6933b475c24d49998caa51e2463c2650a0a03dc07f89990936231c6f249998bfa3432463c3a115bd22ce11b822d0b0a16a2458cfdf04691b0e29d856284cb3ffc132454ba3522ac2209d44b060a381475e82db013a0d0e054891d06da20ea132c305038a09947cc81f50576104c1a18f6f1ae2005c01e826d04de091415388b3278622c40e293c311060d442a583cd24de4bfa2a5d1bf0d862bc42a548b39d7a02ac42683cb237e2bc47b2454b987a2fa21a1c2651f320aec2fe82bd0cba26740fa85f708260c141a882bf0bf607141a1812b0a6226649e191bf0c76220c4638dff103e33ac1108cd118c2222a209d2b720de03441374343871a0f041e288ba84cb104c0fc89750686099408180e300420c142a591bf141246fc0fc8103004226522a5c305082607e4132880d12ea0d0c702810301c6039c010854b1e6e02ac944884d1d56109c3b583c88a9709945788305082607c40fc89750686381408180e701c64c5c0e2875d0a9622cc4cc43438576497ca118342941347fc79b4995879641ac76180ad03c522ce18292b7044a086c91e8a088a9718142a5925f14b9152e57883c50eb90e261d08a450ff1099620981f103f219742b880211b960c14302854b04ca0aec2ff8389256e027454488b70a0226521c4c0210ae2372c1c48501082e2bf44ca93730a710e2601081c5116e02ac42683890c360f3a1c4c021025614449e188b3129e36da132c021025615c40f88305038a18141a88389256e089410d809f141228ec30d8264947715c44154a098a2249644888a04933b00842808417289d0e26010812b038a0e541c4499986a214449e185819106207a2a5c305082607c40fc865d0042160415d854b256e41bc04e88b7133a25d22a5c305082607c40fc8581057634f43028dcb0cba15c42ff861d0b524e6c0108235123a22dc280854a923b02a404e82ac916f057479b4831a4ee2fb418b45818cba15c46e581c50c0a0b6c52e85ff0c3a43542d484ad0b0204cc95b809f014209542e485b48b030d440e288831286335a209c4131ede00dc182874506a207142c09315117a4f0c44188279286334a40fc531118e369a2c0c4131ede00dc00b83050e8a0b7c15e85fb0bee17f40728581013e02740508255024e480c55283cb060a1d141a881c52786220c45b85a304663f242da458186a207144138aa50b02207c9e18883116e20c441d80ad079522de233814d15e222dc6d1483b855a4daa418c9fd0b4649146918236903f02a405582ad103d16062c08126904f16040939202903f0db41e54581815202ac12a82ad0b6a08dc11685810b911cc65e5822c8dab14c44638d6c88270b7c15e84130cb9164e1e792731d41104e16f85fb0bee17f43a2891c86b314341ac4395882e2ac21acc6d515ed0d16436896312fa26244c5873111d50d0e2fd87e324bd0c16182835900722854659897486471034281928100490c161ac80f90072019c1ca8e6f12d2008c010857106460d047d6918d04a20d0c20b93b3060a06e41da88f8860b3eb412883410a4e0c1432080af0b66113c4ca4343a7ee44ec0a24323872a39bc1ac89690ae2008c07c803921be164c1918f170772189a191c3590072164c1ca87451cde25a44d980f900ce0c8c40f8cdd068a0d0c0dc84b7082625d41ce8a4c903f0aec18b8fb527ee05122c9c39506b200e473783b712d115b64d9897489db1664597439586b20c8c1ca80f3066e07c401c88d501fa03e42768593004a01e405288410b5a364c2d2856c8b5b207c413883b096220c22c9c4ed06460e5419b81f1282600e41ac80670b2626645e58c3b0b5a08d24ccc3950ae2504c3f189748b2715c41dc82a31fbe3dda2b6c1d9272113b61ac8323072a03cc19b81f10572504c07c80390c0a5064a1c8c3b077e13b21cac35901f20c8c7ff8cf30ae2008c01c899903ea0e54a378a0906ee3abc1c68bfc872b266451d82db03ea0d6407c83231ffe33cc01c80670c0a195c504856d072a164c3134a098772282251dc35901f20c8c7ff8cf3076e00e2504c02100460a8c780499980720d64033832313320a946618c5f045926667ff8e3d0bee17f41ac80f9064633cc2b8891d8c0a0e344824907882e2f522ddc4450b750d661ac890703ea24744ba490786b2196401c86051c7a17f42fb85fb057a3ffc6a18c2900be2664152890693330c8c19b8039284e38da483c3590e8a3ffc01c86051c7a17ec2fe82bd1a8617dc614805f054649f47bb80390b4a08cc2c8934290bf117c4ba484b8a622eaa2d6c227043a162e560837489db07641c3d39111b107662b88dad03b217221acc35903ea0e1c2768f1f03e20c8c16d8e050b5a212c61d8347007223544618e8d0b16217c17c85f31eed217e1ac821d1b25212e7468f1f06b207d494e82f30d372f2c1078f7689db0e1c1ac81f903e2) (ReplayFast.packedGroup 6 0x17ec0be900f19e646fc122819b071a16ca0cdc44d0b9105f601380f904ca07d415f8f9902fa28949d18cf3057a17ec6018827217a066c2d488bb0ed6113c22d81430a31066e013826503ea0afc7cc817d144a03e49d18cf3104e42f42fd87e3180618e46ad819b13f90d66771823683370c141a881b501f207d430280fd06b204fc0cd854f0a150d66283835904b60db21accdcf085505f6013817d00ce0c1413281f501f20f0c4ae83591b8a08b49c2881e876b0e341da88ba903f0f4c098835113c10d66013826502fa403c07c83b919e505f6182802704ca07d407e895d07560afc29e8f99057a0d4407c900f19e6207c351817d10ca1a8c4188859054e25742e289fd08d60d649d8417d826216a486a8c2d0ed6340c6508d9f011a050c09f80331846335c0be93a8906320c4432c26f0aca0db2418c83110b30e345d34831a70a0a9c4ae83ab0a7a0d4409885c513fa11ac0b881b51b9a24ec6ce8c211a02401466980331ea50f0e9c38266857f009c07c8265057e403c6798f990786209e2fd8c03076a0ee445d43c3804e09940fa80fd01f20afc7cc900f19e6356c2fd8c030fc642f41e1850b9b9e109c9f58ddd04b608ba15fc02701f209948078cf303ea03f47cc85fb0bfa0c1432d92b50a16105c2d982bf104e22ec055844f021613f2413c0670b6617142d28c2d12450afe7cc85fb060a196c95a850b082e16e42d9900f057e17f41a8814d08ce4fac2268ddd1176095c5d9813f220624444ae8a2908aa368a0a9c97501fa03e4601902702a633cc0f885710825207e679848b0042241a3f9ca1b24aa0cc419a89f280b71694033942900b608ca3b5c2371c1a08ca16fc76b02a70b7c07c85fd0bee17ec0a9426592ea009c13281f903e2300c20985710ad64c0c07981d980f202940ec4785860a25523b5c1f903e2181460184130bf617cc2b894491b724c0a209c5b91ee616ca132c2df0bf617dc2fe802701f225d40a9c60518062412013c305004e09940a9876b05761d140fc8a4908260c5c944818b05763e6442c476b804e054c132876b03ea35c47b7803d282222e4013815304ca1dac0fa8d711ede00f4a08805f1f320c141a887f3262a25743c247f38bf617dc1df83bb117626ac6fb476b90da09943b581f9060a0d440a98027104e25543c2822906a21fca276c4ed16611fce4ba845f0fe635ba3c2cbd71ad51dae13280271ae23dbc01e81530e1750444ba46d5970237ec11682370b4a085a0a9c265004e207c0fc81530daa1e1415d8a49062e07d42d3930506561c2c43946d58ed6054c013881f03f20c1413287850576104c94485a7260a02ac0818305210e380c2f986411176460c20181c512861b54664476b82a6207c0fc82650c3618142b58c288e1721944358f9f10cd17464618d6a85b71dac44788a511d2216ca5888da82a7207c0fc81f504ca009c18282db0f0a0aec2098103015202ac0a9891d062e0cac44d88310b921c2c44685d11112229c60a88e0914f071445385bf128633ba2e8c3f50ba11c2e0e283f50ba2235c57d870b0b7e250c65d8cee91371e1415d881f03f209941828e6f03e207143028a5d118637c2434c1a1033e2a4a3c2c81f03ea0c144aa8784906302a448e90ba904f38147ff80e11c3204aa16dc81f03ea09941828229043a0b6c15d8831104e21a444d48a7914e251c6408bd0913707146f84827838a4f0a16dc82706a24bec44682db1c0a2442444c8c111c9209e0e282db1c0a22ca40fc30504ca009c16f8745289635c47b7803d00be209c444823704660a841538217103e4c1498a89f104da3db444d8aa511720d440e2895d23f1226e98a86a30a62323240fc237054e0c143a283510cb6226c4418401077e10fc23688c3280e207a44dc305038a4f0c1df9314911309947b7802700be0c142d388890e8a220c3c248898b2e1d141a882df057e07149e186a907e625746b591d51646133c444889b283e24e23c2c351038a1e12413c05f060a1d141a885f7038a266411b82330512085c1df93152786421c44188c3104d26663a2830506a207142d285a711223af49e18883118f4bec6b548b386a225548fc48918152027441d485990be1462429cdcb1a8520362fc93911b951e164a18cbe8ed71e1445389471fa2224236ac94318e62c3c58e8ff51649099613281f903ea07c47ff857b8cba372c4a7897484cb009c18282df0bfa0af42bd82650a0a3e246a1809b01464e8c0e083ed0acd099601382df0af609948078c5084cb009c16f85fd0af60c143a280ff04ca4c5436a86f50aca1dac15e8edd0d4614c4646900f230a197415083b527991dae115826e8dab07141a88fff278631444418edd0da9160e46d81a5114915ee01382df0bfa1bd44ba42659ffe386202dc2890559009e1328027256e41bc02d80d30af63dbc0fa880d039225d22bdc265004e4adc02d809b0a0a15ec0f8865d1b96253c554457b85be17f44ce44138576292479b40518b3e2382013c027057620c43a281f91cde0994182841302063c740718f37062e02ac944818b0a3201441e44413804e0d0e3a281f91cde07c46e5865d129e15b2013cfff060a0d4413288c7004e3e640fa89991e3a0d0c4ae8d6b11564bfc295844b24de35744f2836c868726640a6835124ee4c54947895d068635ac45f88e0868735ac26b8853099a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb740e48305050e009c2d2806705a60c9c18f805b046608345e5809b008a03cc82f873b0b710a1e01382dd03920a1c18280270c86192416982db07260c9c0228f1d28960ec436a9030850f009c16e82d303920e9c1d18287060a009c321864905b60e4ca518327063e181416c80f7092e20ec2b68866850f009c16e8286872701946f68392850f009c16d828703920b4c2b590410b4a0c9c18f86490c860c1430282d9008a3c74a258103127a0ec4073845f154a104c205863904aa16d42c4822f123a2702143c1c905a6009c193839f208215ac6288d0903e20a1a16dc1c9004e190c16d8401060a009c18f8351064e2554463440185a607240138327074625d2143c5a5060a0a1c32e42d385a60724013864305b7169c70141f583ea16d45e588b104650b4e013832703920b6c16989750c86504470591b485a70b6c0e48027064e100416943938aba07042b342d3804e0b641c982db03920c9c18f86490c860c1430282d30c4e15e42c080f301f2219c2b981db24091606a2586d510be159a2bcc02705b20e4c16d8327063e192418280ff01ee3e2476e88670bf211fc0ed88bb0af2164c20c42d3804e0b641c982db03920c9c18f86490c860c1442e91570b0203cc07c8e6d10ce15cc0ed82d28b03512c36a876b07e6159a200cef70e150e4e01381c905b615ac82085a5064e0c7c182860505b20b7414383930802017c0338065020620c442c80e70b1208ba200c56b0b4a08cc5e587a4872703fc42942db860a0724013831f06a20c9c439895505b60e4c03385d08727100416d8873004e0b74193831f0c920c141c980f301f2219c011857310d50e4e0e2944b262a230c3988891278616042fc810b0a5d0b6e01383270c920b6c77b8bcd15190b6e1828027063e0c9c439895506a20b6c07c88c685b721cc01382dd05b21004193831f0c920c1430282db01e6219c2b981db117615e46d685931796093c1c9822d1bfa17fc256814485b725540e2944b02061cc40708e132786143497d82da90e7009c16e840103920c1418f83270c9208ec07f849b0bf211fc406886b00ca20c4439885927aa08ba439cef712ea0ffc216486b83b60f42433c1d90e61216641885b5179608ba41dc57303b1209e544807e8803009c16e82d903921694193831f0c920c1430290410ad60a1c3c2840100ce017c52c88c3104d20c693f82ac8803100411b891d24fe3d6a3c2c0ff18111b0e92d91248b57220411645938b6a2f2c459822c8af316ac41d82098b5e4fc410481e48adb17fc0ed862718962fea0e4c1c9004e0c9c18f8995004615b216bce2710610726013831f064e181482081c903e207e416b8a6714ba1b6a0e4c579060a009c18f85930ad64104193864910b216347b186c301e603e40128c8f041a22241168ef7039210ac91293670db51b0e2b588a70d8608445e5888910e51b0e4538867111d18e60548b810d8515e601386430c920c9c2c982d905ba0c144358605063e03f407f8639191e08342bc835111361e1445b457981fe03f42b583050c0a223c24b8579174e423c205841b29263e2c2b348b79d76359244dc02701fa0b7407f8605063e0c9c16c8639041a323c1828649072e25d4447c889114e08b231cc56b2082372c2bc85b51796095493e809f247515e62c485791389164e013863903e20c9c18f85930ad921969438b108b270b5c0fc81f1063e0c9c302893d0ad61b6c209456d932a21942b88592875b0eb461b92750ae215b2398c83b105616d493f873090e70d642da4639916e223c31c80270c922164182831f064e23044398ef700c248e444d4873804e216431c83050c920c7c193888f116e230407c80f310e6402c364822d123a49fc0978dfd028923060e29315117a3c74552858127863d8c453458186a2160245bc88f0c72009c42c8305063e0c9c07e80ff01ee192480583510d9221cc4e28955116e294c034822b057a351245bc22d18ca49fc8628888916749fc44448a79dee294c216488f8c72009c18f832710c921ce6e28649187236b414b8f768c730c14013831f0c865254439888f06a2440c31c489b8c924bdc216488f860a009c18f8351064e03f428889551ad521ce1828027063e190ca4a82d90c9221641a8832710d62574310860528920c1443980f9127a323c1068889045a3bdc030842d08562134769488998ca0ab406c842c90e72bc46b5486b85b2170a0ecc1d90d91219e93f822c90cb3b0c4ca839107830f0445d41db815a02847bb82ad03b608b242cc027064e25d23c2c027064e0c7c3c2483b857a2ffc41d8297045920c65298566904f0d4431c481f8caa525231cc95d1ad517060569160876b0ee41da458da8461f8a196ca5f152a0cb4515456d917602b441542bd813e02842e441f59386172461790ba82fb185432894b30f15009e302802701f205f473789b312d207d415e838527f237840be8e6f004e25a40fa90bd02fa39bc013896905761814226856d25123f5c29c456d82fa39bc0138969071e0af40fa9335060a009c0be8e6f12d2181415d802105f6163422688b701521722285d35d26b64d7a1b6c0610376051215fc62d0ee61cbc5828982857b07d401380f91805099605080ab0b8107d62b6817d804e03e413281f5201e33cc7cc817d0bf61f8c85e8245237e066a0fac02701f209940fa83c31f32) (ReplayFast.packedGroup 6 0x420a004c28100110c2e03b830a90c3032c6c1485f8a0227fa42dc4cb0c4d216678787730dca3c2c5254853a802226420c482b8c062682406d2890a71119619585bd14d5036e232806301b51e9605c88ee8f0b16f4965476d8a0a0964385476b8416520a117c625045d1cd62828659063a0d048c6837b036e242c99391588e6311ec312812124051b5623d93270da91c2e945847b0dab2b8c59581008d3b492c8f482f28c73065c8674627a03244dc31643fd87fa31649db46178cb215841ba81990a75163679886c30c92158203fc411211e140ca0088bb089e02ac03f45899e5e3e6a060c27706ba03022c1c64904dd14ce208908f11760af425ec443092109361268a40884f231455684cf11690eb632c8afe873b13fc27b4393897a46f21a1c2491b690cde8a6842c85f326444c584c712f90b7e04e853285bb3b0c83585b685771e1c89d84ae848725ec1ce824283f34c6c9e985b683e3152ca4941539bb6159a07fd18115ed03e6591894b034a2a6207bc45f287d009e01391bf02a5009e07c815301ee009c30f874503f20aec7cc831f1cde109c30280ff12d2300c2b890bd0eda22ec15e8443137503fe07c8153004e03dc3a2831f075903e61a180f782a6009c30f908701ee160c21380272826054c30f80ff01f20b7c079864905ba30e434d81f081ff187c17c93991f62087419b40f7804e054c99084270a12160c0a980270c3e0ae4302900b01ee03fc07e83928b07009c92081528af7092c18d42439cde43744bd93b3048645345554153804e504c0a989908a97112ca5444a7813601a219bc643066d0be601382b903e20be416e8e04884f009ca09897487271b241c943ad8c3e0ae470282f9043a4e621c9d33d0bfe082c406438992d62cc21c3cb0d15ee3e8c591415382a6504c0134345804a452407084ae860b0714127d3c3117108be76d8316841b14c45fc41f185720be479c820c83b3454494a84f682a7009c15c81530b06009c0a981d901ee03fc15c883b20a507660ec81f903e20c14117802702a603dc2bd80a311e64e44094929c84130ff424d41d9804e0cdc324815301ee03fc3a2822f057218a4182883b272216340ec820904164cf40f285f509362fec0558ccf0d39082607f80f710764e443c28d0907590766314802702a61d1407f80f7066e20ec9c8858d0c92190c0ec8305045e0ae423e944f068a152c104820b1b5a093c1c98d06868b404c1ca865c845f03f40a9c1d9004e0ae430281530c46084c8cb856b0bfe08bc2538a7a845f0c1410986230c0a15ac93282b905ea465c0ca921711e6083490c83b91275083615c82f5060a1d14793838882a7076401382b90c0a054c737831f0e8a07c40fc820d045e2ad43128387229215c43648123165645ec4ba904f1c2e0be41dd85b1040e086c2a78e151dfa4f0c436422f841a054c737874503e207e42458a49262e25d2106c605004e0ae40ec81531cde0c7c3a281f103f218a44b4857111b225d460190bd11760af4221808b1c2a109c1ce910282a71814182802703b2054c4bc82b9041a07c40fc83870ae208bc41d420d860a009c0ec815312f20ae431483372896192478e820d068a08bc0818975008a00dc16d85a90c2e083c119422f8032004c073812316563f5470b86cd252908364308153804e0ae4182860501f208340f880f302a650641c388f30d91054e10682dd03b2054c510420d804e03e40ec8629060a0cdc07985891076189c415820b144208342d48233045e01844184627841e49fc1168735045d0836033820d247d0e2617c90d10459076601382b903b20e242c1c623042615ac07e933c871307642c1874503e20e2230bc8a7111208da2c6c0fd01fe0ae42c6865d04164cf44e885f50de90e4e23e8f89072613146fd822c8b2711f42b6c41112e50afe809856c83b3009c15c830503b20afc3118213232e0bd470281950ad623cc18f8ed5199e27f42da42bf860a076401381190572259c2c1831f1b42038c18b832b1a75076601382b90c0a164c737896903b2188c17d41d9804e03e42c9874503e239bc4b4831f02320ae430281d90ae2236430b862d0ee2374c15f8975180642f445d85bd057a110c327808b1c2a31ca0ecc0f90b2603cc3a281f1063e39bc245897503b2300c682908f0ba3113c45d45ab9dc210922c9c02701f20ae418286050b06188c1098ef3232e2adc90b81950ad617fc4798ed506aa27f40568c330b4a26f22c4c0f905721814a0b820b070e03cc0ec4583804e046418286330ee2374c4b3896313263df44c745818b3228b229bd4d30a6e371a1c4c975063e39bc07f83890cb90cb619689f5140514de11c814728d9069e4348537034e25122bccb23145e2cc454c894b1636144ca53456d8d9229ca18dc31b050e234229bc8a510d2249a200c3a325f10b6e022803d28210b662b585b517961652169c31506ae0a1e18a81910635085e7618db30b6507d6056821683b7167c4c841c981b22d5c8f882ac80b7160c42d4027804e072414381f5041a019c02d830505a60c7c19382d905ba011407988671076076c45d8831041216aa0fac02705ba0c14013831f064e016c0e4828700ce03f416982d9008a03cc4aa835110ce20ec01181db03ea22ec1d883f9041210442da8bcb049e08b448e8dfb0a6e47544c5420d8c92190c92b405b804e)) (q (ReplayFast.packedGroup 6 0x814837821f0446435460d8ccb1a6e07446a78c6304e6012c0ba877e840b0d0432c8f9d05da16a486a813310d906fe10680b51cf206fc1b582050b523f62102ce270416083405a836906d6196473c875d0b5222ac11b8505040a07dc3fc829e841b02d432c8e7905c2309c106852706ea0de415186490ace15847bd8f83032e526417993cf278616a486a8bcb19962f8c64b81d11ade318c69b80bb01be1b82106c0b5036e083431182132932492c094420d9c4e02d40db8e79041a1d742d490d511562e242828240841b1964613820d05e608b4094801f002607ea106c20b040b16a44b5823683a310bc1e740b59cf214441ad82e1041a41bc60c856f068e0d241a09337198e02d446685750c46084c4918d1b03a20a946a58275040907461ad82e104aa34cc0e88ef50dba22546a5822b1b260464438456f8a2215bc3ae420d9cf21444106875c84af04646ec420d8c46084c53e89230ade08346998c3b1352095a106c56f0692084c68d8a7d06b60b8462a8ef50dba1a344d589310216040483b803d04191a367b581c30192352c44a8c188adf084c68d8623124629f42ba835b05c235aca4c856f25c203a4152927d0d96324c3468d32818b35340628d4d1a6a34b467c4825908220bc4128845223a212251dc60d22e11cb65918b2d16620e1c5868fa70e5915762ae8b30945709ec763426b864a0dac1358b1e9437144c733901c94333a8c25d91a094073d343f3847d002a07860eb81e093ff140c8ad478393fe3ad21aac78306a927fe732901c938b18944e240ed81da17fa4fec4470ac515765918b0d1296238459683931f4247d229dc45f0a0e524c2ae89bb0a7527d6282815293e714142ce49f18a061044a2748f399c223ca12cc27f04b1279628b85478a8e3e8484a4445888a43924dac2c1136a0c5a4a6cac90a262aea471cc73129a29945928b1d11c62c3c0d08f84924f188c49349e1a5ee119a2ddc56b13fa16ec05749d193a23c0c0f3826f04ce01f411c816f18fa3cb24e8c6e30dd63bbc3598f2d02de08e457549c5858a4a8a25ec0a1081612f40f1498d95c60f32476c2c106820c748cc4871931a21c40d088ec88330d2405580a9004e17244e282a525e6062494e85b315c610624e2c0ab015217240f18419004628ea184c2c30611270e15289909383174464d49bd81d214ba385c0270e164a2c4d5810093770284205845b0921223e16d81a28e17223c38549b38bf217f453d463981d218e44bd49ab858a03844b949a580264c9c2fe9270911306f40139243111124f61098bbf024250e449e486788aa219a4d0c2c118b5267636d90c5085526662b887c2932f0af45ff4995823a06d40a2497b8a0225ea1e1d075093507860f083c2861307bc18445ab8a1216ac17849839a0a423c9fd93171512064c43b48218b4a20824bdc47d0a5d25e668284110ba125ce109919688271044723904908260054770496b808607ea493d19701c249c21b6c12106da490c0da8927041e04ea4b4c2c32875255e2088e4708b222ec2fc93171a0a064c943495581420f423b5c2c10ed5253e6a3850904b125160db92f28d2f084c090925d23fa377c3b786971d1d24f674a83c7015d15be109862306ea526492593ba853f372c2b74205840a0a7a49cc011003a0ebc955435586aa5032493c067124e47f492e8f27045924de0f792e9206e1d5a493c625004e2adc5994923803e0b0c10592708347068c37a49119b9631da0a0c505004e351c1d186f5282239a40a0490f9ea23d121a1c573068517462e885b292172f8c2c48c1a818b031405e8bdc920f42f42da825300490fe61fc849a920b196460248f38296401a477c509134a31da42fc321049623a42e387e311dd14de29b908f0dfe16f442f48ef85921d5a474c321049642e4a1087e300ea02248e9896d0b822182459d421116602248e948c18a1a243a206c56b0a060c444608411081a18d45d393fb049200940aa89fd229a309218dc253063523960a3931691b7141c8138e2d0be217b415448d9864a19646f18f88918f019c152832504ce50a470848c58e2a3d9a460c089074a41223c2d3330f0a4112188c4112802267c2fc83108553092c62d8899055212da2e3c24b25aa171c16948b580863874080452588064112181c027139e2b74460811910b229e4499852515ae06941818a4b058222d44ba48c190b229e4499852515ae28448cf8adc8a4b009c4e78add10b229e44608a1102323c3c81485251495230651e909a90bf1e3c8a347d78fae148c42f48b7816e0ca245ac1a5064218247878755224e1dcc195829b0d5e41cc137814722e91496160897528424e246a98c5b21722184009819102ba4cc444c8525082a2a72459cc5b1cfe42e2458c23923ed229e45389e290b321642cb88a48b0304642c048a79cbe28a242ccadd12ea0a9401389cf21722162452c975064a0a948c2489b804e273a448cab70211223e28286590c4a2174600928b073e040400f801901c20d143668529112d22260de930d155e017408444c389863a1a2c6c1bd0cb2019c2c6486b80ce034c235456fa64e126c61b810085c715bc435415580260552004c2e30011186624e86188fc715c43f1488188fe253a439c47b17a51dde01e895682ff05fc3bb486b858e32f20aac0a302a921a601e893686230c444cb48678c26) (q (ReplayFast.packedGroup 6 0x9c0b1c70b0209055e160831d06824e74013815702c624840408625047e18aa0b1c0271f5a094c9b88341045e0dd41be8163050a25ac42c4285868208bc1ba937106fa058c476897682c7055c160939d14fa3eb41289371050a16cc2f981630c562eec85480c909210a1605a82bd092108be9b888ed132208bc18e82c1273a0a14944844b13710a1608c918d0682365c113822106060bcc19e913a845f0aac0ab82c1273a0d041428219045e4fd45e290e4850b14349b8918d06820a140c3934102620dcc08c8303067a44ec0ae82f30026088410f906312150cf60ab8a7d06790dce1608341231a4d046ac850d02ae29f49b888ed0a1e25dc19ec50302c601fa142c50d0556055c18e8a7d1f5a09449b8834111da0de432081630b6602d424884c482c717e42f984f50c55055e53e8fad26e246341a088ed05fe0d6c2d885af02c6190432c90bf097a055c1b98285067a055c160939d231a0d04258433d85c2088410f899102320c0c6cd8d6f19962f8c29981851eaa02ec89d870702663b5c631428585c235b46cc8cf9199205dc142833d0e0619dc77a90a51a3a088410f8d9717c2166c015922c82af12f48c682c1273a009c7d6825126e20d04476837502ae385c04081b911f2102c262c85912ed12f61608a7d068212f41ba81571c2e4c6a0abc1630cb2190431f8fad0b620b04128918d22764144279841502ae06e447c44bd85824e748c68341043212c611782f3178a44ec20a89b882c70d0418e8379231a0ddc160939d030e26e420a913b02c508be1a0831d058208bc8e444a9837a074465c44a78b4649ba252c4790a361c12250c4c90f0511d696794608833068495843f9865626821dcc011094d0dfe3768f0a86df0c841258f7e807f032401f436991d6262c0d2896686cf2f842708bb6861f129471141e983d23a0203fc50300fe14ca177cd530bf65002176c5e51162177a174c78f28c10a7e23a86110a2e12c47d2878b0e72128213dc6db20ae48e42124275816e17841374255895212940eb4233840a48a4861420d8ee61dc43a38dd30f0908262bf8fe2840b10c43b341f9861e3efa0f8c02d00a64af405d8cb4837f2b74508833514f106de46e888b066a22820d1c01317dd05ce1e783cd01424f7a0abc1891379023e04791bf0a22212c4d59076811f233404781050c3e396c32089a501d32b8c0808dd7150903162848974816b110c2e4408f84262632040c1050102196405a86030a0a023c10693270202038417983470692376c44b844b2925023e05a808f00be088c10d81a31149023e04080b5041e14143018659011e0d241b789f4811f084c1078ae30cb2023c1108e49074e0e8c08080e303e2376c0db84c5231a1062047c659184e084c10789450e6a24c45e582048103041405a808100be023c1dc82131bae249a047c603016a020403288d5011e031410f931f06ce0bca062c0c5016a020446a8065011e180c10682090b160d2477f810b12f614c42ae8119037e365a062c0b50102180c02f820b041e088c10d8dcb01d20ba417785ff00ca0d24057834111aa023c0ab832504ce46142d880c482af12f412040e982e60dd2047c509011e0894120408f9c820742040c0b50102188c10988210b4a248c152896b046502060828081011e0a8c15582a5016a2354301820d01d20d2475688b5048214241d1833681d30bcc07088d50aba040402186f510b1020604780b511aa088404088c31b2604643964081811e02048c68341063a26d407485f3068246340fc80ab02ae058c45d41f99372234420a89c08103023c10c8221054a02d45e582a305560a9446a8ead01020d240fc899081030aac1528ead11aa0a8c0b980810c720812040c55d0d4604646b78ccb17c634dc67d8c1b192e02ec0404205a53a3dda0fcc85907462ea20b9cae31c560f42047c105016a2354047817306820d2449882e1021625ec29881f9040a06fc3af420d8bea26ca0fcce2b038636c406b855d0a6206fc6a68d8b0baa36620dfcd0711c5023e08281bf03a205cc05a834105da0bbc174820b06920d1c46a835b15c6042c4bd808f046e25ac0fc825d040a04646658be3192e04cc3688c1a840b14c4287908511c1023e085897b0c060d6c10e808f064a446c133803d1b9617fc2d88241018b4534380408f97963ddc2fc80c50dea023a0e8c6411ff903161fc853119460314181850e837f05cc17782e90c0638ac902417386ea2b04082817301562b8c1e84173816a05cc192820f06ea06fc3018e2b1a4e52a20dfc21d223638ac5ed417382e64a741ba81bf030e463434d41bf86ea0df4105896b046e083c7158bdb0386035c65188d5043a09020b9d05d06e902d6106834902e6084c0e880b5055608ac0348013002e04a496091c6816b074410680b50cb206fc1a3837f0c923c542b341d182e602d432c81bf1f3a08341a483470c46248c1a08c3b03a20aac2dd41d18cb23e743118923042625ac11641bf9c4e08341b58173042608b482e8c0f232d05ce10680b51cf206fc0b981d105564ada0e8c17303a20812120c30315b508162d490d51fb2353c15e80d31b3617546c6417383a20d041a482e1040a26e42d490d5085e347c1198be3199601347ef80bb1a6e01c462a827b1dea1a3c0ba817318c603a464b42058b5208d20e8c6591f3a0d041ad82ed1796) (ReplayFast.packedGroup 6 0x10c42884527812a000c04e80eb025e0ae416182c120be4edc55892268667028404f809d17b630340678bc90962400c04e80cf1792000c04a85fb0bee2db409889291419060626f853281230ccc5064003812a020c68c849d000634540c0809117924af4339867d0d2a1c5439584ab1a3631346f38c7f01de149c65884f1a7ee137c2788533a186345a293c545040a43bc68b40918302000c68a849d012a12c40418d19013a031c0678c0d196212ac68d8c4d0a8a00dc04886831da21cfc6f384d918fe12341b891048123020c0488d18830306040678cb10956106e68d8135189906065e484ab1419000e24e80831a32000c21a84311a42345c6d484ab1a3e313420d8bc9141a060220dc0831a32034415e41819a3e020c68c80a1013e026c0c08cb11fce0af62ee8d0e83032f2402c86730d2a1d846f380dd083501665e484b11e8d000e68d8059012a06045e480030272283465882eb0d55060604a809b00760e148e98dd71d51000e02c8bc90006149a06dc0270211000e06d8cb10962000c712815f8cf23d1a001c0db196205d424e80950962020c68c80b123361d846f382e1000631fc7e1835b02bd036e24e80950962028404e809f17b6303499586730d2a036c6268de7109e31fa06dc09505d603ac35481b924790166050809f0136344c02c8c0d01b632c40678fe71a1e09dc15e81810a4d0cce0989277058203c215ecbc9005201b425880b10d15036e689819d057a2f2406883751a360af45e480d11a1e0d7413b817700b2303425880831a32151406d81350a4d036e0368ec110061fec06d8792857b05dc02c8c0d00da127404a84b10106346405880490052346c2a2813902be4f8433986790d2a1c7c35e94c306664e3c7f68c7f189a0c4c2af40598106346406380cb01922f246878cb106ba05dc02c8d1a82bf151409c8f6127c1025615e8095179212c4801815f012a0c3e5e4809d02622ec450640959a36057c25880831a3202c404e80c7019e30346588545061e345404a816518fe12844688d1709be10c446290c2812b031c60680831a320c3c68a8d1b019e32c42a280d11a1e057c25880b121e61a1434486bd0e56115c2ea80950bba34847728d1f026a0fdc104852789563132187c0d11a1e057c0418d1901422db41c283f107920c3c26244c991a231fa262c5dd1a3d12f6065823482bf020c68c8d1d02be0c3629f8d1a84f3033c26441d5805212c433b81d482bf0af468e84bd02be345c2628bc901a2343c13c82731a4216bc685425d82ca31fa0afc0831a3210cc25885110e4e1c9433b87210d02057c68780cb01aa03446068cb1179200a40ead3e11a35057e25880831a322db413b827904e6344c6908d0b04ba303487a8cf103aa057c68a8047213a0c345e4415fa186137c270815f18fd0c36050809b070a0fc401283cb1c52161c926425d9a1612c40418d1916da031c0648bc90a4e347ca458f3d02625204678825d0619149e69080831a3236a47198d148a2312c40418d190162115a25ec4bd057b30340658d0f010634642ea85dd1a420af468f44f3893e346a25ec0831a32347421984b1097a32c40678bc900523822264cbc9098b00a40418d19086612c470444bd9a3a05e403680831a3210cc25880b127ba0674258808300922f240328519102512c60418d191a360f8c1ea83e11792345468f80d1094736a468780d78baa3482041c0831a42034c5e480d71a360f741f38d151b52347a06bc0d701a62f240669003181912860b28c7f01c63fca20dd0ef18fd0af62bf82bc81af034c5e480d719620aee09c8d1a8107346c06980cd181a035c65882bb1a2a2f2401483dd27c219d434080d31792033460680290162020a15dc79507da02841c28e2901b2343c13c80d317920334606802900da035c6588d1b02720aec04c8c4d094210e468b841b1bd6148c23344a182ea02c436c42bb81a62f2406b8cb11a3604e424e80d91a1e09e402480cd181a01b4058809d1a3a150421d81791c7e483c0b284df057631fa221cebd29010dce01389d486b30f8c7044341a1ae49a42db430b864a316c1258a6b133e1f8c18c84491bf20c2a19ec325049629ac4cf844906030af46fc8b1e85e7068425042ab9b8a3dda142c32b066226844d6423f9c361f1a117c51714ee28620b9c51719123e92095c3d302e648e41e69057004204ac4db41fb804e27aa0f1c0151eb1058e26f8530803726e49594011804e006c00881630101004600d802700220064080401b80360d1c0ab8cb303f6029c03d80791db2078a0fdc1bd1966006c1a483470cb2055c0fd822f03a2078c11f8563089e3dd40308ed90b923f741ac423f83c6110c0578061057a299c1ac422f83f632cc00d8349068e055c1178ef903c508be00d8349137207ec0de8cb3068e055c0f1844f0a3107ee0de865903f607442b3801b069232cc1a3922512e907ee0de801b06920d1c15589b91da6111c28c401b8cb2055c2518c27003607ec49081bd13de1924151822f047e04744dc828503c63b4c4fe42859df2113c2b1422f80ee01e403d88410b724fd411083010f7107ee013808100f2006403d80a302524a742dc401b83f6006c117423f82ae0bcc94e94990d3507ee09081bd279e051200dc02700361964613801103f643ac385902706062112117c22f1d3a24f44f98888845f)))) (q (q (ReplayFast.packedGroup 6 0x2545e48a0d0d5603840c4800d1a32000404d845d012200bc03b89fb02b500be05c8d0f00b232c404a8bc9141a06240068d190136117400080911f8a342c13985551a3a14f482e849d0d5600bc60680b3009204c45b68c7f251e05fc68b8daf01ed02460068d1900b232c404d85551a3a117c29e80b91a1e02545e48a0d20ba127435580e1031200bc60680b3009204c46898aa71e4209dc04840c18312070a05cc059196202545e48a0d0312003468c81310002026c22f845d1eda2f0c0068d1900b232c42aa8d1d0a7a02545e48a0d20ba127435580e1031200bc60680b3009204c46898aa71e42530c048c091073a37dc63f817f1a2d026e02c8cb1012a2f245068189026200040e14095801a34641fa800d1a3204c452940858526342a01ac1050202039c24d402f801a346402c8cb1026200040178bc9006a070c506943308be018a01ac02f179201240068d19179e345402c8cb1026205c40c3818d031631fc68e8d1300de0984a198d0f083a02f413b8d17070610dc7b88fca805f04c483780350aca009c0e7400d801a01646588131005e41bc013886880c700f46b980391c7500be006805919623bf401e94331792018c0988001005e06246b98e0711b2070a031c00d00b232c40008b6d026250cc77e842321620624506402f941a2f22006c02f001a345402c8cb1141a2f241f88e26805f00bc0988059196206240948019025a00040138081038100be02c8cb1031204c475e89c500b232c40c4802f001a34540988001008a0704080836b05722a9a017cd0f001a34540988001005e42cc262402f801a3454013805919622f2411680471c762832006c131000200341e983d907ae2f2468f80690456005c6878c6d01ad00360068bc9005e3032006c0370262000403483f71a3e018c606822519e200c404286c10e32430400681ea810b00c405c86ee810710d42198d21255e3472031c2bd1a3d016620d82bb179204c401b80e1000b009c0804003804e0412000c09b013a02542fb800500b2303406380010262110c15c803d01d1000602c8c0d018e2f2402480cb1a1e000468e8005196205e40418d190a86000c2198095096202c404e8f47018219cc33c8d130d7a07e40d78c7f053a21d202cc0011a3a001465880831a32150c21984b10162115c3928681010a00146588003013a0594264402f9e5e4272002c09d013e02845ed8c0d019e2f2401484b10162428484e400389be000c0028c7f005e30340b28cb1019e0354a168095000a039400090cf01b500be00080950bfa001486784fd0136039401e93b9082e497a002c0831a32000468e8433012a0274077884f02b6344c18982c1030a342c0028c0d018e032c0648bc91a1e32c4348854306ba1af477581310885001604a884f1a2603bc04e815b0626342c0008d1d030a020c68c84330162001468780d501a232c45e4804903aa4f2a002c09501de02740ad83131a1601c44278d132986000468e81850106346405880051792033c6588543005e0d740d78131006e1a1a002c0831a32000468e8433096200a49eb4003810634640008d1d061a00146588003181a000413c8d1c800b020c68c80011a3a10cc04a80b1013a150c0bc80591a26001462680630a3e1c2435f81ab026a346a031c00109e6347202cc0011a3a020c68c802f035a0d7468780d117924b7c68d402f800234740418d190a8610cc25880b127b21afa001c0831a32000468e8433012a02c404e80c7019603245e48d0f196201242a18003000a344c1ba835d04ee06b435b93f30a322012002c0eb02f236fc175849d024e147c09887090d7e06aa001c0831a32000468e80c91962150c06380b1189a5204a2b86bb0cee0162000c0950962020c68c80b100060ccc6588175000234540028bc9061e07c401686730cea19e435286810d7a018c63f802f21e64b140d58c0d0a7a032c16f8d0f09be0d740a78d1301be149a017c003244e00bc6068333007a025407280011a2a001418784b101062f240f886730e2a346404d84df2186345c1c6925f1dba4ee2031c0011a2a12c40418333000a0c3c5e481f10ce61c5404a8d19013a03bc0ae90ef030100be0008d150962020c1998005061e2f240f886730e2a32c404a8d19013a05942508c7f1a2e03bc0ae84df2185001600083331962025404e80c7181a00140b28c7f01de0dc40ae80371dba0422002c0011a2a020c68c80c7181a02540018333196205d4879867f0d4a00146df884f244e313448c8c7e800b020c68c80c7181a000468a90f30d0a1af40688d0f012a000c1998cb102ea17ec2fb84b1016202745b68d1306ea00141ae8063123e06a4494869d189a043c47e40018002346a002cd0f1962344c1ba8f5e800312f45e480c7181a0344687809500060ccc65881750962020c68c80b1013a15140178165094231fc68b93ab08621e9417f8313000200147928d0a805f12f45e48511070a00ba288c0831a3214441998cb1012a000c0ba8545097a2f240638f53181905d60bb81751a26149e6df8c4c805f031c60680950bee17f404d8b6d005e33c407292ba8a230ccc6588003012a17ec2fb809d16da04c409a8929189912f61998cb10006020c68c80a1013a013c1878527189a05d468d8545070a0f241f780590cf219f435e872b0dae144468b84a1097a3032288c0831a32) (ReplayFast.packedGroup 6 0x4e3c6588e2717924cac1f183e70107346468f843f1c45014e003853d001a0302014c41f0251002e014800d07ca1d92003c083000e0004005841d0119002e029800b01362f2403380028137303406180528107020c04d8c0c8107002c04190d100a62f24061c3d3001a400a04dc03d0016020c07080da8107001c02983f31a2e020c68a805307a6346c04d803d006e30348458bc88137313400380530016026c24e849f1a3a11041fa80c324920512061cf1d118630441e8409b8136031c029409b9a3e210462680831a2a001c02983d3001600340008bc9005a10fc04886730d2a379c63f8a49220a05140c393f701e243f46c084b708da090c9fc40919792003402b4083800e0fb402940078016346468d80071a2a011404185451962381c6268d190106346c2a28cb108a6024468e844b018612749244083800e345468c80530016026c0938c4d01d210c468b83ef07e201ec0418234824f011470340e98122347404d80e9093a112c92440e98136030e0488d1d031a001c68a80451a32014c0068001070a0fbc1f8844b1a3e2f2442080bf015e09c47f88c7f01c603c487e824d0049026e02980c71a3232c406180911a3a001c68a804500a60f4c0068bc9024e303404d932b01d2051433e81970e561284094d3e31a2d049e061800d00020234075c41f1a2e10c479940e9818600340148c2a812334642198d1b0a7e001c68a804500a6002c0488cb11c0e313407580e907e22f22074c3d3001a03a2075c49f0306003434a874f10a2147c63f84df27ed03a605f86731e890246029800b0122000c0ce902e8137002c0068a4904ba215a048c0071a2a002c0708058800f346c68c805307a6002c00680911a3a14fc219809b1962001c62690d1179203069f392bc800f05e406184330a7e003424f80c10a42147c26f800718fe4f6c4284007801a038c0ae845703221c9c0038d131da20cec08a40c181861d043948456813734640488d1d0866346c29f800d0002026c626849f0182060c63f93f7030e137c0e1851f02861d445e48677257903060488d1d1a36346404d8c4d093e14fc02983d300160034428869f1c4a1d0c33c84db257a2f240a188d68137000409e80c081230244658818d0136050c99b409b8002024465880e9189a063468c800d17924af40e186730d2a1c542788c7f1bce127404d40e989564172048c091189a065c9b6409180a602445e480c780ce002c0014091821a0674005804f028a000a029c00b1a36142c0298091237e3eca04dc53109be00345e492bd0ce61c548618d17088e492492d85388123014c3148d1b012234540068001093a400432b8e011a320f5404d8bc9257a19e438b84db0a8a32c40c681c68137346c0488d1500a600047008d1907aa389c07440538c52346c04880011a3a014c800861d0c82190c32b809b1792389c01b8069027e32c42578541237e12149548ad68137127468e8d1b01223454006800116da00b41ee80b91962026c29f8d1913c22134758409b801a346c68e849d0122345401683dd017232c445784db027a1cf462687630d2a026a05cc5411f9a4f82029cd1b0122345405c8053196102e6713905d179231341ee849f1565014e0488d15001a1b6c68b8383086e02e45e4802d07ba02ec029866f0ce6137c38a84068173002c45e80911a2a04fc5e68c4d1a32127c1ea8ab2812301140058dce80b3009c9db400b801a12340058d191a36024405c8c4d01ae03ac5e480bf00b20e1406388af01fa05144e4892d033a03dc26c873d0e2e1a5433c8de726561b7c884816681ef127424f83c908963472063c059070a125c0058d1901d62f2405f8d1b012202e462680d7001a00045b685450a7e32c468e844b031a49bc1e48e29093a031c63f8de71c4a19e499586df181a33c403a82552922070a063c04500ee038c86490cc80b303ac5e4800b1a32346c04880b9189a035c246800d1a2a3b7495e86730d2a01642a280c71962127404d4059801a4af433e872b0cf21c5c26c8205093a0162075c00b1a32346c04880d71c4e346c68c80e99962151455f40d787aa0f841f18d151a3e2f2411584a28173024468d800b1a32000405c83e3179204fc95b40b99a36002c68c80910132347429f800d115e04fc06b8bc901721b6a04cc0991dba38ba06bcd171a3a326c55c913b25c902e668d800b1a320f8c048848d001a12742558d1d0a7e22bc26c813d0e2e057c658409b9bce4fdc63f40919a36002c68c8091013602e468a8edd001a0fdc5e492bd0cfa1cac06382051a2e4c6c2bf8d21086a1d9a063c5450a7e32c468e844b1c1d02e61f780908137002c0488d4707a63464246800d07ee0fbc5e48d151dba00b495e8df70cea345c333809a8123347c00585d71a31016636d8d168017002c23380591a2a024468b838300161234006800107a60234606803107321c6c33e932b07ea2f22048c00b000210f423640598016000476f400b800210fc8128b6d1a2a4b0c76e85f50bfa11ec46f93c91792002c7178058801711ec6268091001632c204dc3830731024628e805990223472017cde718fd002e1e98d1b091a00b49f086730cea1a54333839900161d8424f85311a39003602c8cb1001a34640178091012b10fc89a409180b232c404a8bc9141a417401780010262062407081c100720cba017c0591962)) (q (ReplayFast.packedGroup 6 0x8fc06d40e988065002073c0d714fe039c0ce8c3f066a28f43aa40e79276288422f80d714fe14642868c3f066a139a072c93b142a288206bc0d70172027c0138cb31442036e74389ea81af02e404f80271966288406b8e8713c5035e1178ae123122762063c039142a2bb488e8b068187516c4ec40c18a2e286205cc02712a625f43de809f0172462489c8d391316132c4c28971132618241df898f0b3242641b689588173009c4a9897d013e18a405c89590c1e4264743859f05f228544b840b980222b5204fc0911136009c048887f13aa27ac26786091cea1dcc3bd872f0ea63c4c80d848f092627744ec8473072e3a5c3fe89e2813711cc6824091859a0412046c24b0fc60c848e9896d0656014c47485c703ce0232029c11900a50236519808d1dd218bc51687711ba63fac518408d8b3217642c08eed152d022e9bc89e8810b02f411e40838662095a029c2571e1e1df4389916680970fbc91c40298a0e0c0a006c17b10c5002e04f828d26e9001e4a485308007004c1648d53011500060008007001634540018c4d01c2003468c802921a22f2404d8053181a10cc2188075007a3ab49dc8d1d1a2e381c08184ab071a07cc36140298a0a217424d8edd20ba14640cb8e9e801b002c68a800716da10fc00680290a0a217424d85f50bfa4f24a268bc907a600b4048402980063134070800b1a2a346c8688bc907ba01640428cb0801b10fc0018c4d0016345468d80070a7a003433c8717009600a41e4849d10ba43445e483dd09b6002c68a8d1b0006313400383c910ba43445e483dd004e04140908a0e8053002c003838f1f1200a2025c6750cce002c68a83d307ea2f24016804b07020e6a025c3f31a3e21041fa8003189a03845b6804b0bfa17dc1a9404b8002001c22f808d181a0fcc68f88410cf21af433b843f0006313429e800d009632c49c78c7f0abe020c2558d670f22188c4fc40838006313400394b504e203840c793310abe00041f98d1f1082012c65883f51792117c0468c0d016601b40248d1d0ac205e432186590d1e094421d91a3062a32a4690404b887e062482e8f810d5604f42aa85590ab60a64256834705e9000e0058d151a36001c29e800d0002012c01080e318fe020c0018bc9005a02e468c80910ce619e434a86bd1bce214407b8d1d08be15540468cb1271e303205cc0031792012c0718c7f001634540068b6d00a64af421a86731a421a545f3849d1bcd000e02580070016039c7c480030172019c003800b01ce3e2400181430a32112c07280210026006400f8b6d24de29741e440b98096039401080130032007c5b68de914ba37ba041c0e701ca00840058d151a362db41e983d507b6020a025c00b1a2a346c003804b07aa0f741ed8d191792347c01b80270212141442e849b08fe4f92025c10d0016001c5b6804b18fe02e40608bc9006e009c08081090a0a217424d85f50bfa4f2428c844b00ce5132060ccb10016345468d80070a7a0034000804f00b2051433c86bd271e303403a803d1d5a02340818d55020102e60058d15000e00045b680b91a3a155c0c685550aa234640608bc90136014c60684351d5a02346908a251d9a21dc9dc83c30eed030601b8143000902e60258c7f1a36001c29e800d093e214434f8e250e8619e426c848d010a2f240a18002810b002c68a8007001a000495e932b1a3230342ad8ead011a28949dc404b8096002c68a8d1b0186347424f818301724fdc0788edd0182050c5e480851a3210cc029408581e2002c9fb8edd0182050c5e4800705fe137c0008b6d087e23e40428109063e154a042c271000e14f4006803d00863034678806d265602cc339920f0d9e10ec7dc80851a4102e60618d1d1a36127c086800b1a2a001c29e800d196214640638bc9028a00b402c80b90cf21c5c26c848d0182040c0b08aa500860c0a063c03707ea2acc42e80da818704340058007032643bc27790cd11a2345c7c484df0182030c0a2803701b5030e0058d15000e14f42aa81431a3208cc5e440c1820a040c021874480b300b49f0400b800e002c2838499008a0e141d8402f883e0232014c02704d1002e0228d1b000e14f40068001070a002c0618bc907e201a47138059027e123462680f70052346428c80d709b22acc39e8dcd0a461a54468802e8053030c5e483f11a360e14022800100d204fc62680f7001601640038029181a389c65881b101fa00345b68de9018237d474b854f0a5622dc46882ff18fe05947de40c380523034006858881830fb421f800108d5026e0068d1b07c6400a014cd1b001a2f3c68c809b179202fc1f1890f0051026e5e78d19070a01140058075004a00040468ead1a36001c5b683f11c4e016449b851924f2125c93780d70e76494c171814c80170e140228d1b000e14f40068001003e006406e80e101c6313463f817b001630340468bcf1a32026c07b81130d3e1cac0148bc900d226bc1d74029979e3464000808d1a36001c29e80bf07c600a204dc00d07a60fc45e480bf01d5002e0708c4d01c631fc0bd806f009600641c28d1b001a00045b6809b07a60fc41f783ed1792347c68c80b32656002c33981650d2a32c44288de71a3a12740c6844b17ce02bc69082711f29026e0708c4d01c631fc0bd80e701ca037468d80070a7a00345b680f702263b4471286bb0cf2) (q (ReplayFast.packedGroup 6 0x5840b9805320ae3f8c7f28be507ba35f20b9c5bd0cae396c2f991c11d8616ca0b2c3cd079e008c0fa41618cae396c2fa8e0302820b341158223045200040fe817302f205940b041798cae380c800820882e7126c71381d082cb0ac416886e90e3a014c0a086571c0616fc2de822b009e165c800816509662c9403fc6571c0608ac03f84a901ee1104435416589ba0faa0b0c35b1aa233f471380371f3a07446668ef70936441460e8c9902ca1e020a0d1c1165e195c80091c11c0605042d38b21131e2c2c0298c27065612e443341418cae396c2fa81411f12380c8e090010b4e48e20a0d1c10cae396c0b08ad90282470432b8e5b200239e49a9898712b601fc48b886e82c32b3c9a9897e80ff03dc32b90011cf206f43618e5b0be6470470193530a0e01fc0f8822b0c2d050601391c113cd03de0de86571c06400473c85610c9207441158f3081e3050406d40ed9e16296a065d34d15ed001e003823d0a2e03b407b80cb02f203c411f8789146a090a078c49d0a7a140c208895700fe0e942fc81811a0a055443289ff152d032e0bc80ed01ee168411e90410ad60bfc0788411081a4fec5e58a6708260fb406540f181da03dc2d0861b047a070c2b582ff0a2e127429e853102c2052c7948fcf0e8e16f43ad90bd0b6a447c16c83930c6e173c2e586571ac6228c12d821f01e105862d0861b0c6e195c54540f781da0584126823d038612740298455097205cc2de80f6849b001c28b823f0f1228d4a308243952e39e4516423f800e1d1c7948b1882c303b4300823d05fe127429e85030822058403f85f90bf617cc6828a891c02164c49f41618822140c300856b0386186c4c185fd08fa24fc237884d104d03b611e8007045e127429e8b2d0ad605840768503082209f44c185bd0bde17d42fe847d127e440c228817281db08bc28b8613093a14f40764161847a001c1178b2d0ad6145c309849d0a7a08fc076c53104861e243298a3506560bfc58d8a2f0296188c64a8b8702c252f40764243845e1d1c7948b1a847f41042068990800f08f411782ff093a15d42df91f504021e243c680530dca1d1c3a98f2907260a7c0038af70b262c6a003c2ff000e2b9c46980fd1e162772003c53d0a0610447a6807f0bf217cc6829317000e397454490fd089e39ec4b28cd9150108f6121823f047a09348e08ad8847f08fc126c17914f108fe11f91c1048708bc56d423da3ea1e2c3ba823d15b647d43c687530f1e1c4c28b90df14f20cc41b1423f8c2608fc1218aa10b7e47d4a66878914d21b9401c8f0b138d090e1008ad8847f24d4100892a847b184c25d8a770c59080625c8200847306cc949423388aa151a047c6292642023a106c1190c5d081627288f2840311544f241f981f603d41ca8dd7057d049e32a812683e715ac4cc41f18a0e26ea0f5c82b11b507562b9876a80b30f7402c41cf8b3e28ea0aac01f02a9070e2e293ee83634c141a741ad8cb2225a0d5c1cd040106a601e8b0883134aac19b418790ba21ca0c1c571076906062b5883a82ff0f4c4c0417b8c8209620bcc1a508e9053e08c8f0e80a70534505805314de00e44e58ac9029e2b1c08c81791d0a291a0a7c14d1416014c73c8a6e829b0b845078ac700a629bc01c89cb029e0534523892f0afa25c454f814b13fe2aea0a7cac90672291c0a6c05314de0c740a682e1141e2b1c4b88a9f029e27fc4a68abe829b014c537803913962b2430a8e5f0dc625c46e98a351cd6193c2328a4680a7014c55f814d1416009c49789cb233e2b22029c14d141e2b1c02989710642053e5048a9e829b05fc0bd40539592291c198814d029e014c563414f829a49040bd814d948e282c0a68ac912e22a7c4978181158a15ac29b8abb029628dc0a78abf156602dc504417b804e05ea0c0cac91efa1e3c013837f139505ee4e58ac9157e25c454f817b148e257c497417b86b62b2440a82c106420c444d0824b1aa60a1c55d832b069605ec3f18147158e48343008ab306de007c0098a5d05b905fe4b88a9f02fe291c0bc832114122b1a0bfcac90662014c9208ac682f30b040bc817b95920464304862f0ee2374c1958dd91fd616f451c417998b625c20bac6f90715059e30590e282bf0cac185833c82bb27ec4d0415ba90e296a0a7c339241904b672f89ea81b70e8c6a3845f1f12036ca0e847d1d5a3bf473e41298b3e3ba2093c6570659044e27f8fc6821b126c2fe847f06365242081c081153103de85e83c88173412423e80b9262d03c6098890a8197140c85484911dee032c11840eb910229b2073cc4915c5036e7a6853a81af006405740c788ee0832060c60310ba4a2c23d8d4707421c8c3b640b9807a4562046c09f01ae023407280c10172009c89c899a8173027c05c808d01ca04640608cb301b62c94063862713c5036e04f80b9011a0464659815701ca18cc3b986f901b62c3c52a80eb105e039a075c6090b99039e28688111a0a140c20885f9091216e427c81f30472051c62289d881b7027c046811901ca516c060c0b9011a035c04f8ae119562be465980c115d9023606b808d142e030e69c8a1c811b02e40468a8115f2014c19589a112c9023608c8027017218a441280c314fe24ec5108c3f096a1b4c78789d92052023452a40c3a272030a06bc02701ae183c07386310ee61df437287131c8a) (ReplayFast.packedGroup 6 0x1d2c42186fd034e0c8450487a682d7044c0c0806f00e601c429e816b0f461ed43d6818719ea144c0d1874d0f3a1bfc0d382c10496316c1a08d3482d70604089806f00e601b401381d7106e203c3ea8c1f034a1ac40b58e4b08ee11e44148833000a397c3f041d780de01cc0eb8c1f0d5a394c67a81131069075e089818100de01cc036880119ea06fe3a686b502d9044e0df81130fee0c4440e41bf82261ed4037806d037e43a408980270fa9044e0c0880700de01c408987b1183e1ab47778e1f10360c443f741878c860c9c19080b703ae061c3cf81a70f561bfc1744187908606040378071183e1ab46e98eef1c3e1fac78291b9030d075e42181810f8a1f943ff90e90dfe1e3c78294bb030f3ec40c34113908618040c0806f00da044c3d188050caa13fc64292b50fca1f1487481bf8dfa1acc0b64113908606fc1908311022620620dfc7ef00de01b40388e1f0dfa1acc0df816d0f5d06fe03780711c3e1bfc3c78f7d107e210c8758e99037e1eac30983070b7a284a0dfc06f00e2387c37e86b3035b01b40b641a7830201bc038879f1c3e1e8a0d1c33500de01cc67a8f0d2559061e3ed83310fb1060603f884282f3092c4cf82ef195216da0b9cc071b86051c20182ee829b180c5788b84821f0d1c53a40ed983e1e6a03dc0ed13c501d602291a712de15b2031c06300f605844408e972516217400280b708f6180c03a86210ad6170c0a6924d225a3494165407580c600c4761406382c200c4002817300ea021c03185290a5602bc44f86350be6202c013810e80c7058442e8421006211ec28c8063095e384c310821682e7058405b85050c0610a42a7850502c210a4945847b1bea03840c08fff0b7209240754161806251d401881611c4e001442e84691dba15e40298fe509a22b5a0b0c03128ea058442e894301f23b7407e885d000a0c0ca6581e705aa1b8c6e981bf15ae2b4c56e92ad14210586018816100a63314a3a8cc107aa331a0b0c031294a119a0a6c1d7068504ce05b87f928ee00c61df80308247351c56d40318062009c6a3800515b6273c71a909b142100c6018861d07de18ea018c02701e6048c021810101c22b8c099885d038a0efc6a380311bde093a018c13301e608ec320920910ba07141df8edd1a8e0f4c6fb814d07ee159471a8c1b199636146c98d7b1b1a00c42a287a4829b351c09180f300860404070813310ba0c12099c02710ba03cc09180430202038c0998c0f047600140e8837d1aa6281a099c2a501e6048c112804310ba351c0e28027020203841274123847619049048d47048103ce7ff80f31dba351c1db94910ae6048a079c39f01f6351c07a818102661f9c012807901e504ce1cf8d47016e180c12488870b7203cc20a8a030c420c02091c24901e5045e0068100800b006416182c5022e001403d838d0049001600280190bf616e403c811705860b14012932f078a1742002c11700320b140024117808a010c01e928b022e351c28482f1085a102c13a4117808a022c021824081e716d408b85b881630b3c4f14019a0a600640c0847b008a010c961808b0481006623d8123001a126c3208019184e18940c34019801a217409182c508f6180c312904f1dba112c00c8aaf0b1e081c17e401981620b1423d92c31dba048c3128df7209e112c42e808b003e00640109491038a0efc07985b7029a06647e28065117238d409940f3a1ae0bda058c2c508f6048c827844b10ba4b0c00f8019004252443018e2307ee0c12045c23b0c824002006c0f30c4a0fbc00684870ede0fc41dd808b004e041424c80b1058a00640d6820f261502c6091862501c6003494780f30116009c08283a31bee0fbc98384870ede12bc00f83bf01624c2412040b18c4a038c9478123058a02dc2bd82f71e96333c2db400d81e6048c31283f1003e0eec24384af07a6022c0718161004e041430183a309324c2405b817326421a643128123058a0bdc0cc80dd093a0d1c5798f91275a16c4058826b198e2f0463a800d188105ce079808b02460fc4013810507461ae445c416181e6022c013810507460c0c9908ada80b7069c02d414d82460b1470b40f38116009c082849913561b52028c05100a5022e00f8019004252440d182c5242e053409183bb00320b1410c808b1ab24bd41a38a708117048c00f83bf029a086431283ef27320fc424383bb095e0584079813101c60b1498489012486083c05b832b033206745ed890b0232022c4a582d50dca1c346a989d106c2290a0b0c1e7029b0b140918e17138a008400986cd003e0064312834508964b8c0ef819918b202bc06a82368283287c30c8b128257134c22a8cac821f2b8c08283cb24de11ec5fb40f7889a22b203fc02702c239e44cd90df0cae400403f816113b101fe095814d02820584087887f0402278c03f80f6825705844f5410fa1be04c40b086572382400473c89d900a6043c260812a82c3437c0b091c10cae400491c40f78cae400473c80f7037a1b0a0b0ce7902c228c473c86572002396c0a0816121be014c50e8201145228449a9895882c305040b985bf0cae437c72d85f502c2181c2f985f7238240040298201105e397c3718ad11ba626144bc82a90c9e39546354173a1be014c32b90df02c24704800845502e612e482b8d8882e7195c8008b0e82c3437c8e086572002))))) (q (q (q (ReplayFast.packedGroup 6 0x6c1df81110c020532063c00b003608ac1df8b89078e21044dc823f1082014c301822500ba21346e78b8300e70f5c5bf400b80e617c432380c7001603640e48b5711f506261138575167a00045b280bf1e8219cc2bf8ec920e22e2a005c01b00161694029822b17062cf41f18b848017006c1df80c700364e4c48e800b055a03440c4805303a62e645a383e3173d074e029860103b507065c48b8307ca2cf2005c5ed0bd602b40054189923a4e4c2f685eb01b23be493382ac818f031c0398189033206542f585ef095d06261508356818f01cc063412598b62572063c5f118b623ea039c073024a006c2f585f10bde084c0e9934480e717ac2f8807305160a2417a4073803617c403980d50426485c0e04073803617c43008213077e485c0399381029901ce322860301b23d6c053893908d5006e103860100e6006c06381ed047e08ac2d4820d031203540e34189847e083430186050c8a31641fe93b90312180456d41ed8c0201cc113801b042e16a4088824304810446322863f26a24d92063c60100e6089c00d8217045608842d4863f040e031c18191b526a2090c6fd40c78c0216a42f88111242e031c5c241118c060f4c2cb8b6500022cf4088802b039a1dcc3728b852242395c02b8e5f03d9081e2f6927e8037180c302801b0209031e30188d68037180403982a30456088411385a904723ffc1dd801a80e7180406389c31712031c1038601165a17c4323823d1f822df49368073000215dc5c5844d1bf108f63008b2d0bda02a40558df9171615dc1558000840f093415082a7047a40242f585f10bde093c057812526de4efc10382f6849f18041dd90d4849b18040638990847b08f411f4243854e0a8457742418c8a18fc6fd8152847f180c3028104847b18045c490d50bda4da49a383bb1eda37e42da42258c8a191c48240c7a01208945c485ed24fe180c30090d5018e08f404f85d70b964da471a914d173508f6302932d26f2462459040c78c0617b493f81190c0213b499690d50c8a18fc2e48fa9089202ac29690591632031c59042258b322e22063c0c703e1086e0e6866317e9086630190d0842f191c8089392841b4d4494942099cc23df2035c51300d508067748a1083fb278c5148b210b32426a0fac2c7121907c651986310c524c720efc08d12e9059e0f381668213316408441d78606079c37289cf1e06292a0e7c1e7118d06fe18181e7139e3c1c508416782ce2542088c0d7022106b683c8e5e82cf3c0c4b040d782323c3c06b820d0c1a2c3a06bc0d7000a0464787899281af083430581191e1e2cbc06b81190c663c3c0b383bf0d2e109a0b3c1190c663c3c31483bf1595035e06b81190c6608343058f0f0c522b2c1df8b2881af0464787820d0c1618cc06b88e7077e109a06bc659041a181c0de930d286e00dc0df8167043606b410f92f101a64bd406b8108837f505c44841ada61a159c10d802883030604856401980321a4a0d3c01927e5068e00c868a830f00647f741818032197a0b6c0190d1d05ae9a18b2c82cf0a541448374829f13fc17341138b82500a076cb3112962c8c51b8a6280f30a4403c904d122501ce1448dc505a501c630a90f880df2bdc036c4cd00a501ae62d824b0656305ca344019822600643b981bf0226059c3ee80190ee6183c3178599107e01ac3c487bb25aa4654423406b908e00643b9811300d63c3c037807102ce044c304830700321c342e98f2280d700643b9811302ce1f647878789228e1c342e9922e8033009c3dd806b022601cc0f3806d03ae03b40a7820d058220a43068019106503b603981e70f76075c089830302ce0d6c474407380e61b940d6407380d61b94089814f041a37243ea406d80e601bc3a38bf3091a1eec035816706b6044c0e781df02d620dc0a788e880d7009c036806b0f6d01b60b6806b00da1dc46e986af02ce009c0c080ed13c50606125816706b6044c31480630f961f5430681a306560cd44d087be82db009c03586f902ce01bc03881a680d7061c3dd81670efa1c4c372806b049605b43f188b303ce0b520b6c6e502261dc46e9806b02da0c0c0f38043059e0abc6a98c5b02b20cac4d885bd1886211a0b6c11302da079c181416d8dca1d1c16785e700de01cc274883480db208c0c087470d5e01bc039806d17e607c40ef816d0f5907c603786af00da05b43d341df8622009c0ebc1870fa1060603786af00da06020e7c3030225069e3e08e1f0fa9059e08981a7039e059c41f41cf83ae069c0e78113108e3c3c2cf83bf141d073e089880703ae069c4168dd1039e518c3cb8a0f0b1a20e20ebc113034e06fe0a78846830f1be4357806f00da43a40c341ad8fba46443e8416b8e8e1be4037807302d606fc87481ac837f1d1c37c87e921d205aa0d6cbf30fd905ae037807302d5068e3288feb0345069e3d887730d5e01bc0d641a38b7a4d0c41f418782da1e7a0c0c16d0f3105ae3e48bf30f9904ce08286031b0d044e3dd811300de01cc0368181106e1ed40998829037e2fca099c84302d6060441e86550f6a044c41b806f00e601b42828133106611e40df84e8830305ac41c8113106a0604037806d037e01bc0398bf309d6061c05b882c830f210c32a86010c9628242828816830305ac3d781811086195408987ad00de01cc5f984eb0f521eac28281328303) (ReplayFast.packedGroup 6 0x1bcc3c78dbb0c6100b68f2817d0de216f40ba401b8b32006c33091e502fa1bcc2e98e8280373cb437b86ff0ba61e3c621401992ba27ac54d8a3114ca16642ec86f706be198438786f323c9002e00c80ff003200ec5c180d3001600b40298b85003610fc5bf83db171208a40238a1320ad011e5b28019170a0f6c5c4822300020734098800b0bda17ac2f7849d04322d4c257887b16fa06647e285b48077014c5c283d500362dfa016cb850032191431f86010c060b5c578401b8032180c9ac400b8032180c00d8b830016014c01683d726b22dfa016c00b0c024fac5c4400b8032002c1fb8b888017002c5ba801b0bba2e0a00dc01900360ffc034401b803600640168b7f007601ca016cb8900a60f6c5c2402b87aa014a00cc0191706002c2ed8b74803300642cb80470055006600c804707e600ae005823680330064023800b0c0200ac2d48575005a2cec59b8055167e15fc2c28b4916722e5c47f86c7166a1c8443c805680ab2cdc5a1800b1676014c32286470c02180c1d58421127209bc59a805521ea116c231817f0d064d8c77a80af172e0a5459c402d808e014c0168b6907ba02145b3402d810a014c300802b0b5215d42bf8585005a0f742f680d1013a21e42d9402d80162de45d08b71035623fc3638b4d0e4221e49da8b95080a2e42015cb47012e2e7a00cc02d008e180c01583f300a6006459b8b6907ba02f45b34019805a011c01583f300a616142bf843f0aea180c00c805908d60eac06680b501a3002c59d83dd16ed0166029800b0c06016459d83dd16ee02f61c28f6280b300b402985750c8a180c02c899d078a3d8c05ac09d07ba2ce447f8b34813b2dbc47f8b4a80b321e42f685b280af10145a04019801600b4023802b07e615fc2c2857516862de45c68ba116e2012405e827720e223fc3638ef51d662d343908879276a2e545c883830872101c0c3816d0032137c5ce817116aa12ac7ae405580a6180c9ad93608057002c3008603168e2dec5b58b8f173e02f4015809707a60efc02a867b0cd2015c2d68231067e08442c88b631776016202bcb6b0056002c5bd80bd07a6015433c86bd0cea1a0422f800b16f62e3c323863f013a50cc1bd805716c502765b5800b16f643d45a8409780a60274042c04500e500b60168047016a2d1c5b5800b16f62e7c6f9809d00b203dc0428b7280b3002c5a38b7b16d62e3c5d18ba5017a00ac13b81850876068a016c5ed272200b45dd85550016191c31f837713bd00b600580b516f62d1c02380bd1be62e4c0168b6300b219ec33480d080b3015402c809681a3002c5bd833f171d02d630083f30b51015e09c80bd0c02180c0bb835d035e2a0429e84c701f100b60168b3f00662cda023c05716fe011c039c60307da373a02bc05700162dd45c580730ba62e22039cb3d07e60474029406980162dd42ec8b8880af002c00d8235052e164405a401b8c020fcc9f5400b8036002c06a805700a605340a2844d1e92036459f40578016051400d91c5002e113436d828d0c8a0344034807300ae21ac4ce825b1db101ce5c1801b001605142268f49029a01cc029414d829a08ac5c4414d81aa2cf20a2c5ed0016006c36d85b281ab006c02980d5023b0f745c240d58036191400580d5133a4ed45bf40d58036180c1d58b7f0036014c06a90f107b22e0a06ac60300360eac06a805281b30f6c5a140d5812e02761f383dd1725025e5c883df173d00b6016802b16cd015e10f822b01b2015c00d800b0bda17ac3238efb0db610fc82b8023002e1654034828d269e44044908ed9096e49f202bc00b014e006c00e83c88037402400d8221013a015c11f800b0c8e18fc07f8f31047e015c07f801b044e035404e83d3177e025a07fc067047d03562d2801a818f288407f409d840e006c11382210b4a08fc033805707a6002c063800b0c8a17bc0a28097032e063c0ca811d0299025e0059125013a0b845ad8001167a2d945c280bb043600ac04b828317163be47a58b8316ba0d62063c6450c7e1584361899502a502762f585f105ea449202bc0c7047e04c400d83d30016019c1108227167a00045b281cd0056015c3398ec901aa2df40ff809c81ab03542f6828b1fd2444c44c8b56818f08fc0de81b30bd60dac098801b07a6002c32285f10bde2df41fb8b3d0442089c17a800116ca073401580570ce63b240ff8b531f6a14bc29880c6813b41745a9401b847e006c05580a10bda111200dc01b0bda02749a38831013a019c322863f13da06d492d8884822346d456d409d8c0202744f689910016180c0ef409d8036002c32285eb0be218042f780a9013a44cc08e8b8905ee04640cc81d90a1e2e1a04ec09d0152006c00586450bde04440c58fe711f2053627b88110299044600d8067001633b4088414d8be2191c5be8b8725122572088cb7d0be2191c0a2818f062e257200dc0670016191c31f8111137206cc1bc83490b1a006a088c2a30c8a02ac0888ddb1971044600583bd0c8a17bc98d844b09ea031e4088b8680370a941ad813100161914323863f0bde26e40d983792806064427b881116c22d145ac86d103522d3a005c00b0036031c0888221171221040a683bf1586089411f414d83820efc029411180360f1c00581111ffe26e2088c01b077e014c063800b014604440988225109a2e0c0c481c08223)) (q (ReplayFast.packedGroup 6 0x3c400d805711c1006e021805101e20e8c07d803d0b56100c00d8509093611cc7a680131a8e204427187491c9645ba021c0fd12a600f628483a3255623bc0788d4700a23d341d180fd0a12126c2fc84730492221c2dc85bd08062044009803d0282138c3a5878d0c9e2cc201ec01300e6138c3a4874b1c961e34848812c80373d341d1803d01b63e244408321282238c4240801b0eed00f67a68d470a620e8c28492ab00d2143c01e804311de38c44c8404380b60714664403d804e00f200dc5092556006c32e403d8a120c7403483a300d600d4021803d22362642035c50907464aac7a6810c80d3002c2848f4d00a2351c0349055002a20444818a29143a28140d2891480d3190c028850907464aac7a68d47003623bc47880130a12204468380750ee61b943a3802700cb341c4538e4308a2109420184e31b82179c4ec92c71195018ea318e5102e5015e4f48a2f16462c34350894a80a3015c06b877b0ea61dcc37281190a120e8c95580271a8e018c228846108b2117c02880b901020194009815d00d2009c03d406992362154683854c80cb015c031845f08a2035c3bd87530a120e8c95580271a8e02044a1898b0a9a135443640639a8e0e8c2848425081e4aac200806500c63962032c03d1bad018e0058d47074616946718623042615ac53d4057804e0e8c02880b900a2015c01383a30a12351c031803d0069018e98d842a80af002c013805103c62b8c6a3850907464aac040932105c20f4c2ba856b0c46084c53087a1111e14c42878043007a016c0e28bc7196e32bc60580b30405014628483a32556019c40580fb135e126c440805104160c2479090db1d5a16ac200840b1eae01e42da40518746351c03284612956255201cd39513f651c2014c0290072011e00a8a04807300e44ac80290c52009c0288053002a266c518804713ee40a4a338e75145212fc0318a1c808f005451886090fbe240c314824b008e28740b0806311d20c443f180431452004c8e9806a808f005451884bf21461dcc3a38179008e100c5088147062213ac00940518052014c0138015133639cc50b4039802a00a60298057005201a401c88bf00ea1dcc87b897c807301a402b862900a600e426b888d00a2426a01cc057186a00e402b8e750ee61b940058505288a45ba01cc05700d200e48b280750ee61b9461a8f0b1d0e004c51489f7239a144c18e85e7055e34c203ace7525f901ce5188a29045e2872034c06900e600e623e90130072220403a8edc80e701a4029807326b6053c49d407380ae3a1c02b9139142d01a6034802900ae014c04d84cb12f901a6014805700a601a404d8073097e2872034c03900d206f432c92b90052015c314885d180237ac7ff922512b2426c31a90d481373a1c4ac4069802600a402b8053131613447438f19146100e64ba802980ae00e4029802900d20c0c0f381bf09a204a4514406980ae00a4034805326b602747438a31142e18242cf84551d36286c336850d0136004a04ece87145101a6014805700a601a451480738b3e426a034c05300d201cc78c801280e701a4304805308fa4dfc74d406980a6134461a80568053015c029800b0b3e1964192864b0052079c283820080af002c01c80531336183c02b913f0ee61cbc034832500e620ac1d689d5203a004a039c99b0c1e27ac4f18e9b0a1a145c28989d90026120c68289ce80d300e44a9405789ae134443f89e31966254a02ac4d300a5007e2de85bf02d5004e4c480550026007c32a8b1a803f004c02b801f1516015458d801314ae01a440f8b1880d3009c4ee82091639015602a807300d2035c58e90291312025c1fc8a56812f1dc43be8dd30e26459c62140859102091a02bc05715a501ce00f8015144501a600f8a8a8027007c545805500262c544a08b1d034a3ebc52b4013962a2c7400980691282007c54581a5066a14548df8b188027004c51140698026288c58d801f0029016622a84d105c9004e4a0801f15162c544c4800b272a0c840d28b1d0582007c4d08d5304960cac1a5834d1efe14543c3801300421c8c58c40578016525a00fc01f02ae015403f8b1b003e046452b82b30291015601389dc803f01fc58d8a231312009c4ee801f0b3e014c02a8ae723d646244698cb31629015658e803110562c041178b14803f009c4ee82b10291006618181e701ae1dc46e987730e8e1b9400c899313162b4c3c285e708f2273200cc3211342092c429834d069600847bf4015802a006453c4015804e0b8400c892500aa2a1c4df91171502202426188a3135e2a6c00a8643003628fc4ae859311ea2a2a00dc573003e094c16381f527f645da00ac0191012015454389bf222e2a0426188a3135e1fe400a85bd00360c844b3401b80320b8454d89bf056228fc4ae801b203d00562b9801f002a221c483832880ab006430780551502009c4df82b120463b9c265859900a60efc54b40559a8e014c2cf909b004e26fa00cc055003215d4307862909da18bc3b9802700aa425c4f5401980aa264c02c82e100aa015c5978841004e217c00c405980aa2b7202bd09b03f601563078335147a19aa023c04706422562023c609140a25641258d53063217ec1958c6f0b7a37642ec907e8077009c4cd402d8b32527200dc59f00a61664304801b152e00b433083bf1e5a2a1c37d86ff0eea) (q (ReplayFast.packedGroup 6 0x92412280cb045e004c4ec84110a060c8c815840902aa4eb206ac027002a26fc4cd80d7050a025a065c4c71cea1dcc39787f48193451456c40b986060fec52540839e46173c041400781ae1dec3a989430172001468388110a92001a05cc9430026235c05c40bf872624ca05cd3c51d6a001a05ac1e900a502c600d8028813746444ec408593ce52b4752815f1359015e06b87711ba6046412b8e89225216f402b407189ea004a021d0cf002500ee7ff81d5135d00e692180258076048401280d70ee2374c01c82c11ab20cac0218e890a1a384c997811923fa083c0de8697004e06ec0da877d0e2606741b08a8100e2014c1dd828f1eed01c62658627137d010e01d802500720b046ac832b037a035c3be8713033a0d8454d4039824206f40da8355209e15442ab8027116e010a012c03b01ae1dec3a987730dca04843128119033a01c401289691bbe25cc10983bf055e0b14160925d00a6062c762935b007201746c9920304520c8c18140398426009c11681e722aa02c2012c03b010a009458b809b058200e406480cf016e04640989217016a087448540b59ab60c0a04dc02513be00ec01380712226240459980250076277c8898121281a021405b83031ab6071c0c68cfe804b00ec4b48085004a07dc1528303011223da012c1b90076026c090802500424f0408783bb155d009601d809b004a06cc0dc94391545026e01380710cc902160138ae500e300ec0908625000a4cbc23d818d2406404c07e80711212253c181403b807606f400a8959005200ec0de8015033a009c51883bf0c12266c50285811dce1d5400fc2af003d00ee01d802901e6011e00d8974807700a41e9819d0262009c042803b0f9e27544cd89eb098e183c31891ab0ef61d4c72783bf13ce019c5ef80bf1b7a00b4339833b034d00ee01380850076462450b403b805200ec0238027010a46241df80878c5200a40658ee9039e25f2042c0291452278c72f909b0dda1df41df81f080770d6c00a8a171452462401d40698cb6010a02bc8c10025007e1958124800f2a440ad8b248007001c0018a9901b201a46598990800f0364003801f01a9001e02b8b0d1646007c5318b31000e252a02bc057145e007c07680130906298c59883390c2a036400f8a63166202142818ada80af015c591801f14c6036404d8483010e189400f884503f1026e4b4809b165a000c54c8057108a02d4398859d017206cc1a490fe816b2cc410a80531646142c119409b80062a640908b2301b2007c5318b310136004ca4c83490e622bdc102894a8137015c591801f14c60364422848300e2021e57b850b1e165024375839715b61d4c3fe40718a0202d202bc0570242000c54c88452872490c74a81b30275015e00f8a2f01da004c24183bf165a007c5318b3115b616fc4728070803f03c404d8b310026007c470802713d2252c02b8b2305e62bdc4c88031000a014c51781ad010d015e00f802700d227a200fc0270136000c54c9473145e004c59880db00ae085457b8477164627a41588b310c2a2644125801f0c9e1e243a38769208a15a407440db80062a6418e88450cb206f41d9850715b5026e4c8802713d22c340018a9902ae28bc15880f11d96026c4158af70e6e32cc470409b8026092c59886131646026c2de85b7080631bc2b484a4813711e47d28fcf0f12051c3a3852505dd000e06c89911662026c009800315b5026e078835b1662298c1c4809b161a036c59180f908e9036e309802713d20dfc3c786530a1a036c1ce81470af9036e4f4837f0f1e0acc23985e91e161b8c77782ec81372cc41ad8a63071203641ad857d1f5e051c94780f880df052c009406991c2252c034850500de004c07b8a631322026c54c80db15b503de0098f0b02964ac437186eb033e394c3598a99144e2c347658e6280df01a4470894b059a211459880f114c63c2c37186e5056e1c34517949b0fae040a034c8e1129601bc59884ff01e2298c78586e50e1a526c54c8069132103c64c8831115b501be470801300de298c4c88adb03d62a6406dc003166101be57b894b2562268c745819d153201bc32c811081ab298c15988e116462b6c4a584190342004c168850308221bac35987330ea605a4095814700a63e3c00d8386810b15f478581470dc619c427b405780ae048c0294057966208541e98057145e18544c880850eb2374c73584650c9d015e160932f024246c402b856b0f8502165988b23002621140028031129628bc02980ed15b6021c4708085058e3122043c4d31d25000e1ad84df01b6298c19088450496007c3f180f101aa0a6c133887d010e1d5c071800281e30cac19a89a1145d0356125884506be41fc38685e30c2a184c8bc86e5059e28bc58680d50386079c16089a110c2275a06dc01312962a64198814b0afa036601389e881ab070c4d0887d010e27ea069c50700d1034624b8f62819b39c42b3400b8016274a05ec00b03c102e6005817a816b002c13f40b380161c8a057c00b075902760058e208137002ca22407980164eba03ac00b157901ae0058c8480d3002c71640658016077202dc00b05f5015e0058fd680a3002c7db40438016192a00dc01b0dea17d4843403d8b4e392200dc0511a8e03c401e88f11e9a006c683802700260e8c28488110c621dcc372874700c900f60138d4700a2) (ReplayFast.packedGroup 6 0x4ca002c0050c3a004432a92e7094e2802003d0eb237e007405b80f501f611ec00880270c3a01fc002800b0a12001c72692a52016047c09e813f003e40040e581ef1fee356c136826700ca00bc5e789ed1f8210bc4b6810b00263cfc0068031001e011c6528c9d18f6329c2a18126808f01242708ce91b4e35046948c9f01760a04763403186ce2fc2006c031001a2ee45de8bb50a8a049a006c049006a00346418c87193e02ec51540318062012401a800d0176003c2708da5012634fa018c367001d002e002847b0c3a4004320823b003a01fc07d8011004e002c07a80b7017a49d40bc401d80224004320823b28ea007423d80270c3a40045478641237e43ac07a8011000e402c952801f027e0194116401da00218748df847b00fe03d407d9393132e25d400f8ff71b5900460188046801b339466d84e118f1001601380050c824004002850900190016002823b273246fc7fc801c800b00140084045808a35fa027c0ab0142029c2224025804a01c2022cd8b09c23242020c3d900a500fe1ee805280771154029403987b6014a01ac3e300a500b61f38052802713ec009402982b2004a012c483002500760228116800f00740034023a73206c200fc50901d500666af8052802b392405a40078046039a001c007000500460038990801b2b6c003c015000e00440068027003e006c058805301ae1dcc35786e5004a00a44b388eb0f7a006401d886d033e0b5415a816f175e030473b83648033007c006801b0032014a014c00701090096003802712a6003400f80b103ce424c06b401f800e25d200ac007001a00540124019800e262c008836900b1005600880d70efa1c4c003899312ce020c4b14007804e001c00c801501ae075c3b940158022001c00a8a10803300a40068501005a15c40088007003e00343148161002a009c00c8072805b004c00880070606007c1258321001a18a40b0801503ee25b4429832b0ad6160456b806322522c3a014c01f064200443148068803f007c003830303ee07bc00680270a0a3ffc4888c8b0d0e038c6a9401f803e00a406b87730dca001c01380b9139d007e008800706060034014862902c207dc0f78321272e372c0169239003e126a016c00d000e0c0c0fb81ef064200a49cb8dcb05820144059401f80220034003862902c21414280881101922b72003c00d003602c40028119000e007c0298e770c52364c10e8c0f124e1d7200fc00d0162001400381ef003e26bc03b90130f664e543f8806f1925007e006801b00a612fc41789ae800f0034058801b000a014c00380391ced001e00685090162006c002800700fa2672003c02d001a02c406b87790e3a046400d80530a12009c003801f006a0e5c1f4401f800e0034058802d1102142401f93a51bae007c01389af18322f7c10587f904be079498f92c0800f0034284803f274a007c058801b000a013c3fc899d04c6001c44989ae800f009c006802d0a1200d401f801f00d602c400d8011019a01045588006807f003444080b10036001477d4039801a2204058801b000a014c25f882f06125242016c00d0162006c00285090112267200fc00d016200b410993a3003e0ea41d08dd7000a249c00680b1005a4e8c00f83a1003626bc0688074805b0034284801b0162001413d401f801a02c400d80050a121b6c21288811df5004600f800d1056007c006802d005200c40088d07007230d40fd4011801a02c418181f703de00a41528011063a21f480a803f1b96074463b4039801a02c418181e7004e01cc4788d070c621dcc3bd86e50ea6229c45c80bf013500b60ab8010803f00440ab802c80230044009801f0072035c3b986e500ae164c0064011803e004401c80d70ee61b9400680570036014c4c58f191325015e0138167060500460088039803e00b60068025816225d200fc00d003e02c40138025005200c44158d07037d009600f800d00523ffc05882a5060607bc0fb891103a20df40d992eb04d5007e016801f1966035c3b986e51e16009452d402d803e32cc0068005004e27640fd822f13c50096006800514aa08bc532401f801a00140138fff010100360068091004a007c0168029013e231c0f38027196600348c4916903fa2b5c1df80e4805b009c04f8cb3001a035c0ab87730dca462403d401f804a00b400a803900522814061801f077e160200fc609013e00347878ee7003e025a01cc0250232003402b803910b6014a02bc0d70ee61cbc9cf808d15a100b600a800d146234e47398b0f0072014a012c087005200b4043802915f2027c1528cb315da02bc01283750656015c5664087810e00e405740878196027c65982a5001a18a450b80872852079c78383bf018d032e0168015142d00b657c802d12ca0b04065402d82322be404f800d04ae00b474285bd15ea4b5452740cb95f2027c1958c5b12c902be0468acc813f25f405789750c520be404f84cb00a6032c033802705b60422065c09f096a00944c240afa27200360068085804e254a006c02706e61f4c0fd860901a607bc0fb80d5054a0c9405789e3010a032c26380d702ae004c3bd848b139e02343a987fd001a27c2057c027015e269c0098f1310fd0216013899b005203543e989e30196131c0098085081a273a069c37303f60c0c01380d5054a0c9488d80d304ce42e46ad808913c6)))) (q (q (ReplayFast.packedGroup 5 0x5c548400b8c76000a004c0170389001e00980028003000c00b800d294600840e28003001a000499080068003000c000800d0046017ca5194af0042002c01380290201001e00b8021000e220c37340018006000400694a3295e00840058043004900060018017198a00cc011800d294652bc2d380210016001c6c694030a7235a40b88193032e324462e80df0072220c17f81510d4e0024000821f0bb2352201cc00326420032019c003001a4c8400b8003001a528ca578021000e17046b481b7128e22742258d8a805b4c84001402380060034a5194af0042002c0114025804e008408240238006169ca5791bf0c76380c2a585f526361904038402180060034009c5a7295e019c9d094a9014202ac011400d800646fc0018d89001a3b0c0108bdd007e00b46ba8d8d0a6a48e4055844b0c3a40043208025008a22a4243811b01de004a010c017007a000401c8cf700660b8402483cf079a02ac2e08021025e1c42024cec3001a018402e8049033616cc7ff86c9023607ca01cc0031b1200e41149304807348e46ba82290072363201ec00304464c149cc8164806700f4006806100ba01240cd8d8f050642943658e2500a202ac05381cd009a3b0c6bf8dcf1aea0e0c019818121ca03743644051801a001c1e786c5093a047c0b8811518b9012676180a5015202b41e5839121c9003e8df8002801b000c8df8027007a0412005c007001e002a003c051000e000c028800d000a43ac6c4806d00aa2bb2006c00d20ba3312006c00d00922f72028c003001a2f7409894af0b4e528c6c6884100a2014c62e81371b11014e0018027011e276a028c00d17ba0124662400d8006009c0288cc50262362409a8c5d01c2041c002800d12624c5493c80a3011d014600180cf02620144a5192b680a3005c09881c4809304e46c44047800646fc01ec00d000a48e46ea40319be6126a017d4a30005007e2d38002803b4744233401780fe000a007c00f119e2372007c51b001d004e02d809d254900460c193d2801b000c320800d1c05003e28988c8801b000c2d380c5001a003c23f800500210036284849508e230dc75d800d27d9003e0028f8909364b0c00740118006169c2d183cc801f000c01386411cb6380c8df861f0b4e003c2b282290456160a007c00300fe0f341e7826515c500360018005002e4c9c320800d189e0e9c01b803c801b000c9938641002e001401b8efb079a168c00186370c360062005c1631b1500160028002800f31746c48137026a2f747138cc4800b0044045947508f61424993861d000e009c0028e39095d001630e8881000a14240038011013211ec993802703e6) (ReplayFast.packedGroup 4 0x112c8ea903f16490016002801f001e4c6c00585f3002216ca002c00f2472000c2288007001e001466383cf1f6611340248d910a3236542a18b24800b000c2288007001e00ac1e78fb30092146400c40038006003c016803f000a002403083cf1d8650c405380ab21c90026025800880070014028802d001e009c00180a7077200ca002c02d001e2abc0028027004a46cc0838008804b00b40078aaf007e001c9868969024200dc11192c120da0e341e04009801200ac01a8bd8801335dc0208bde800f00240038044803311342258d790c9a14fc5924007800e007c00c800f00490066003801f008d0026003801f001e002400c9134801300240004019807a0f3a004c007003e003c0198143003200f4004403380662f7c02085351aed00ce01580350a6a2f6200cc007003e003c1e74007806600240298033001e013c00c800700aa006c0228ea680ab003c0198053009e006400380270f2a005613480148033025400c404f80ce014c007800b0be6013c1e74025804a00e401382690799005e00b81128007023c0014053a60a000a028d24100050136a5780028093005c2e04045802e2c5a021c0170fe500fe9cc8002807b43ac0014039a002000a019c63d000500a67018002804b195400140238c3a000a010c0171501004e00b8350801b)) (q (ReplayFast.packedGroup 3 0xc45704009800a007c00585f70052190c016802f009a000c000800915da00340088d970882005c40680431add004657c80212102285a006c51715f10026002801f001617d401486410006000400d849b264e3ada002c0030002003c6f98005007219040018001007a003c21f8ec3003900160018001001e415a001c003000a00f40048011164a003419a8a2880230014026803a8013001401e8451000e003c004801123ba2c82008c005001e013400180490026008c0084009800a01340118003001e0024009804900233b0c1e58391071e01e2004c005009a003c0048ec307960e4445d4009800a00f42288007089a) (q (ReplayFast.packedGroup 1 0x453c1e84007801212340028007004e019c62c93b7000a0024246801f009a003c013806700290026002801f001617d40148641009a000c000800f0012) (ReplayFast.packedGroup 0 0x27001e00140268009000e12340018001087e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33016 : (runProg 6 (evenMask 217) (s33016,get4 s33016 0) p33016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),Z5435,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1870 u108 108),(R Z6913 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z269 u38 38),(R Z4798 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1146 7),(R (R Z5611 u50 50) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z7326,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨(R (R u74 Z487 74) u78 78),(R (R Z4955 u38 38) u78 78),(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨Z1461,(R (R Z5790 u50 50) u114 114),Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z7535 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3608⟩,⟨⟨(R u7 Z722 7),(R Z5275 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z6546 u28 28) u92 92),Z1659,Z1659⟩,⟨Z2646,(R (R (R Z7755 u28 28) u92 92) u108 108),Z2646,Z2646⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),(R Z5480 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1963,(R Z7005 u108 108),Z1963,Z1963⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z322 71),Z4831,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z5658 u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u35 35),Z7368,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3433⟩,⟨⟨Z529,(R Z4983 u78 78),Z529,Z529⟩,⟨(R u126 Z1535 126),(R (R Z5838 u50 50) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2426,(R (R Z7596 u28 28) u92 92),Z2426,Z2426⟩,Z3663⟩,⟨⟨Z771,Z5327,Z771,Z771⟩,⟨Z1743,(R Z6698 u108 108),Z1743,Z1743⟩,⟨Z2700,(R Z7783 u108 108),Z2700,Z2700⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4676 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),Z5516,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),(R (R Z7192 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z342 7),Z4863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5691,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2251,(R (R Z7445 u28 28) u92 92),Z2251,Z2251⟩,Z3491⟩,⟨⟨Z577,(R (R (R Z5030 u50 50) u78 78) u114 114),Z577,Z577⟩,⟨Z1580,Z6006,Z1580,Z1580⟩,⟨Z2461,(R Z7682 u108 108),Z2461,Z2461⟩,Z3729⟩,⟨⟨(R Z805 u78 78),Z5347,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u99 Z1802 99),(R (R Z6783 u28 28) u92 92),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u56 Z2831 56),Z4259⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4770 u22 22),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,(R (R Z5572 u50 50) u114 114),Z1114,Z1114⟩,⟨Z2069,(R (R Z7254 u28 28) u92 92),Z2069,Z2069⟩,Z3320⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4892 u50 50) u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1341,(R (R Z5755 u50 50) u114 114),Z1341,Z1341⟩,⟨Z2310,Z7477,Z2310,Z2310⟩,Z3550⟩,⟨⟨(R Z650 u78 78),(R (R Z5224 u22 22) u38 38),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6338,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R Z7729 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R Z5396 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,(R (R Z6845 u28 28) u92 92),Z1835,Z1835⟩,(R u57 Z2940 57),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4448 u50 50) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),(R Z5442 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1899,(R Z6942 u108 108),Z1899,Z1899⟩,(R u57 Z3019 57)⟩,⟨⟨Z292,Z4803,Z292,Z292⟩,⟨(R u71 Z1161 71),Z5625,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z7347,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R Z4966 u78 78),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5800,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z7561 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5286 u22 22) u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z6562 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,(R (R (R Z7759 u28 28) u92 92) u108 108),Z2652,Z2652⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4587 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1012 84),(R (R Z5488 u50 50) u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1974 u118 118),(R Z7023 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3071⟩,⟨⟨(R u71 Z330 71),(R Z4838 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R Z5666 u50 50) u114 114),Z1222,Z1222⟩,⟨(R u99 Z2232 99),(R Z7393 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3446⟩,⟨⟨(R Z541 u67 67),(R (R Z4990 u78 78) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1547 u78 78),(R Z5846 u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2432,(R Z7627 u108 108),Z2432,Z2432⟩,Z3692⟩,⟨⟨Z779,Z5332,Z779,Z779⟩,⟨Z1756,(R Z6727 u108 108),Z1756,Z1756⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7792 u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4692 u50 50) u114 114) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5531 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),Z7209,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z362 71),Z4869,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,(R (R Z7450 u28 28) u92 92),Z2255,Z2255⟩,Z3501⟩,⟨⟨Z603,(R (R (R Z5042 u50 50) u78 78) u114 114),Z603,Z603⟩,⟨Z1585,Z6026,Z1585,Z1585⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7692 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩,⟨⟨(R Z810 u78 78),Z5356,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z6808 u28 28) u92 92),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R (R Z2876 u120 120) u127 127),Z4275⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4776 u22 22),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1125 u118 118),(R Z5587 u38 38),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2078,(R Z7268 u108 108),Z2078,Z2078⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R Z4903 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5766,Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7483 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3568⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5245 u22 22),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1635,(R Z6386 u108 108),Z1635,Z1635⟩,⟨Z2507,(R (R Z7736 u28 28) u92 92),Z2507,Z2507⟩,Z3835⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5406 u50 50) u114 114),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1842 u35 35),(R Z6852 u108 108),(R Z1842 u35 35),(R Z1842 u35 35)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4468 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5458 u38 38) u50 50) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1905 117),Z6986,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z304 7),(R Z4812 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5632 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z7357 u28 28) u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z514,(R Z4972 u78 78),Z514,Z514⟩,⟨Z1487,(R Z5810 u127 127),Z1487,Z1487⟩,⟨Z2403,Z7582,Z2403,Z2403⟩,Z3618⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6614 u108 108),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2658 99),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),(R (R (R Z5498 u50 50) u114 114) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),(R Z7032 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z334,(R (R Z4843 u50 50) u114 114),Z334,Z334⟩,⟨(R u57 Z1239 57),Z5673,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R (R Z7413 u28 28) u92 92),Z2243,Z2243⟩,Z3454⟩,⟨⟨Z546,(R (R Z5001 u78 78) u127 127),Z546,Z546⟩,⟨Z1557,(R (R (R Z5862 u50 50) u114 114) u127 127),Z1557,Z1557⟩,⟨(R Z2448 u127 127),(R (R Z7646 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3710⟩,⟨⟨Z784,Z5338,Z784,Z784⟩,⟨(R Z1763 u114 114),Z6758,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2764 117),Z7835,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R (R Z4099 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4739 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1064 117),Z5549,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,Z7232,Z2030,Z2030⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4876,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R Z5719 u38 38) u50 50) u114 114),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2259,Z7456,Z2259,Z2259⟩,Z3519⟩,⟨⟨Z625,(R (R Z5197 u22 22) u38 38),Z625,Z625⟩,⟨(R Z1601 u127 127),Z6094,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2484,(R (R Z7696 u28 28) u92 92),Z2484,Z2484⟩,Z3753⟩,⟨⟨(R u1 Z823 1),Z5374,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6833,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u56 Z2884 56),(R (R Z4291 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4782 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5597 u127 127),Z1129,Z1129⟩,⟨(R Z2082 u120 120),(R Z7283 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3341⟩,⟨⟨(R u65 Z431 65),(R Z4938 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5772,Z1386,Z1386⟩,⟨Z2336,(R (R Z7491 u28 28) u92 92),Z2336,Z2336⟩,Z3574⟩,⟨⟨Z705,(R (R (R Z5252 u22 22) u50 50) u114 114),Z705,Z705⟩,⟨Z1646,(R Z6434 u108 108),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7740 u28 28) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3858⟩,⟨⟨(R u84 Z892 84),Z5419,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1848 99),(R Z6870 u108 108),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z2953 121),(R (R Z4400 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4527 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z5471,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1919,(R (R (R Z6997 u28 28) u92 92) u108 108),Z1919,Z1919⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z317 7),(R Z4825 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5641 u50 50) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2180 74),(R (R Z7361 u28 28) u92 92),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3425⟩,⟨⟨Z522,(R (R Z4978 u78 78) u127 127),Z522,Z522⟩,⟨(R Z1497 u125 125),(R (R Z5823 u50 50) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2412,(R (R Z7592 u28 28) u92 92),Z2412,Z2412⟩,Z3635⟩,⟨⟨(R u71 Z751 71),Z5319,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u38 38),Z6682,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u56 Z2671 56),(R (R Z7767 u28 28) u92 92),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4055 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4651 u50 50) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5510 u38 38),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z7179,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),Z5680,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,Z7438,Z2247,Z2247⟩,Z3470⟩,⟨⟨Z564,(R Z5014 u78 78),Z564,Z564⟩,⟨Z1566,Z5978,Z1566,Z1566⟩,⟨(R Z2452 u127 127),Z7654,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3719⟩,⟨⟨Z801,Z5342,Z801,Z801⟩,⟨(R u99 Z1794 99),Z6770,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7844 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4745 u50 50) u78 78) u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1104,(R Z5565 u127 127),Z1104,Z1104⟩,⟨Z2057,(R (R Z7248 u28 28) u92 92),Z2057,Z2057⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z370 71),Z4884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u74 Z1320 74),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2264,Z7460,Z2264,Z2264⟩,Z3545⟩,⟨⟨Z644,(R (R (R Z5216 u22 22) u50 50) u114 114),Z644,Z644⟩,⟨(R Z1605 u127 127),Z6282,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2495,Z7720,Z2495,Z2495⟩,Z3758⟩,⟨⟨(R u65 Z847 65),(R (R Z5384 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R (R Z6840 u28 28) u92 92),Z1831,Z1831⟩,(R u56 (R u54 Z2891 54) 56),Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4787,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z7302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨(R u74 Z480 74),(R (R Z4951 u78 78) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1391 u92 92),(R (R (R Z5778 u50 50) u114 114) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2345 u125 125),(R (R Z7528 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3591⟩,⟨⟨(R u7 Z714 7),(R Z5268 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u92 92),(R Z6518 u108 108),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2640,(R (R Z7745 u28 28) u92 92),Z2640,Z2640⟩,Z3862⟩,⟨⟨(R u84 Z904 84),Z5429,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1856,(R Z6878 u108 108),Z1856,Z1856⟩,(R u121 Z2961 121),(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5436,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,Z6926,Z1871,Z1871⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4799,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1148 7),Z5615,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z7327,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨(R (R u74 Z488 74) u78 78),(R (R (R Z4960 u50 50) u78 78) u114 114),(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5794,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z7537,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R (R Z5276 u22 22) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R (R Z6550 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2647 99),(R (R Z7756 u28 28) u92 92),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4567 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1006 84),(R (R Z5482 u50 50) u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1968,Z7007,Z1968,Z1968⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4832 u50 50) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),(R Z5661 u38 38),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2212,(R Z7384 u108 108),Z2212,Z2212⟩,Z3437⟩,⟨⟨Z535,(R Z4984 u78 78),Z535,Z535⟩,⟨(R u126 Z1539 126),(R (R Z5841 u50 50) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2428,Z7599,Z2428,Z2428⟩,Z3689⟩,⟨⟨Z773,Z5328,Z773,Z773⟩,⟨Z1749,Z6702,Z1749,Z1749⟩,⟨(R u84 Z2701 84),(R Z7787 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4687 u50 50) u114 114),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1051,Z5519,Z1051,Z1051⟩,⟨(R u71 Z2013 71),Z7193,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z343 7),Z4866,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5692 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2252,(R (R Z7447 u28 28) u92 92),Z2252,Z2252⟩,Z3495⟩,⟨⟨(R u74 Z583 74),(R (R (R Z5036 u50 50) u78 78) u114 114),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1581,(R Z6014 u108 108),Z1581,Z1581⟩,⟨Z2463,(R Z7683 u108 108),Z2463,Z2463⟩,Z3732⟩,⟨⟨(R Z806 u78 78),Z5350,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u99 Z1803 99),Z6787,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u56 Z2834 56),Z4260⟩⟩,⟨⟨⟨Z185,(R Z4772 u22 22),Z185,Z185⟩,⟨Z1116,(R (R Z5575 u50 50) u114 114),Z1116,Z1116⟩,⟨Z2071,(R (R Z7255 u28 28) u92 92),Z2071,Z2071⟩,Z3321⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4893 u50 50) u114 114) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1358,Z5759,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z7478,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3563⟩,⟨⟨Z651,(R (R (R Z5229 u22 22) u50 50) u114 114),Z651,Z651⟩,⟨(R (R Z1630 u30 30) u64 64),Z6342,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2504,Z7730,Z2504,Z2504⟩,Z3764⟩,⟨⟨(R u65 Z856 65),(R (R Z5397 u50 50) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R (R Z6846 u28 28) u92 92),Z1836,Z1836⟩,(R u57 Z2941 57),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4461,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R (R Z5448 u50 50) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1900 117),Z6943,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z294 u78 78),Z4806,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),(R (R Z5626 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z7349 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R (R u74 Z492 74) u78 78),(R Z4967 u78 78),(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨Z1479,(R (R Z5802 u50 50) u114 114),Z1479,Z1479⟩,⟨(R Z2396 u78 78),(R (R Z7568 u28 28) u92 92),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3614⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z6566 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2655 99),(R (R Z7760 u28 28) u92 92),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1015 84),(R Z5493 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1975 u118 118),Z7026,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3079⟩,⟨⟨(R u71 Z331 71),Z4839,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),Z5670,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z2233 99),(R Z7394 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3447⟩,⟨⟨(R Z543 u67 67),(R (R Z4991 u38 38) u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1553,(R Z5852 u127 127),Z1553,Z1553⟩,⟨Z2434,(R Z7628 u108 108),Z2434,Z2434⟩,Z3696⟩,⟨⟨Z780,Z5333,Z780,Z780⟩,⟨(R Z1759 u114 114),Z6748,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u117 Z2757 117),(R Z7808 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4734 u22 22) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7211 u108 108),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4870 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,(R Z5707 u127 127),Z1282,Z1282⟩,⟨Z2256,(R (R Z7451 u28 28) u92 92),Z2256,Z2256⟩,Z3503⟩,⟨⟨Z609,(R (R (R Z5045 u50 50) u78 78) u114 114),Z609,Z609⟩,⟨Z1590,Z6070,Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z7693 u28 28) u92 92) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3739⟩,⟨⟨Z811,(R (R Z5357 u50 50) u114 114),Z811,Z811⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6812,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u56 (R u54 Z2879 54) 56),Z4279⟩⟩,⟨⟨⟨Z194,(R Z4777 u22 22),Z194,Z194⟩,⟨(R Z1126 u118 118),Z5588,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2079 u120 120),(R Z7279 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3333⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5767 u127 127),Z1379,Z1379⟩,⟨(R Z2321 u61 61),(R Z7484 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3569⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5246 u22 22) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z6394,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3837⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z5407 u50 50) u114 114) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1843 u35 35),Z6855,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u121 Z2949 121),Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4485,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R (R Z5463 u38 38) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1909 117),(R Z6988 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z305 7),Z4813,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5636,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z7358 u28 28) u92 92) u108 108),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z515,(R (R (R Z4973 u50 50) u78 78) u114 114),Z515,Z515⟩,⟨Z1490,(R Z5816 u127 127),Z1490,Z1490⟩,⟨Z2404,(R (R Z7588 u28 28) u92 92),Z2404,Z2404⟩,Z3619⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6622,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2659 99),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4619 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5502 u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1986 7),(R Z7033 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4847,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5674 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z7417,Z2244,Z2244⟩,Z3456⟩,⟨⟨Z551,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),Z551,Z551⟩,⟨Z1558,(R Z5868 u127 127),Z1558,Z1558⟩,⟨Z2449,(R (R (R Z7648 u28 28) u92 92) u108 108),Z2449,Z2449⟩,Z3713⟩,⟨⟨Z790,(R Z5339 u127 127),Z790,Z790⟩,⟨(R Z1764 u114 114),(R Z6760 u108 108),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7836,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R (R (R Z4100 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨Z163,(R Z4741 u78 78),Z163,Z163⟩,⟨(R u117 Z1067 117),(R Z5550 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2038 56),(R Z7234 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z4877 u50 50) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z5726 u38 38) u50 50) u114 114),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2260,(R Z7457 u108 108),Z2260,Z2260⟩,Z3521⟩,⟨⟨Z637,(R (R (R Z5202 u22 22) u50 50) u114 114),Z637,Z637⟩,⟨(R Z1602 u127 127),(R (R Z6194 u28 28) u92 92),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2488,Z7699,Z2488,Z2488⟩,Z3754⟩,⟨⟨(R u65 Z840 65),Z5375,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z6835 u108 108),Z1818,Z1818⟩,(R u56 Z2885 56),(R (R Z4292 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4783 u22 22) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5598 u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R Z7287 u108 108),Z2083,Z2083⟩,Z3351⟩,⟨⟨(R u74 Z469 74),(R Z4939 u78 78),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1388 u92 92),(R Z5773 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,(R Z7518 u108 108),Z2339,Z2339⟩,Z3575⟩,⟨⟨(R u7 Z707 7),(R Z5256 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z6486,Z1652,Z1652⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7742 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3859⟩,⟨⟨Z895,Z5421,Z895,Z895⟩,⟨(R u99 Z1850 99),Z6871,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z2955 121),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4531 u38 38) u50 50) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z5472 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R (R Z6999 u28 28) u92 92),Z1951,Z1951⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z318 71),Z4828,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R (R (R Z5642 u50 50) u114 114) u127 127),Z1182,Z1182⟩,⟨(R Z2183 u108 108),Z7364,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3427⟩,⟨⟨Z523,(R Z4979 u78 78),Z523,Z523⟩,⟨(R Z1498 u125 125),(R (R Z5826 u50 50) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2413,(R (R (R Z7593 u28 28) u92 92) u108 108),Z2413,Z2413⟩,Z3641⟩,⟨⟨Z754,(R (R Z5321 u50 50) u114 114),Z754,Z754⟩,⟨(R (R Z1735 u38 38) u50 50),Z6686,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2672 56),(R (R Z7768 u28 28) u92 92),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4059 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1044 u22 22),Z5511,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1997 7),Z7182,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u7 Z339 7),Z4859,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R (R Z5681 u50 50) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z7439,Z2248,Z2248⟩,Z3471⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R Z5015 u50 50) u78 78) u114 114),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1571,Z5986,Z1571,Z1571⟩,⟨(R Z2453 u127 127),(R Z7656 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3722⟩,⟨⟨Z802,Z5344,Z802,Z802⟩,⟨(R u99 Z1796 99),Z6773,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7845 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R (R Z4231 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4749 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1105,(R (R Z5566 u50 50) u114 114),Z1105,Z1105⟩,⟨Z2058,(R (R Z7251 u28 28) u92 92),Z2058,Z2058⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z386,Z4887,Z386,Z386⟩,⟨(R u74 Z1322 74),(R (R (R Z5741 u38 38) u50 50) u114 114),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2267,Z7474,Z2267,Z2267⟩,Z3546⟩,⟨⟨(R Z646 u78 78),(R Z5217 u22 22),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1606,(R (R Z6310 u28 28) u92 92),Z1606,Z1606⟩,⟨Z2500,(R Z7723 u108 108),Z2500,Z2500⟩,Z3759⟩,⟨⟨(R u65 Z849 65),Z5390,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R (R Z6842 u28 28) u92 92),Z1832,Z1832⟩,(R u56 (R u54 Z2894 54) 56),Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4791,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5607 u38 38) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R Z7303 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3357⟩,⟨⟨(R u74 Z481 74),(R Z4952 u78 78),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R Z1392 u92 92),Z5781,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2346 u125 125),(R (R Z7529 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3593⟩,⟨⟨(R u7 Z716 7),(R Z5270 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z6526,Z1656,Z1656⟩,⟨(R u99 Z2642 99),(R (R Z7746 u28 28) u92 92),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3863⟩,⟨⟨(R Z915 u114 114),(R Z5430 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1857,(R Z6879 u108 108),Z1857,Z1857⟩,(R u121 Z2962 121),Z4421⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5437 u50 50) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6928 u108 108),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4800,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1149 7),(R Z5616 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z7337,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R Z4964 u78 78),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5795 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z7540,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2649 99),(R (R Z7757 u28 28) u92 92),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4568 u50 50) u114 114),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1008 84),Z5486,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1971 u118 118),Z7010,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z325 71),Z4836,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1219 84),Z5663,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2226 99),(R Z7388 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3441⟩,⟨⟨Z538,(R (R (R Z4985 u50 50) u78 78) u114 114),Z538,Z538⟩,⟨(R u126 Z1541 126),(R (R (R Z5842 u50 50) u114 114) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,(R Z7619 u108 108),Z2429,Z2429⟩,Z3690⟩,⟨⟨Z774,(R Z5329 u38 38),Z774,Z774⟩,⟨Z1751,Z6710,Z1751,Z1751⟩,⟨(R u84 Z2702 84),Z7788,(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4688 u50 50) u114 114),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u117 Z1053 117),(R Z5520 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7196,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),(R Z4867 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R (R Z5693 u50 50) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,(R (R Z7448 u28 28) u92 92),Z2253,Z2253⟩,Z3498⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5040 u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1582,Z6018,Z1582,Z1582⟩,⟨Z2472,(R (R Z7688 u28 28) u92 92),Z2472,Z2472⟩,Z3733⟩,⟨⟨(R Z807 u78 78),(R Z5351 u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u99 Z1805 99),(R Z6789 u108 108),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u117 Z2863 117),Z4263⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4774 u22 22),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1119,(R (R (R Z5576 u50 50) u114 114) u127 127),Z1119,Z1119⟩,⟨Z2074,Z7259,Z2074,Z2074⟩,Z3323⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4896,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1363 u28 28),(R Z5760 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7480,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z654,(R (R Z5234 u22 22) u127 127),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6362 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),(R (R Z7733 u28 28) u92 92),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3823⟩,⟨⟨Z859,(R Z5402 u127 127),Z859,Z859⟩,⟨Z1837,(R (R Z6847 u28 28) u92 92),Z1837,Z1837⟩,(R u57 Z2946 57),Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4464,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),Z5452,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,(R (R Z6961 u28 28) u92 92),Z1902,Z1902⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z295 u78 78),(R (R Z4807 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R (R Z7353 u28 28) u92 92),Z2136,Z2136⟩,Z3384⟩,⟨⟨Z493,(R (R Z4968 u38 38) u78 78),Z493,Z493⟩,⟨Z1484,(R (R Z5805 u50 50) u114 114),Z1484,Z1484⟩,⟨Z2401,Z7572,Z2401,Z2401⟩,Z3615⟩,⟨⟨(R u71 Z740 71),(R Z5296 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6586 u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2656 99),(R (R Z7761 u28 28) u92 92),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4599 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5494 u50 50) u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1976 u118 118),(R Z7027 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4840,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R Z5671 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u99 Z2235 99),Z7405,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3451⟩,⟨⟨(R Z544 u67 67),(R Z4995 u78 78),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1554,(R (R Z5855 u50 50) u114 114),Z1554,Z1554⟩,⟨Z2438,Z7637,Z2438,Z2438⟩,Z3707⟩,⟨⟨Z782,(R (R Z5334 u50 50) u114 114),Z782,Z782⟩,⟨(R Z1761 u114 114),Z6753,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2758 117),(R Z7813 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4737 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z5541 u38 38) u127 127),Z1060,Z1060⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z7217 u28 28) u92 92),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3231⟩,⟨⟨(R u71 Z364 71),Z4874,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1288,(R (R (R Z5711 u38 38) u50 50) u114 114),Z1288,Z1288⟩,⟨Z2257,(R (R Z7452 u28 28) u92 92),Z2257,Z2257⟩,Z3505⟩,⟨⟨Z620,(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),Z620,Z620⟩,⟨Z1591,(R Z6086 u108 108),Z1591,Z1591⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7694 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3741⟩,⟨⟨(R u1 Z814 1),(R Z5364 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6823,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u56 (R u54 Z2881 54) 56),Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4778 u22 22) u50 50) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),Z5590,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2080 u120 120),Z7280,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3337⟩,⟨⟨(R u65 Z428 65),(R (R Z4935 u22 22) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5768 u50 50) u114 114),Z1384,Z1384⟩,⟨Z2325,(R Z7485 u108 108),Z2325,Z2325⟩,Z3570⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5248 u22 22),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1641,(R (R Z6410 u28 28) u92 92),Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R (R Z7738 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3841⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z5417 u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u99 Z1845 99),Z6857,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2951 121),Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4492 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z5466,Z958,Z958⟩,⟨(R u117 Z1911 117),(R (R Z6992 u28 28) u92 92),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z315 7),Z4814,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5637 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,(R (R Z7359 u28 28) u92 92),Z2167,Z2167⟩,Z3422⟩,⟨⟨Z518,(R Z4974 u78 78),Z518,Z518⟩,⟨(R Z1495 u125 125),(R (R Z5817 u50 50) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2405,(R (R Z7589 u28 28) u92 92),Z2405,Z2405⟩,Z3620⟩,⟨⟨(R u71 Z748 71),Z5313,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z6658 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R (R (R Z7765 u28 28) u92 92) u108 108),Z2661,Z2661⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4627 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5508 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1987 7),Z7173,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u7 Z336 7),(R Z4848 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z5678,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2245,Z7418,Z2245,Z2245⟩,Z3458⟩,⟨⟨Z553,(R (R Z5007 u38 38) u78 78),Z553,Z553⟩,⟨Z1560,Z5954,Z1560,Z1560⟩,⟨(R Z2450 u127 127),(R (R Z7649 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3715⟩,⟨⟨Z791,Z5340,Z791,Z791⟩,⟨(R u99 Z1792 99),Z6764,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7839 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4742 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,(R (R Z5553 u50 50) u114 114),Z1070,Z1070⟩,⟨(R u56 Z2047 56),Z7242,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z368 71),(R Z4882 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5731 u38 38) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2261,Z7458,Z2261,Z2261⟩,Z3522⟩,⟨⟨Z638,(R Z5208 u22 22),Z638,Z638⟩,⟨(R Z1603 u127 127),(R Z6218 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2489,(R Z7708 u108 108),Z2489,Z2489⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R (R Z5376 u50 50) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z6838,Z1829,Z1829⟩,(R u56 Z2888 56),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4785,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5600 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R (R Z7297 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u74 Z470 74),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1389 u92 92),(R (R Z5774 u50 50) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2342 u125 125),(R (R Z7525 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3579⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u92 92),(R (R Z6494 u28 28) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2613,(R (R Z7743 u28 28) u92 92),Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u84 Z901 84),Z5424,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1851 99),Z6873,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z2956 121),(R Z4417 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4551 u38 38) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),(R (R Z5475 u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1954,(R (R Z7000 u28 28) u92 92),Z1954,Z1954⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z320 71),Z4829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1191 56),(R Z5652 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2189,(R Z7366 u108 108),Z2189,Z2189⟩,Z3428⟩,⟨⟨Z525,(R Z4981 u78 78),Z525,Z525⟩,⟨(R u126 Z1530 126),(R (R (R Z5827 u50 50) u114 114) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2415,(R (R Z7594 u28 28) u92 92),Z2415,Z2415⟩,Z3656⟩,⟨⟨Z758,Z5325,Z758,Z758⟩,⟨Z1739,(R Z6690 u108 108),Z1739,Z1739⟩,⟨Z2674,(R Z7772 u108 108),Z2674,Z2674⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4671 u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5514,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2007 71),(R Z7184 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u7 Z340 7),Z4861,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5686 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,Z7443,Z2249,Z2249⟩,Z3472⟩,⟨⟨(R u74 Z573 74),(R Z5019 u78 78),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1574,(R (R Z5990 u28 28) u92 92),Z1574,Z1574⟩,⟨Z2454,(R Z7674 u108 108),Z2454,Z2454⟩,Z3725⟩,⟨⟨Z803,Z5345,Z803,Z803⟩,⟨(R u99 Z1797 99),Z6774,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2825,(R Z7849 u108 108),Z2825,Z2825⟩,(R (R (R Z4232 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4750 u78 78) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,Z5570,Z1108,Z1108⟩,⟨Z2061,(R (R Z7252 u28 28) u92 92),Z2061,Z2061⟩,Z3318⟩,⟨⟨Z387,(R Z4888 u127 127),Z387,Z387⟩,⟨(R u74 Z1331 74),(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2268,(R Z7475 u108 108),Z2268,Z2268⟩,Z3547⟩,⟨⟨(R Z647 u78 78),(R (R Z5221 u22 22) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1614,Z6330,Z1614,Z1614⟩,⟨(R Z2501 u108 108),(R Z7727 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3760⟩,⟨⟨(R u65 Z851 65),(R (R Z5391 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R (R Z6843 u28 28) u92 92),Z1833,Z1833⟩,(R u56 Z2897 56),(R (R Z4347 u50 50) u114 114)⟩⟩,⟨⟨⟨Z247,Z4792,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5609,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z7314,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3359⟩,⟨⟨(R u74 Z482 74),(R Z4953 u78 78),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1393,(R Z5782 u127 127),Z1393,Z1393⟩,⟨(R Z2347 u125 125),(R (R Z7530 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1657 u92 92),(R (R Z6534 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2644,(R (R Z7747 u28 28) u92 92),Z2644,Z2644⟩,Z3864⟩,⟨⟨Z935,Z5431,Z935,Z935⟩,⟨Z1860,(R (R Z6907 u28 28) u92 92),Z1860,Z1860⟩,(R u121 Z2963 121),Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4447 u50 50) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,Z5441,Z943,Z943⟩,⟨(R Z1897 u53 53),Z6940,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3018⟩,⟨⟨Z289,Z4801,Z289,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5619 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z7338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378⟩,⟨⟨(R u74 Z490 74),(R (R Z4965 u78 78) u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5796 u50 50) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z7553 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611⟩,⟨⟨(R u71 Z733 71),(R Z5280 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z6558 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2651 99),(R (R Z7758 u28 28) u92 92),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4584,Z35,Z35⟩,⟨(R u84 Z1009 84),(R Z5487 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1973 u118 118),Z7022,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z326 71),(R Z4837 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),Z5665,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2230 99),(R Z7392 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3445⟩,⟨⟨(R Z540 u67 67),(R Z4989 u78 78),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u126 Z1544 126),Z5845,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2431,Z7620,Z2431,Z2431⟩,Z3691⟩,⟨⟨Z777,Z5330,Z777,Z777⟩,⟨Z1753,Z6725,Z1753,Z1753⟩,⟨(R u84 Z2712 84),(R Z7791 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R Z4079 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4691 u50 50) u114 114) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z5526 u50 50) u114 114),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z7198 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z361 71),Z4868,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R (R Z5696 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R (R (R Z7449 u28 28) u92 92) u108 108),Z2254,Z2254⟩,Z3500⟩,⟨⟨Z599,(R (R Z5041 u78 78) u127 127),Z599,Z599⟩,⟨Z1584,Z6022,Z1584,Z1584⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7691 u28 28) u92 92),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R Z808 u78 78),(R Z5352 u38 38),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u99 Z1808 99),Z6790,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u117 Z2864 117),Z4264⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4775 u22 22),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1124 u118 118),(R Z5586 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2077 u120 120),(R Z7261 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3325⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4897 u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1364 u28 28),(R (R Z5762 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7482,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R (R (R Z5241 u22 22) u50 50) u114 114),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1634,Z6370,Z1634,Z1634⟩,⟨(R Z2506 u108 108),(R (R Z7735 u28 28) u92 92),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3830⟩,⟨⟨Z864,(R (R Z5403 u50 50) u114 114),Z864,Z864⟩,⟨Z1838,Z6850,Z1838,Z1838⟩,(R u57 Z2947 57),Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4467 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z5453 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1903 117),Z6965,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z298 u78 78),Z4811,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1167 71),(R Z5631 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R Z7356 u28 28) u92 92),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z503,(R Z4971 u78 78),Z503,Z503⟩,⟨Z1485,(R (R (R Z5806 u50 50) u114 114) u127 127),Z1485,Z1485⟩,⟨Z2402,(R (R Z7578 u28 28) u92 92),Z2402,Z2402⟩,Z3616⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6594,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2657,(R (R Z7762 u28 28) u92 92),Z2657,Z2657⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4600 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5497 u50 50) u114 114),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1977,(R Z7031 u108 108),Z1977,Z1977⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4842,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1235,Z5672,Z1235,Z1235⟩,⟨(R Z2238 u108 108),Z7408,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩,⟨⟨(R Z545 u67 67),(R (R (R Z4996 u50 50) u78 78) u114 114),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1556,(R (R (R Z5856 u50 50) u114 114) u127 127),Z1556,Z1556⟩,⟨Z2440,(R Z7639 u108 108),Z2440,Z2440⟩,Z3708⟩,⟨⟨Z783,Z5335,Z783,Z783⟩,⟨(R Z1762 u114 114),(R (R Z6754 u28 28) u92 92),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u117 Z2761 117),(R Z7833 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4738 u78 78),Z141,Z141⟩,⟨(R u117 Z1062 117),(R (R Z5545 u50 50) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2023 71),Z7221,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4875 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5712 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2258,Z7455,Z2258,Z2258⟩,Z3517⟩,⟨⟨Z621,(R (R Z5056 u78 78) u127 127),Z621,Z621⟩,⟨Z1600,Z6090,Z1600,Z1600⟩,⟨Z2482,(R (R Z7695 u28 28) u92 92),Z2482,Z2482⟩,Z3750⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6830,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u56 (R u54 Z2882 54) 56),(R (R Z4289 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4779 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5592 u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2081 u120 120),Z7282,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3339⟩,⟨⟨(R u65 Z430 65),(R Z4937 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5769,Z1385,Z1385⟩,⟨Z2334,Z7488,Z2334,Z2334⟩,Z3572⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5251 u22 22),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1642,Z6418,Z1642,Z1642⟩,⟨(R u121 Z2548 121),(R (R Z7739 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u84 Z891 84),Z5418,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1847 99),(R Z6859 u108 108),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2952 121),(R (R Z4399 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4515 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u67 67),(R (R Z5467 u50 50) u114 114),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1914 117),(R (R Z6995 u28 28) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4820 u50 50) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5638 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u74 Z2171 74),(R (R Z7360 u28 28) u92 92),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3424⟩,⟨⟨Z519,(R Z4977 u78 78),Z519,Z519⟩,⟨(R Z1496 u125 125),Z5821,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2407,(R (R Z7591 u28 28) u92 92),Z2407,Z2407⟩,Z3633⟩,⟨⟨(R u71 Z749 71),Z5314,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6678,Z1712,Z1712⟩,⟨Z2666,(R (R Z7766 u28 28) u92 92),Z2666,Z2666⟩,(R (R Z4027 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4647 u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5509,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1992 7),(R (R Z7178 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3119 u92 92)⟩,⟨⟨(R u7 Z337 7),(R Z4852 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5679 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z7420,Z2246,Z2246⟩,Z3469⟩,⟨⟨Z555,(R Z5013 u78 78),Z555,Z555⟩,⟨Z1565,Z5974,Z1565,Z1565⟩,⟨(R Z2451 u127 127),(R (R Z7650 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3716⟩,⟨⟨Z794,(R Z5341 u38 38),Z794,Z794⟩,⟨(R u99 Z1793 99),(R (R Z6769 u28 28) u92 92),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7843 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4744 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1103,(R (R Z5560 u50 50) u114 114),Z1103,Z1103⟩,⟨(R Z2052 u38 38),(R Z7244 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z4883 u50 50) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1319,(R (R (R Z5732 u38 38) u50 50) u114 114),Z1319,Z1319⟩,⟨Z2262,Z7459,Z2262,Z2262⟩,Z3524⟩,⟨⟨Z641,(R Z5209 u22 22),Z641,Z641⟩,⟨(R Z1604 u127 127),Z6270,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2490,(R Z7719 u108 108),Z2490,Z2490⟩,Z3757⟩,⟨⟨(R u65 Z845 65),(R Z5381 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R (R Z6839 u28 28) u92 92),Z1830,Z1830⟩,(R u56 (R u54 Z2890 54) 56),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4786,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5601 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z7298,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨(R u74 Z476 74),(R Z4950 u78 78),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1390 u92 92),(R (R Z5777 u50 50) u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2344 u125 125),(R (R Z7526 u28 28) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3589⟩,⟨⟨(R u7 Z713 7),(R (R Z5266 u22 22) u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u92 92),Z6502,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2620,(R (R (R Z7744 u28 28) u92 92) u108 108),Z2620,Z2620⟩,Z3861⟩,⟨⟨(R u84 Z902 84),(R (R Z5425 u50 50) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1854 99),(R Z6874 u108 108),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u121 Z2957 121),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4556,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),Z5479,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,Z7003,Z1957,Z1957⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z321 71),Z4830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5657 u38 38) u50 50) u114 114),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2196,Z7367,Z2196,Z2196⟩,Z3430⟩,⟨⟨Z526,(R Z4982 u78 78),Z526,Z526⟩,⟨(R u126 Z1533 126),(R Z5837 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2423,(R (R Z7595 u28 28) u92 92),Z2423,Z2423⟩,Z3661⟩,⟨⟨Z770,(R Z5326 u127 127),Z770,Z770⟩,⟨Z1740,(R Z6694 u108 108),Z1740,Z1740⟩,⟨(R u56 Z2683 56),Z7774,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4675 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5515 u50 50) u114 114),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7186,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4862 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R (R Z5687 u50 50) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,(R (R Z7444 u28 28) u92 92),Z2250,Z2250⟩,Z3475⟩,⟨⟨(R u74 Z574 74),(R (R (R Z5023 u50 50) u78 78) u114 114),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1579,Z5998,Z1579,Z1579⟩,⟨Z2459,Z7679,Z2459,Z2459⟩,Z3727⟩,⟨⟨Z804,(R (R Z5346 u50 50) u114 114),Z804,Z804⟩,⟨(R u99 Z1799 99),(R Z6775 u108 108),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u56 Z2830 56),(R Z7851 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4255⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4769 u22 22),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1110,(R Z5571 u127 127),Z1110,Z1110⟩,⟨Z2067,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2067,Z2067⟩,Z3319⟩,⟨⟨(R u1 Z398 1),(R (R Z4889 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u92 92),Z5754,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2295,Z7476,Z2295,Z2295⟩,Z3548⟩,⟨⟨(R Z649 u78 78),(R Z5222 u22 22),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6334 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),(R Z7728 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3762⟩,⟨⟨(R u65 Z853 65),Z5395,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R (R (R Z6844 u28 28) u92 92) u108 108),Z1834,Z1834⟩,(R u57 Z2939 57),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4793 u50 50) u114 114),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1145 7),Z5610,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨(R u74 Z486 74),(R Z4954 u78 78),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1447,(R Z5788 u127 127),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z7533,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R Z5272 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u92 92),(R (R Z6538 u28 28) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u99 Z2645 99),(R (R Z7754 u28 28) u92 92),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3866⟩,⟨⟨(R Z938 u20 20),Z5433,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1863,Z6911,Z1863,Z1863⟩,(R (R u121 Z2964 121) u125 125),Z4435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33016 ok33016)
