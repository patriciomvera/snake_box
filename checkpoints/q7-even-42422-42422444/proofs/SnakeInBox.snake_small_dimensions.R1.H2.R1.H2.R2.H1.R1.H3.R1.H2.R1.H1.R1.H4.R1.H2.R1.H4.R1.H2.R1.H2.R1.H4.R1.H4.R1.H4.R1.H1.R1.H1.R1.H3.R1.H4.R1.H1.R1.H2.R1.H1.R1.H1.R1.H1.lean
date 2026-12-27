import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 15435874328) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 8855473103149164445786) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101264032) (lf 7453376403172240179226) (lf 15101264032) (lf 15101264032))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 8264952087519248678956) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 2007134) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071985919098699946) (lf 7674728336952530599984) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 963869285364187188) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 12214288438) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 828744804203675660) (lf 7449747535) (lf 7449747535)) (lf 2007269)) (node (node (lf 50031738707987) (lf 15033524320) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759956) (lf 126456722931776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068102) (lf 12349243412) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 8264916049926136627228) (lf 3422871587) (lf 3422871587)) (node (lf 869299194305118368) (lf 16442785800) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007331) (lf 891800693458386976) (lf 15504007331) (lf 15504007331))) (node (node (lf 11611021453) (lf 85770966892568) (lf 11611021453) (lf 11611021453)) (node (lf 101166882275464) (lf 8855301941074556616748) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166948361) (lf 6493929528659879837704) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 13557497930) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29138736029715) (lf 1026920779659116598) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688749) (lf 136351656640566) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 7969786150348663422988) (lf 62128917192777) (lf 62128917192777)) (lf 16577781975)) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669463) (lf 8634112159970596012096) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 7305604289999667413014) (lf 66526426767385) (lf 66526426767385)) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 1080949679992553500) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 1103492969447112726) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7969759143044550311974) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 128651921014808) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 7969741112153366380552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 7969930296323065118788) (lf 1974385) (lf 1974385))) (node (node (lf 47830433718291) (lf 128651921014842) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686381) (lf 9150639002936354357302) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 828744804740546580) (lf 16174948497) (lf 16174948497)) (lf 2015470)) (node (node (lf 846764701413228684) (lf 1117024658043895920) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622837) (lf 126458199326806) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 7305703369191469744150) (lf 120410684874907) (lf 120410684874907)) (lf 3195179))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 131951865233436) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1103490772168654896) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 118758396592166) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288604689) (lf 900814492534374444) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511117) (lf 7896071253637961613364) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415693) (lf 107761266884616) (lf 14027415693) (lf 14027415693)) (node (lf 811091) (lf 118761215164496) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 13422878792) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 16643981370) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 6493992585651732906004) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 12819112095) (lf 981884780365135896) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 128658162139236) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 114359276273686) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473717)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 123705863938193) (lf 1117010363385823256) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926222913568) (lf 8855491120846208843872) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 7305658338692754096160) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 8633895976193365557292) (lf 12416508069) (lf 12416508069)) (node (lf 8486466154191170060422) (lf 76974940848136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726061) (lf 118759067680816) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 1116991672695062580) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 105565330604086) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (lf 8121147479)) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 8043744292016778559552) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 107762072190996) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277077))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 810733698726395932) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1103490769752735756) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 130852622024736) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 9060171800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 123156845821996) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502125765) (lf 675614717204676616) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 118759604600920) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465157) (lf 1080963975456096310) (lf 29139004465157) (lf 29139004465157)) (node (lf 62125695672337) (lf 8855401025763917086774) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298454544) (lf 972878683977744396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 206716307161176)) (node (node (lf 88521223397525) (lf 1080981567373705302) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925142) (lf 117661166649416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 6493974572352735019030) (lf 136904298930377) (lf 136904298930377)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 8412580074508629049372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 16442933274) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 101166210596902) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433759) (lf 900805696441352220) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458404) (lf 100067638165556) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175256455500754599946) (lf 7969786148149640167432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792661942320) (lf 13154107460) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 47832447049751) (lf 136348502523962) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174817457) (lf 981890277923356730) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906933904) (lf 82473304375316) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16510730430)) (node (node (lf 2214846491) (lf 1053928081825431576) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 123159932829786) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 891813891356016662) (lf 120410617757850) (lf 120410617757850)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 8486484144393913319452) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 2007224) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 972878685991010346) (lf 1925227) (lf 1925227))) (node (node (lf 10805715085) (lf 963864887317676076) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513093) (lf 108860778528776) (lf 15906513093) (lf 15906513093)) (node (lf 2023669) (lf 15972810846) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346057) (lf 1026930675263766600) (lf 48929945346057) (lf 48929945346057)) (node (lf 819754100241744018) (lf 1117012562409111610) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775720983) (lf 6494019607249497178132) (lf 52232775720983) (lf 52232775720983)) (lf 3227913)) (node (node (lf 855771900802187414) (lf 136347495383064) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356211743) (lf 131956831289446) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338081) (lf 130851950936086) (lf 6510338081) (lf 6510338081)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 1053965465221333016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389105) (lf 1103464381204840456) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 891813892027105312) (lf 6913024067) (lf 6913024067))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 981879282807029804) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 6272559592575707807752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 104465953439806) (lf 1941733) (lf 1941733))) (node (node (lf 14161191059) (lf 864791193073483830) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 7969732107153134878732) (lf 14027448519) (lf 14027448519)) (lf 7986667575)) (node (node (lf 981871590588432522) (lf 15704612970) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11437512784544503578646) (lf 8855401031261475225664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 108861583835156) (lf 66526963769431) (lf 66526963769431)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 1103496267847827476) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 7969786163542802956324) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81605370723245044590002182) (lf 1105944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 131952938975276) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502125705) (lf 6493974564656153624584) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943847) (lf 107764890763326) (lf 16040943847) (lf 16040943847))) (node (node (lf 99516339626131) (lf 475147) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795126800) (lf 9150566945342316298294) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948559) (lf 107761535320076) (lf 16174948559) (lf 16174948559)) (lf 136905708437720)) (node (node (lf 103914386186389) (lf 1053962168901124186) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288719541) (lf 126457259802696) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354006221000) (lf 87970996813846) (lf 136354006221000) (lf 136354006221000)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 9150449837458353291292) (lf 15369281699) (lf 15369281699)) (node (lf 13490495683) (lf 16442982432) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526567) (lf 7453376409769309945894) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187857) (lf 10470121500) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 8855256909476329340980) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 936849886690279432) (lf 15772278987) (lf 15772278987)) (node (lf 132507057660081) (lf 7969930297422576746566) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145171) (lf 12885426187) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 13422362682) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 6125039689778361270292) (lf 5839151123) (lf 5839151123)) (lf 3260675)) (node (node (lf 2080595991) (lf 981879282806915096) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 131956025983066) (lf 12953559221) (lf 12953559221)) (node (lf 794653) (lf 12349259798) (lf 794653) (lf 794653)) (lf 3522861))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 9150593952646429409308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 16443277380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 7969903260431649685546) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 1116987274648551468) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 128654940913716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756332376260) (lf 972852292611670024) (lf 129756332376260) (lf 129756332376260)) (lf 2023651)) (node (node (lf 48930482233353) (lf 1117002667811340360) (lf 48930482233353) (lf 48930482233353)) (node (lf 169328347856916) (lf 1035953265466703930) (lf 169328347856916) (lf 169328347856916)) (node (lf 65427317907527) (lf 828759098391920660) (lf 65427317907527) (lf 65427317907527)) (lf 3178765)) (node (node (lf 53328528777241) (lf 1053947873035026456) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732412989545260630046) (lf 136355548954736) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288977) (lf 7305649328194964455450) (lf 6510288977) (lf 6510288977)) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 1103486371437723656) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 104464342564896) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887652990688889487364) (lf 9059893259) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 828759099600830600) (lf 105564659515436) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 7969660047360073564168) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 936857586492899398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 12214951990) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 747674510265991180) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 2214830107) (lf 16644104312) (lf 2214830107) (lf 2214830107)) (node (lf 101717107957911) (lf 8855446067257749012544) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 118757188632596) (lf 66526426882073) (lf 66526426882073)) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 8855256896282189807644) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 134702523662358) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 108862657576996) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1433745) (lf 119855827861528) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438154) (lf 8412697176895033917484) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311039013001) (lf 87970057289736) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943791) (lf 7674737355146901635140) (lf 16040943791) (lf 16040943791))) (node (node (lf 98966516703378) (lf 123154631229498) (lf 98966516703378) (lf 98966516703378)) (node (lf 16174686383) (lf 8634103147273783115830) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 118756651761676) (lf 16174948553) (lf 16174948553)) (lf 2007229)) (node (node (lf 103914654638221) (lf 1117018060974129252) (lf 103914654638221) (lf 103914654638221)) (node (lf 136902151184567) (lf 8265123239698251857992) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107586635) (lf 7305658333195195957270) (lf 6107586635) (lf 6107586635)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 123155772080156) (lf 15369347237) (lf 15369347237)) (node (lf 13490495621) (lf 16443015204) (lf 13490495621) (lf 13490495621)) (node (lf 131407143297191) (lf 108862791794726) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 1116978478823964700) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 981883680853540916) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509461699) (lf 7305766411889671651336) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507124760752) (lf 118760544075846) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 963870385950048390) (lf 1035933476472012864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187603) (lf 15301640250) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 7305631310497920057364) (lf 14698602707) (lf 14698602707)) (lf 3326211)) (node (node (lf 6375596055) (lf 819754091852234776) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 128657893703776) (lf 12685058205) (lf 12685058205)) (node (lf 53332690001951) (lf 7674737329858134196246) (lf 53332690001951) (lf 53332690001951)) (lf 3309873))) (node (node (node (lf 9740205143287027277830) (lf 3359091) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290339) (lf 9150666010240467468316) (lf 12282290339) (lf 12282290339)) (node (lf 118211393167559) (lf 16443326538) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071986469458690250) (lf 972878686393663536) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027202705) (lf 864790093561856052) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8412697181293080428596) (lf 4228259887) (lf 4228259887)) (node (lf 129756332327052) (lf 130851011411976) (lf 129756332327052) (lf 129756332327052)) (lf 1859763)) (node (node (lf 10330573015638421438472) (lf 14630871130) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 891813891221798932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326221)) (node (node (lf 53330676293657) (lf 14362001432) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292335) (lf 8855446081551400173658) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738332016672) (lf 93468823470106) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 15704342552) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028272) (lf 8855491117547673960538) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101198496) (lf 108861986488346) (lf 15101198496) (lf 15101198496))) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 8855247897879028072492) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 16443621486) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 107763951239216) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 1026919680147488820) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 981884780365168694) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 7305586270103599759372) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 85232590831888008332066826) (lf 15301927012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 128655746220096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972895731106496662) (lf 7305793440084505690132) (lf 972895731106496662) (lf 972895731106496662)) (lf 3293455))) (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 8633850931400998748188) (lf 6644097059) (lf 6644097059)) (node (lf 869299194305052832) (lf 1103472078054785036) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442819) (lf 108862389141536) (lf 15772442819) (lf 15772442819))) (node (node (lf 10537246853) (lf 94567060045848) (lf 10537246853) (lf 10537246853)) (node (lf 101166882259080) (lf 109962706092076) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852041) (lf 828744803935240200) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833839) (lf 972891881070067792) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004465171) (lf 1026920777309929483) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 8043744286519220420662) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 96766418878476) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943)) (node (node (lf 2214830101) (lf 1026938371845161046) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 8855473088855513284672) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 8781343815899115896854) (lf 123709622509769) (lf 123709622509769)) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 1116978477548388380) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 1103500666028621846) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 7969786164642314584102) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 131950455947288) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8634103141776224976940) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819656) (lf 747672311242735624) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856716849) (lf 114362363281476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 128649974464523) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766673) (lf 9150666024534118629430) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 7305586274501646270484) (lf 132506252353737) (lf 132506252353737)) (lf 16510730430)) (node (node (lf 846763051944411276) (lf 774704900767711256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711688377) (lf 128657222615126) (lf 16711688377) (lf 16711688377)) (node (lf 14698561738) (lf 7969786155846221561878) (lf 14698561738) (lf 14698561738)) (lf 3244331))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 1103496269726875696) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108012517094375590) (lf 7969786166841337839658) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577741) (lf 8043645206227906461748) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906463941) (lf 7674737322161552801800) (lf 15906463941) (lf 15906463941)) (node (lf 811059) (lf 130855843250256) (lf 811059) (lf 811059))) (node (node (lf 48929945346069) (lf 13422911560) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170899) (lf 1026938369496236090) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 7305658332095684329492) (lf 981902380672499858) (lf 981902380672499858)) (lf 3383707)) (node (node (lf 10671579287) (lf 1026920777309929496) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 131956697071716) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393488019486) (lf 972859989193064470) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506485)))) (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 123708011454621) (lf 1026940568519524376) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421881) (lf 9150621013826612281444) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 7674593220167616217120) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 11208532105) (lf 8855256905078282829868) (lf 11208532105) (lf 11208532105)) (node (lf 8486466157489772093574) (lf 5534689829625983565832) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 130853695766576) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 7896071254737473241142) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 84671790792716) (lf 7449731143) (lf 7449731143)) (lf 8121147447)) (node (node (lf 711654513434574986) (lf 15435874315) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638307581975) (lf 8265105220901695832128) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 7674737328758622568468) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 7084360458003596869660) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 16442818572) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 7305658340891777351716) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 139275) (lf 105562176487448) (lf 139275) (lf 139275)) (node (lf 58827831861283) (lf 125355869110316) (lf 58827831861283) (lf 58827831861283)) (node (lf 110514274869385) (lf 82472499068936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 14497022040) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 1116992772206690358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 9150548930943806783542) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716473473078722576) (lf 101164465766412) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 25233924214)) (node (node (lf 88521223397517) (lf 1117010364392734806) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076626847213796245654) (lf 119860189937736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570696) (lf 828750302432985110) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 8486367050803601473564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530236715075) (lf 1103473178908606496) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 12349390886) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695903) (lf 10469212167) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458380) (lf 7896026217641687826484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12175328513094792527882) (lf 96766150443016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723467824) (lf 130855037943876) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84022336846697872777953286) (lf 136348770959418) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 1008911876090232890) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 6272586620770541846548) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 2214846487) (lf 819749693805658136) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 125358956118106) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410617757850) (lf 936849887629803542) (lf 120410617757850) (lf 120410617757850)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 9150566931048665137180) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 16443228222) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 12349423658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 123157382692916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027366541) (lf 111059801817096) (lf 14027366541) (lf 14027366541)) (lf 2007267)) (node (node (lf 18143619751945) (lf 1035937874518523976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 1026943867054456890) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 828755799856988180) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 1318945) (lf 12885426200) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 136354877866086) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018385) (lf 6272613645666841002010) (lf 53332690018385) (lf 53332690018385)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079196) (lf 1080989262411497496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691389089) (lf 1103469878763061256) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459523) (lf 972878685319921696) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 1035922479140782124) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964805) (lf 6493920521460625080328) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 12752191550) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 12214255623) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 90169349013516) (lf 16040730831) (lf 16040730831)) (lf 2040055)) (node (node (lf 1286173) (lf 16107233392) (lf 1286173) (lf 1286173)) (node (lf 11437512780695877238806) (lf 8412697187890150195264) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 111060607123476) (lf 53332287348761) (lf 53332287348761)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3342675) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 8043600157037493141532) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 16442884116) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 96768029491236) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187979) (lf 196619) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 136350985551916) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311039013061) (lf 828750301493461000) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411994831) (lf 108864402407486) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516339626117) (lf 1138746) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 8412724203990356328502) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 7674737324360576057356) (lf 123709085573321) (lf 123709085573321)) (lf 136905708437688)) (node (node (lf 103914386186381) (lf 1117012563684425818) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416639157) (lf 128656283091016) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454570696) (lf 7305649325995941199894) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 109961632350236) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1103473179177041956) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 7674737338654227218470) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1140957193) (lf 963856091224653852) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511147) (lf 9150404814656219037748) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 972878683709308936) (lf 14698504387) (lf 14698504387)) (node (lf 132507124990160) (lf 936857580453101638) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118209782210711) (lf 12886040640) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 14362001466) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 6272613642368306118676) (lf 6107586627) (lf 6107586627)) (lf 3285391)) (node (node (lf 4228112411) (lf 1008900880973791256) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 136354072559706) (lf 12953559213) (lf 12953559213)) (node (lf 191321466421276) (lf 104463671476246) (lf 191321466421276) (lf 191321466421276)) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 8855464061865049227292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113812943986883) (lf 1103500669249847366) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407546245323) (lf 111062083518506) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 114362766885004) (lf 118756383326216) (lf 114362766885004) (lf 114362766885004)) (lf 2023635)) (node (node (lf 10330573015638421454868) (lf 14362402902) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1387137825643986964) (lf 1080989262411497530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 7969786154746709934100) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 53330676293661) (lf 1116998268757737496) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 8634085150467459645526) (lf 12953575607) (lf 12953575607)) (node (lf 6510288929) (lf 7305658335394219212826) (lf 6510288929) (lf 6510288929)) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 774704901707366428) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 1103489669972656136) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 7674728328156437577760) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652997285959254020) (lf 1105931) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101166882275492) (lf 7896071249239915102252) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964745) (lf 666607517949919240) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929871) (lf 972886383511928902) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 7969759128750899150860) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 15944730714125) (lf 16643981323) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091751) (lf 9150593972437638709312) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 9932881940) (lf 66526963769417) (lf 66526963769417)) (lf 3162395))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338083) (lf 864776894657544220) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 1103486372377247766) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 118758262374436) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 123154362794008) (lf 1695889) (lf 1695889)) (node (lf 1053936882281627786) (lf 9150566939844758159404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 972891882211819716) (lf 7969732104954111623176) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911055) (lf 7969885260326791331908) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966046916740) (lf 125353386082362) (lf 98966046916740) (lf 98966046916740)) (node (lf 132504104607919) (lf 8855464076158700388406) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027399313) (lf 5903633724897170210836) (lf 14027399313) (lf 14027399313)) (lf 1941693)) (node (node (lf 103914386137229) (lf 1117018061242564708) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622839) (lf 119861129461846) (lf 16711622839) (lf 16711622839)) (node (lf 6107586587) (lf 91269531746326) (lf 6107586587) (lf 6107586587)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 125354795368476) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 16443031590) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 8781541983078813581350) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731785) (lf 810742494416699403) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059277) (lf 1008905279020417076) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058124478159274122) (lf 7305793433487435923464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506990543024) (lf 13288325190) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 963870386419851398) (lf 1080969472745799744) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959873587) (lf 15435874362) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 7969714097152671875092) (lf 14430134467) (lf 14430134467)) (lf 3449251)) (node (node (lf 6375858207) (lf 864790088797028376) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 131956428636256) (lf 12684992669) (lf 12684992669)) (node (lf 52232909938719) (lf 7969885235038023893014) (lf 52232909938719) (lf 52232909938719)) (lf 3375413))) (node (node (node (lf 13490004101) (lf 3391859) (lf 13490004101) (lf 13490004101)) (node (lf 15503515811) (lf 6715425585324827770924) (lf 15503515811) (lf 15503515811)) (node (lf 127007486189767) (lf 1103500669920936016) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458690218) (lf 12349472816) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7674638256168252833928) (lf 12080701492) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 8486484157588052852788) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 1269787) (lf 15033171975) (lf 1269787) (lf 1269787)) (node (lf 103916265447573) (lf 119859653066816) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 936849887495585812) (lf 135804250415303) (lf 135804250415303)) (lf 3162383)) (node (node (lf 53330676293649) (lf 14630469656) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819292319) (lf 9150593986731289870426) (lf 12819292319) (lf 12819292319)) (node (lf 123709622460577) (lf 101165405290522) (lf 123709622460577) (lf 123709622460577)) (lf 3309887))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 16107044888) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028256) (lf 9150639022727563657306) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709555343520) (lf 118757591285786) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 5460866824533992112136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726117) (lf 7969885249331675054128) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 1026919677798285323) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1080963973643714614) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 82472767504396) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 120407194837147) (lf 15301640203) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002857884217955877012) (lf 131954281152576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 7453367392674450538516) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326223))) (node (node (node (lf 1335435) (lf 3260747) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 8855211860285916020764) (lf 11208532131) (lf 11208532131)) (node (lf 869298094524989600) (lf 1103475376589717516) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15772442787) (lf 972865486751203360) (lf 15772442787) (lf 15772442787))) (node (node (lf 11610988677) (lf 98965106622488) (lf 11610988677) (lf 11610988677)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 7305586267904576503816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503521126143398363182) (lf 114361558089808) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 1035927978913873974) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 8265105215404137693238) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 891813890684928012) (lf 62127843385361) (lf 62127843385361)) (lf 16577650871)) (node (node (lf 2214830093) (lf 1035945571099918422) (lf 2214830093) (lf 2214830093)) (node (lf 7010591510958326464662) (lf 8855491103254022799424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 6051252714582900473878) (lf 136904298930391) (lf 136904298930391)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 105563585773596) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235375299) (lf 16442900502) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 891813892429758502) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 136348502523928) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211803272) (lf 91268592222216) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 202317723713616) (lf 972885277960503364) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47830836387863) (lf 131950455947322) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 12885426234) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085524113) (lf 7674521155976508391444) (lf 123709085524113) (lf 123709085524113)) (lf 2015422)) (node (node (lf 846764701413179532) (lf 10469212184) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1116998273120780468) (lf 131955757547606) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14698561690) (lf 96767089967126) (lf 14698561690) (lf 14698561690)) (lf 3260715))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 8043744272225569259548) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 16443113520) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 96768432144426) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436219409) (lf 11543085067) (lf 5436219409) (lf 5436219409)) (node (lf 103915460010125) (lf 109963242962996) (lf 103915460010125) (lf 103915460010125)) (node (lf 13624713357) (lf 7969885227341442498568) (lf 13624713357) (lf 13624713357)) (node (lf 679987) (lf 14496284760) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 963880280480464968) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388643) (lf 1026940568519524410) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 747678908312502292) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 12819095707) (lf 475160) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244511) (lf 136354743648356) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913148743045081579550) (lf 118757322850326) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522869)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 1053962166686400536) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421873) (lf 8855491123045232099428) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 747685505382268960) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 12416589991) (lf 9150404810258172526636) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489704943750) (lf 5903624711100845686792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974509) (lf 891817192172601406) (lf 1974509) (lf 1974509))) (node (node (lf 10403094675) (lf 100064618299446) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 8043645207327418089526) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 6272613637970259607564) (lf 7449862223) (lf 7449862223)) (lf 7986798679)) (node (node (lf 8043492070650799079562) (lf 15436177510) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437260579116744491030) (lf 8412679173491640680512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 7969885233938512265236) (lf 1777753) (lf 1777753)) (lf 3211543))) (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 98966515908636) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 1103464382010146836) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542244) (lf 7969759141945038684196) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385041) (lf 109960223064088) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 126455380754476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013063) (lf 7305604282303086018568) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175194319) (lf 1507422) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182728842672787832836) (lf 475143) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448521) (lf 12349177868) (lf 14027448521) (lf 14027448521)) (lf 206716307161176)) (node (node (lf 103914654638235) (lf 1117010363385823243) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 7305631311597431685142) (lf 123159866687688) (lf 123159866687688)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 8633941003393546321948) (lf 11611185315) (lf 11611185315)) (node (lf 55530236715013) (lf 1103486373048336416) (lf 55530236715013) (lf 55530236715013)) (node (lf 13208400238163494748198) (lf 7674728331454972461094) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (node (lf 1351104630041640972) (lf 8264961099116549947444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198019) (lf 882806691161735176) (lf 13893198019) (lf 13893198019)) (node (lf 132507192107217) (lf 7969903275824812474438) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517438318590189256710) (lf 12885426183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 1035933474257109050) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 828747003763834900) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 4228128799) (lf 864785690750451736) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 126458467762266) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794715) (lf 972878684648833046) (lf 794715) (lf 794715)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 8486511165991677591580) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 1103490773510832196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 108863060230186) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940557) (lf 1026915282369413164) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 125356405981236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906513037) (lf 7969930263337716285448) (lf 15906513037) (lf 15906513037)) (lf 2007251)) (node (node (lf 48930482233365) (lf 1053952273028038728) (lf 48930482233365) (lf 48930482233365)) (node (lf 29140480991253) (lf 1053965465221333050) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470535) (lf 7305676346494193844244) (lf 52232641470535) (lf 52232641470535)) (lf 3293449)) (node (node (lf 35736342749209) (lf 981890277923356696) (lf 35736342749209) (lf 35736342749209)) (node (lf 11732417495893935505438) (lf 131957099724906) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018337) (lf 7305631313796454940698) (lf 53332690018337) (lf 53332690018337)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 1117021358502264856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 1103473177297993736) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 101165807943712) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 1053936877918699564) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 828743704423596040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 972885284000301124) (lf 1941677) (lf 1941677))) (node (node (lf 12013723795) (lf 12214919222) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 7305658327697637818380) (lf 13893198023) (lf 13893198023)) (lf 16712130791)) (node (node (lf 18143888236565) (lf 16107044875) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437512784544503480342) (lf 9150566950839874437184) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 936830092662407188) (lf 66526426882121) (lf 66526426882121)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 8264961085922410414108) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1103469879702585366) (lf 13356277955) (lf 13356277955)) (node (lf 130307497681093) (lf 7674728330355460833316) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1187975) (lf 1138712) (lf 1187975) (lf 1187975)) (node (lf 783720904639398026) (lf 8412679162496524402732) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455598217) (lf 7305631303900850290696) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994799) (lf 114361960628286) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 810733704834072708) (lf 117656804573242) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751783085) (lf 8855446061760190873654) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595529) (lf 7969885229540465754124) (lf 132505178595529) (lf 132505178595529)) (lf 1121531563521802424)) (node (node (lf 88521223348365) (lf 1035951068658057312) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297269) (lf 131954818023496) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007624) (lf 90170020102166) (lf 136354476007624) (lf 136354476007624)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 117658213859356) (lf 12148121765) (lf 12148121765)) (node (lf 15369543875) (lf 1103475378200330276) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 7969885243834116915238) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731789) (lf 981870489734168604) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 864790088797077556) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246211) (lf 101164197330952) (lf 15772246211) (lf 15772246211)) (node (lf 132507124990128) (lf 114362497499206) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 819742003734659206) (lf 963875882702389312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 14630469690) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 6493974571253223391252) (lf 6107586579) (lf 6107586579)) (lf 3293443)) (node (node (lf 6375596059) (lf 1053936877918584856) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 125359358771296) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 7305793441184017317910) (lf 53332690034775) (lf 53332690034775)) (lf 3211569))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 8855473069064303984668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118210990497987) (lf 134703462727750) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407411962059) (lf 118758665027626) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 819754097288069172) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (node (lf 129756332376204) (lf 8781623031379431981064) (lf 129756332376204) (lf 129756332376204)) (lf 2023603)) (node (node (lf 10330573011789929414664) (lf 14362001419) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 169328347742228) (lf 1117021358502264890) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151174) (lf 96766955749396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 35736342700049) (lf 13422362648) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575599) (lf 9150593984532266614870) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 828755800259641370) (lf 6510223393) (lf 6510223393)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 94568469331996) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 1103490769484300296) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 107762877497376) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 117656804573195) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768164659336) (lf 8486367059599694495788) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 81372987424776) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929839) (lf 108863999950918) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7748434236364146507923) (lf 981884783385329718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 93467883945996) (lf 53331750412361) (lf 53331750412361)) (lf 2023639)) (node (node (lf 1946378261) (lf 16644137080) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 8486529200181396406336) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 130851816718356) (lf 53332287234073) (lf 53332287234073)) (lf 3195163))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404707) (lf 10469457948) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 1103489670912180246) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 828755801064947750) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302667) (lf 125353386082328) (lf 1302667) (lf 1302667)) (node (lf 1053937981793255562) (lf 8634085127377715462188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7969930299079227113608) (lf 90169080578056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911023) (lf 891820484667686980) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966516703364) (lf 125351036928011) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953460909) (lf 9150611981338590085174) (lf 12953460909) (lf 12953460909)) (node (lf 16175079633) (lf 6051207677487115059220) (lf 16175079633) (lf 16175079633)) (lf 16376496316)) (node (node (lf 720662262378037388) (lf 1117019160485757030) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 123159664394326) (lf 12953526453) (lf 12953526453)) (node (lf 6107521051) (lf 7305676347593705472022) (lf 6107521051) (lf 6107521051)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 126454307012636) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 1103478677137915946) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846534) (lf 936839988267057190) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511141) (lf 7379562419573154644020) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415749) (lf 7674728314962298044424) (lf 14027415749) (lf 14027415749)) (node (lf 974947) (lf 130855172161606) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 1080969473014235200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 15704342586) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 87970862596116) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 10805829787) (lf 12080021528) (lf 10805829787) (lf 10805829787)) (node (lf 864795044384964764) (lf 136354475212896) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 105784551419033653416149022) (lf 891795195900248086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797))) (node (node (node (lf 13490069641) (lf 3424627) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 7084360466799689891884) (lf 12282355879) (lf 12282355879)) (node (lf 127008023060679) (lf 16443375696) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071986469458493610) (lf 7969849220534656024624) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 12080021515) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8855419039062914973748) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 81373255860236) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450)) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 972878684514615316) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 87045020344130017658339344) (lf 15033171992) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144030826654) (lf 8634103167064992415834) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101264080) (lf 12349292570) (lf 15101264080) (lf 15101264080)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 16643981336) (lf 106113677893777) (lf 106113677893777)) (node (lf 1441187619047604256) (lf 9150666044325327929434) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 6125057710773940551712) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 8264961094718503436332) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 7305541231908302716936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941739) (lf 108863462883376) (lf 1941739) (lf 1941739))) (node (node (lf 3422740499) (lf 1080962875676033076) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 1116992771199549494) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 6272586616372495335436) (lf 7449731147) (lf 7449731147)) (lf 8121147495)) (node (node (lf 120407060603027) (lf 15301959780) (lf 120407060603027) (lf 120407060603027)) (node (lf 9002857885867424645268) (lf 136352327729216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 882786897133862932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3342667) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 6715425576528734748700) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1103478675124649996) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 118757993938976) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11611119757) (lf 100064618266648) (lf 11611119757) (lf 11611119757)) (node (lf 58827831877675) (lf 119858310889516) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 7969669054559328321544) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194347) (lf 13960151120) (lf 16175194347) (lf 16175194347))) (node (node (lf 29138736029701) (lf 1080963975187660854) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446957) (lf 8486466144289054965814) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396644407632502259728) (lf 936849886958714892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2039929)) (node (node (lf 1946329101) (lf 1053959969609433174) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651925158) (lf 9150639008433912496192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 6125039690877872898070) (lf 136903762043081) (lf 136903762043081)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 7896071240443822080028) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 1103490770692259866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 972878685722574886) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 819740903148535836) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 7084369478396991160372) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 93467615510536) (lf 1663051) (lf 1663051)) (node (lf 202317723713584) (lf 118760409858116) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832447000599) (lf 131948912001035) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460881) (lf 963875879145439290) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353681) (lf 7969669061156398088212) (lf 132506252353681) (lf 132506252353681)) (lf 1949886)) (node (node (lf 1302559) (lf 1035913683047514136) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 136353804124246) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698496154) (lf 855785094336987158) (lf 14698496154) (lf 14698496154)) (lf 3309867))) (node (node (node (lf 1122439) (lf 3539307) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 9150548916650155622428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 134704671424600) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 855785095679164458) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 11543863340) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 117659824472116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906463885) (lf 891787499318853640) (lf 15906463885) (lf 15906463885)) (node (lf 1666396739890462770) (lf 130856380121176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233367) (lf 1008916276754251848) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388627) (lf 1080983764853276730) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 91269397528596) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)) (node (node (lf 12819095703) (lf 126450682773528) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 128658296356966) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 10067099670) (lf 1843297) (lf 1843297)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 864779649745649808) (lf 1035951066443415576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421857) (lf 1103463281693196296) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181492323) (lf 91270202834976) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 12416508041) (lf 11543199788) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 6051198663690790535176) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 972881985465417790) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 100059450884107) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8855301946572114755638) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 7305631306099873546252) (lf 14027448523) (lf 14027448523)) (lf 7986798647)) (node (node (lf 981871590655615114) (lf 15704342539) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11437512784544503578662) (lf 8486466149786613104704) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 891794096388620308) (lf 53332287348809) (lf 53332287348809)) (lf 3227927))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 9150395794262824747036) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1103486372243030036) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 93469494558756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 196615) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 128654404042796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 84671522357256) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194287) (lf 15973417070) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931262867980292) (lf 1105978) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124835161333678124) (lf 8486484158687564480566) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101206735) (lf 7674728317161321299980) (lf 15101206735) (lf 15101206735)) (lf 25233924184)) (node (node (lf 86322065875085) (lf 1035947770123173978) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653868811560468630) (lf 125357748158536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007638) (lf 7969714098252183502870) (lf 136354476007638) (lf 136354476007638)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 8855301932278463594524) (lf 12148056227) (lf 12148056227)) (node (lf 1459205866317692932) (lf 1103500666699710496) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143526599) (lf 107763280150566) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574581133446) (lf 10469212171) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510409228) (lf 8412535051706494795828) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698537163) (lf 891813890416492552) (lf 14698537163) (lf 14698537163)) (node (lf 132507191877809) (lf 111063962566726) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 12886007872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 1080969471201902650) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 84672327663636) (lf 5839151171) (lf 5839151171)) (lf 3219847)) (node (node (lf 6375612447) (lf 11543085080) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 128657491050586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 745501) (lf 101165136855062) (lf 745501) (lf 745501)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 8634085118581622439964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 1103500669115629636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 8781541985277836836906) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10805715081) (lf 1080958477897957420) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 126455917625396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 114358336749576) (lf 15906414733) (lf 15906414733)) (lf 2007219)) (node (node (lf 48929945329673) (lf 1080973870792310856) (lf 48929945329673) (lf 48929945329673)) (node (lf 169328347856932) (lf 1080987063388209210) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 93468420816916) (lf 47834326425623) (lf 47834326425623)) (lf 3326217)) (node (node (lf 35736342732825) (lf 1026926274868150296) (lf 35736342732825) (lf 35736342732825)) (node (lf 11732417495893667069982) (lf 136355146301546) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 87971265249306) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 1117024657037197336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557171377) (lf 134702523547656) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772459235) (lf 12349341728) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416589961) (lf 1080958476085575724) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 7305577260705321746440) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 13154844740) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 12214255627) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 7674593209172499939340) (lf 16040714443) (lf 16040714443)) (lf 16712130775)) (node (node (lf 18143888236557) (lf 16107266160) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957927) (lf 8634085138372831739968) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 114359142055956) (lf 48934106505241) (lf 48934106505241)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1103473178237517846) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 7969885242734605287460) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1302673) (lf 117656804573208) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 8634040091381441675308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 7969714090555602108424) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943823) (lf 118760007204926) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771907383428) (lf 119852807700491) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953460911) (lf 8486529194683838267446) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 108861046964236) (lf 15101206729) (lf 15101206729)) (lf 2007277)) (node (node (lf 103914654638229) (lf 1080989263955099748) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526455) (lf 136352864600136) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 828753600967917590) (lf 1794139) (lf 1794139)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 119857237147676) (lf 11611185285) (lf 11611185285)) (node (lf 15369576645) (lf 1103478676735262756) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941351) (lf 891803991993270310) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059301) (lf 12080070708) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772377291) (lf 12349145096) (lf 15772377291) (lf 15772377291)) (node (lf 1085498367919390896) (lf 972886377472131142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963857191810515078) (lf 981890277923356679) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187619) (lf 15033172026) (lf 3557187619) (lf 3557187619)) (node (lf 12470404365078690807826) (lf 828750302298767380) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3318163)) (node (node (lf 4228112407) (lf 1116987273641295896) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 126458870415456) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001999) (lf 107762206408726) (lf 53332690001999) (lf 53332690001999)) (lf 3244337))) (node (node (node (lf 9740205143286557491204) (lf 3539313) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419427) (lf 8855491083462813499420) (lf 11745419427) (lf 11745419427)) (node (lf 127007083520195) (lf 16443293766) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411765419) (lf 936849889374634032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027071633) (lf 819754091852234763) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 8412679166894570913844) (lf 3288719399) (lf 3288719399)) (node (lf 129755929673868) (lf 9127575560) (lf 129755929673868) (lf 129755929673868)) (lf 1859795)) (node (node (lf 10330573015638421454856) (lf 14630838362) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 882806691967041556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685)) (node (node (lf 53328528744465) (lf 963880277192015896) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953575583) (lf 8634112172065223917654) (lf 12953575583) (lf 12953575583)) (node (lf 53332287299617) (lf 7305676349792728727578) (lf 53332287299617) (lf 53332287299617)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 7895981168451274506268) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305118384) (lf 1103500665089097736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007363) (lf 7969885240535582031904) (lf 15504007363) (lf 15504007363))) (node (node (lf 10537279629) (lf 126452897726475) (lf 10537279629) (lf 10537279629)) (node (lf 101166211170440) (lf 8633941012189639344172) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120437257) (lf 5903633718300100444168) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 13289062470) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 981884783653765174) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 131953610063926) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 828759097855049740) (lf 62127843434569) (lf 62127843434569)) (lf 2023607)) (node (node (lf 1946378253) (lf 981902375571374166) (lf 1946378253) (lf 1946378253)) (node (lf 101717107859607) (lf 8855464081656258527296) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 828747003898052630) (lf 66526963769369) (lf 66526963769369)) (lf 3244315))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1053928081825677340) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 1103490770423824406) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 7305676356389798494246) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1433739) (lf 126452897726488) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 8855446056262632734764) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 7305658325498614562824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8855513644349823500462) (lf 108864805060676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238247673875) (lf 126452897726522) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686289) (lf 8855473083357955145782) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 6493929535256949604372) (lf 15101206673) (lf 15101206673)) (lf 16577847487)) (node (node (lf 846764701413228692) (lf 1117021359777448042) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136902151184565) (lf 125358687682646) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 93468555034646) (lf 52232909840411) (lf 52232909840411)) (lf 3162411))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 128653330300956) (lf 15369281669) (lf 15369281669)) (node (lf 1026930679425286276) (lf 16443064362) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 972868785286086694) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957257) (lf 94567060160556) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 105565196386356) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513099) (lf 7969876220142187741192) (lf 15906513099) (lf 15906513099)) (node (lf 974899) (lf 118760812511306) (lf 974899) (lf 974899))) (node (node (lf 18143619768341) (lf 1116998269764829248) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 16107044922) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 6272631656766815633428) (lf 14698569923) (lf 14698569923)) (lf 3514795)) (node (node (lf 10805829783) (lf 12214255640) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520478) (lf 108861718052886) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3424565))) (node (node (node (lf 900799099506311300) (lf 3539315) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503581351) (lf 98967589650476) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 16443441240) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062978719843958954) (lf 104465416306736) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 12080734260) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 8486511179185817124916) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 6051207673089068548108) (lf 6376005711) (lf 6376005711)) (lf 2040053)) (node (node (lf 50031738740763) (lf 15033171979) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424759972) (lf 125357211287616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 101165002637332) (lf 118211661586583) (lf 118211661586583)) (lf 3244303)) (node (node (lf 87046200935750735069642768) (lf 15301640216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 9150612001129799385178) (lf 1581121) (lf 1581121)) (node (lf 123709555343520) (lf 7305793443383040573466) (lf 123709555343520) (lf 123709555343520)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p30665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c1c043878e060e1a1bfc70306fd1cd637f8734831b02340c6418b811a062a244c06d0911122e036848a890b01b42424f23887a3c8a78dc04d1e353bb60358eeca0370c6c7e050198d221cf280bc10b027507f60fe80709f0f077c0348f86a02b188c01747cf90ea1f3a809c193026d3e9e06e8fa6a02313b439e500f8d2a0b9439e500d87ae402e34a82e88e63169c38b87309f1f0be4070840106591f067c787c0a0130f4c77e50078d2a13c27f1c5fb04253f767f183f0891b01b42464fd58d4e1d1a3d0cfdd0f411fee42087fa8297075c0a548278ffa209a3cdc8910f351ef60088fd50f7940160ef80ce9fa710d422f4f07811e3c1a788c04d1e2109c60318270816317840588fd3107d400e03390028f031e0405850038b4601fa7cfc0d51f3d400607c8511019d20a641480989fff0ce4067478990d21e227b8c7530ec9208643b8809100e102240ac08b012213d23ecc2fd1ee11dfe44988208ef702c43ec814c800f02c43bd877f112222043b28815000e11b226dc09109b53ff6035830b019d3fee29e86da9fef074c0428ff6800f001c03a4ff98716052a7fbc1050716053a7f7cfef09b53fd601980989fe71da43e14ff189f6017c217849908dd3fbe01080ce8f0b1e140584fed81621dec448876500e93fae02f816502991e1e2f787869fd31dec0584f759eea09c27f1cfe3016121ee44a887b0dcd3f9602f8fe49fcf1da43eb407981b6017c03c4fe5806e01c27c2c16501b60bdc0a5479180be3db20a5c05f029621043de826f001a00147c2414b80be1db43c8814a9fc71e043fcc8690ff11d3e00880b10e9e1d323e3c8410f8d2036440880c9f3b042c7df481b8ffa206a414cf9d01611df63be80b08f0f02c429488290ef504ae18786d280e700d402f80db032a01cc3c3812a9fc33f6c20441fd9f7a07f27efc7690ee90ab604382ac8fe322543f84fdd90d21f123bcc82d0ffa1de2028c08b01d60b7c0284fdb910e200a7eccaf11faf280c0928a5e9fab21043aa4fd390d21e02443c889110d1e0e3c180b09fa3057c1b84fcf86aa0dc27acc4030fdf3d643f74fcd850e0e9a7adcf5b06dd3f2e10584229f9314f436b4fc786aa0dba7e2c42510e703a443947878f0e224c3b34fc386aa0f2c3f7889711061caa7e0c513019d3e6e0738f9a9f7f01a40f3839d02a93eee1aa8fba8f7f22443df47b991021ee27dec7a90ed322043b44fa780c63e9a0a7c06101621f640a74fbb86de3ee611883ca9f6f225c3f74fb581ee17ec10a4fb3886e13e27d8c36f1f5f3d6c3954fad8a6e08527d5c7c11f1e0cc27d4c0491e493e9e01a80709ec33d84395477391261dca3e9c7d306613e963168f7b8dce3dec426405180a202a27cac08700c6087c7ca82af0f6e224c3e04fa3841610927d0c0631f293e7e0e481970162025c7cec77b11221dc27cdc08b008e02a27ccc77f01613e5e440881490331ef442088189f2b087c138414b80e2000c0a54f93812a0cb47c8c7731f1f224c3ea4f8d8122143c067478f91021e3a3ecc78f11021dfa3abc7570fb121ce04581b510e51e2e448878a9f17018401b80db02ca3db603880b11eda1d927c0c8690f413cb6796832c8f6b3e043da481191221ed23cec8930f391d4e44888108e9f224c3be400983061e743d0874f0ea61df441280b1001213227c4c7a503fd063e046818e9f0f042c0aa4f85829601c47c1c78b1f0322443b24f7f8f4e3df644987869ef7225c43c4f73811e3dca7bcc7570f793dde105860290c322544304f758f7a02c43ab87829ee70c4c15c4f71843e09ba7b7c32d0fa702c43e98f6d91221dea439c04f01511d763ae8872832302340c84f518a6e1b4a3f6c6ab0e851d863b087ec84633d443f7422f845e08c437e4f6b813e13e27b4c44909f13d9e38387289e933d243f74f6586aa3d8e3968f6186e23d6e44287dd912a1f7241ac7031eb51d6e443875b1006100a3b1c8350ec6220c3964f5f863a100a7aec3d90e793d6e1af83808e671bfc3994f598ec61ffa7abc1f908093d5620283911ea71ffc3f3c8970fcd1f7e3ef84050eb6200a7a8c8970fb53d3e1a983709e9b051c1c8487d90fa1b9a7a5c5410dad1e6638987428ebf1d7c3cc4f49912e220a7a3c6ff0e613d1644b88349e8722243ef433b869a0cec0674f41805200ac3134f3f8dd63c2279ec31305693cee19581f508113ce618882b69e6f1554405c44f0022202c448874a9e6b1a1c26b84f09e67023c1138313056d0b5e11382d705693cc60488515087a136a797c703077a0f441bf4f2d8f6a22443e94f2b87a61cf2794c0bb01960842793c49719d13c9603380ef00fd08ae06080c7005d08a6114822b0df9160e390858300da14542434f2380da14542424f2186fa04d278fc68d0d2a2b1278ec1110ac53c6e0778067096e01fa10bc10b026d084e10b80b704253c6637f87130e693c5e29388111053224441445898b121bcc2c14f158e06097431f4f138a2201b42538435090d3c4603380f3096a01fa787c6950dda3c361ed873c9e171bb4784c3d50e793c1e18a82b89e0b08b415a4f038e5618b4780c885109f22544274eff8dda3bf634a873c9df7044408d81be9df314cc2a280ce9def1c242cc872c9deb2f6c2c88bc49de71c2c3964ef1864e1b2a777c35b07c20f22776c22d06220a12775c3270591) (ReplayFast.packedGroup 6 0x3b9c73086451db144863058f02a23f18cc88ecf010e55446e23a802ea21701a4885511983c23e1288bc60b0c61445637b8662a227427433751118d8e443e3ae888aa21b42bc7794f918e2e3e4259cc6090c1e2ce2413c8270021442e0368588872b14643a0438d871a1b7c1ca444188821d0432784869f571b0c3358faaa21319641424f918b4a3d1a01ec03d1f21441e7e18774a20b1a4431b4043808604b2881c08f0626033a880c6870cf543fe08c8190a1fb1d343b3477b80c21dea87dc61f21f31c8c37e47c185ea0cb43e082aca1ef0bd410e82c1055d3e4616380991f220cc20aec1e302260572871c51521c543d61af83d9070143ce0f2831307f943c67a18802a1df029c0e250ed8c1218b27d2c6091f4943ae1e18f18a1d309541bf50e78ab2171209ec10d031504e609e80170271439637f904285af0c5416b50e3887a121a870c62b1092218a86fc0a705e1437634586daa1b73d1c3788638a1b31f941b750d78e4a162a86ac3d104ba0e1a869c3d10e7943461af8382a19f0f441c050cd89ae1722865c7f31e863f3a864c0a109e9431e30b8678a18b082c21050c389ae170a860c61b005d42fe22b84f8a0331c0480c50bba1760dc285ec61b0c3200ba85dc6df0e5942e637985c2a16f42b430150b58d5e1ab406790ad0a8e180a859c6af019d42c639690af9fb61012856c2090406033a855c1eb0c0542a618d86bea14f1f4416650a583ca1d12851c3df080942861aa83cea13f0224043909aa13b221c431509b8c1619c284cc5170d7d002e7cc800b04e1425e0448507103d425604580e9019d424e21a84a909093ece7d984daa1231dcc409508f88de3dc403a508d8c3a19e2845c30f0d9e422628986bea10f078c089818aa10b1a5427b50838232062a840c5590b8541fe08681dd0352062a83ec0d9007e026281dc685207541ee0c5818f0236170a7d5c2c1043a3eaa83cc76500e941de374873c873315f42568159073240da80ac0a70381195601b80748c4b189480a43a18c9e195437e42e385c60e8283ac539069d41ce186834ea0e31c7c3a043a18d1a0d3a1ccc399074241be220843f0df941b62749064a0d70f641bf47b38f661d52834c6e70791419e40c8270a0cb106c39e50638a22121a830c6ad0e81414e07a9052a0bf086c7f287b504dd41761af837ea0b71d9427f881ea0b301a40f380cea0af105c39e50558e3a1d12294c76f105a14a2829c1df083a083a828c6870cfd413e30b8636a09b1a0c825c6a70cf940160349004a093032410743ad80660eb2368c6d10e79411e069803300e141160f0820ea0871a3439e4f37843a0abc79b824aa083187433f503f885211b280dc1e700d2406a3d3c1ff012e1dcc3d3503d8872117a81dc6170cfd3ef67de81fe875b0eb4038503986aa0f2281bc511090940d61b787dd1002100a819c6ff0e793e2640f8f888dcf1fdc37350318052099a817c131049e00ba80fd01f07f940b63c48750a05719fc30b862504cd40a621a848ca04f1ed43ec50258ed201d2811c519086a121a810c7030dfe0f1280fc31b0e81407629b86da85d7182478142e785d61cec17350018a721b6a7d5c2f51f560aba7fbc1b901513fd6343873c9fe700a408a838104cd3fae22b86911e7e18da7f4c31b07f93f0e3b480709f2b1a241764f839f0601c27c9cff300e910e621d84390df93e2e0ea881e9f0b0ff418d8f758e3a1d0279bc7b10f853c9e17b889781ae00f41638888912b0df4449c05502750eb63b38773012d0e961d286f50759206640c846e91231fe41f7400981120022444c0831f2520a604188289103018c7ba487f8e163f0a2a9c5531e6d21f60e58f8a8b07160c2c2487986063fda039c10100e521d6036900090d7072c7f5486983963e12432c0831fe9217e17e8f9490bb128c793407580be01d2038c05f00e101de02f807684df018c13740998106026204dc08301350abe04382ae830702140c1446f80ca11ba04ac0830129132e04484ca88db0194236447180ca11c2139c06304e509d60318274829b01840a644c98112132204bc083012d1cc637f873090b7222443e48519112216a3f5c8890fd51e5e44487969093222442847cb912a1f2a3d8c8810f61207e4488fe88e9722443a548099122207a403c809100d1fde40487f68fcb20243f247d190121f42423c849108d2076424881c90af21d4432485390ea2172421c87510a520de44b88369083225c42f47fd912e215a2abc7fd0aad20fe3fe8842905b1ff4416480f8ffa203a41dc84110d51ece42087b2906721a4419482f90d220ba41cc869107d1eae43487aa9063224c418475991261d623a6c8930e991ebe44987ae8dcf21fc373483790f21b9a2e9c8370ba520ce41d85d2906320e42e945579066155a417c8310aad1d66417855680231d6400847558eaa00423a8c75100211d363a680108e971d2c00841fd81b6017c0fe47d980c61f6279cc08f1e713cf60478f3c9e3f1a4478f42d7811e0b5a31cc7010c710e0e3818382870b1c0c1c2428580d60a1215ec08f05790ad604782b4856f023c15b42b9811e0ae2782c08f1e090aee04782ba890f01b4243415580d205520adc06902b50576034815c80ff019c03f40a9811602a20acc06902b1055e03481568c6f1c0431b463f8e0218fa31dc7010c7518f6380863c8703)) (q (ReplayFast.packedGroup 6 0x336674b84951d3d32b60dd80a8992f13ac696451d80da480428e8e9e990f321c6f6819b1a1d321e0d081951a11147628e849f0946480424783b51162321c2da91ea990f0ed48eb901900da008400985b508be3aea43cc4d70cf114761da851d0a47166c4cc451d80da48040338ce500d632fc0348ca50a3a148c24783b5018602d42d985650bea32d41088215082633640eb838b060621e465681ab0352321c64b808301fe053a901c695014e13e2900c499092e123c1da80670b6a33ca8e3c71b238d47fe21784c8a3fb23c44848243137147ee3ee836ea3f318243155165a2ca1cba8f8c2430c65211606180b5042a050a3efc7df1f9d0ed638c91e5108a22c41da85a712c2030c05a8215003a004c8f891cd23e6057c8fa813b078247de0338cd6a3eb019c64e51c3877645ba1dad1c3116225cc0a380c30e3202d410a801d00260ed448a51c381861c6405a82152386423e0348db0801f003c002908e876b0ed409d83bb028547ce0348067195547c603680690932377c0b28e22a3bf1a2c31b414380d2019c8ef413f828604fc3a74719878645ba1dcc71907721cca8f7c49919ed47b6349873ca3d701b403484991bb6059470f51e980da019c26143b58e320ed48e0503586a640d28f3d0d921d93f9e036806719ea191467243319fce0cc24b3d1e712ce26842ce896492cf164c2cb8966a3cf22ec456858f116d47963898f4699cf1a1c35f4ca980da01a40338cf1195215ac67348458e2621147a351e399a6059c65151dfa3b6477c64a806900ce47860af8ca2a3bf01a48ed80671965477600e8013026e0f6409d51dba3b605940b58d40a3b7355c0b08daaa3b305846e54e1582ca38528ebc0c3016a08541ea8210a3ab031c05a868d0a913ba676d86451dd1474e39e91d18026007c348869504cd43be1ed90eea39b019c65c48458b1a45bc1e08713231a0eec8e6884490971f741b8484580d6019c47d897d122a253c2fc8353108a212c3ee880706de102411c91cf863a0a728e6c713231a470a8e5c069239305940b58d489c330e2c70c51c780da01ac3558664a38b467445851c3916225f40fc894e9c2301b403480671b92333c0b28e10a38301ac034835f075546fe036806b0c2a198a8dec06b00d20fcc1d251bb85ee22027aac1d103a63d527a9cf53080946e637b86fb046d46de08c810f037d409610d882b860a09c2073c527204a20aa023c04701ce01fa8dac4fb101b1324227880d104546ce28c8486a3631c7c3a151af81d206ac05451ad8ab646ae22286fca353133c84051a783f22e96857872e969f06c409e492992522d7a550caa107f92ca61ed81c1038a04340c8492996523dd482a83df0e0e1c2438586df0dba2e94873817b07961fd43f88857100224a45a791a5a15610125a7cb290e0a341c2ac90e71eea420428b905503ca0c6c8d2858b00da2d3a8d2cb291eea145c82a831b0a7e41625d2c31b17a2173c58f899713262fa453083fb0d762e8e8568603169f14fc0674b3f8dbe1b742e285c302f6131c1e58deb0cd92ca63848bc4961f3ecc27a495b90821f6a494c929165246445c84929a0aa3dd418d895b23220fdc59f8929124e1aec550c0cf12bb083429f860292b741547ba831b0d2e256c5d1895d161e1aec35883fb019e2e945a7866d0cde131c1538aa10a7e028434a84f4a347131c33651a195da296c09289fea33f14f4302519d919a049447d519b80d2055c01180cea3332214427862aa32f1aac8cac71b0e81464e305862aa3231c7c1f98744a31f15642e190e30b153f2e39d8fcaa2070784881518d87861cca16bc61720760b5c33c518b89ae13da8c4c6150c6d461e3928580a1c3182c870866ca30b1a64307866ca3070f6c34a80a705d9114e229845b005d4106048808f208121264248870a303182c31690d9a1b221528bfcf4306dd0986045808f0d260984177517d9cd634b41618e7a8fdb1c6c3f6517b87be1d0a8bcc3d106fd45de17e881ea2eb1c543995173885e1d3a8b7c7130e651cd62d28734a2d745ac8b788d10b9e341c4bc51638122023c81d808b004e00543439162a2e31a5c3a3504b8d06412a8b7c83b130145b6345873ca2d7024404685cd0b8e25e28b4c3490db5459e12e8638a2cb22143ee8fce9aa71a346a9516389ee13d429b845ea2c3210c3f0515f910a1caa8aec353024a0dc28acc08b011a070a41dc3d5011602348ac46a58a0e1a9441d8782a2b73d0c7e34d538122022c29e84f49a1b182c3164cfb854e33ea683c091011a171a67dc08f1a0e33ec0cb819b1aa533ee683808b011e33ec0ca8d0ca2b3082c0e05157854e19ba8aac8d1116a049447f4f4d8e223d328a8c3d30116023c8a85153854e0f3c3378deb90ae1fd2683c08b011e02346838deb0342352a3b0c3910ec21caa825c091011e412a8a8c33d05d9453e38583910e5a1d863b0888ea1a71c0c869514d8a9213d28a5c091011a450a8a4c7031eb9451e385835b07c23d528a2c08b011a070239ac7170e69450e2ac85ca846708cc11a86fca283021c17a87828e97018c10d874aa27f141c217864508e144f687384daa2770224282881ea273086c124513781ea44d60f080cea267138c39e51319af6127c6bb512f8a32122a896c30905a244ae11382b4a2530784186841507f9449e696803b1b014496025807ea247) (ReplayFast.packedGroup 6 0x31bc2478021082e031406180b500d60174666814f0efe07642b991f51b2e359c27484dd09d614f42fd8d9319fa357404481650ad2000c6a78d7520ae0d3c877907a8eff01a46a4414f99760424034814f0ae635220a7cccd021232ec247877e801b11c4006826b029d1dfe8fa85090042031c05a806b00d2365c6b38d4909d21374275854903b2364c67e8089085e00cc069877f227e34223bfc0d3011201ac6b380c500ba007c4098f970efe1dcc7cc84cb10ca0bf433482bf056e35ba666ccbb00ce126464e4cbb80da32ec6c84cc1843609ba65dc48f1d0131ee1538eee98e701b403486f70de2162a2b4c1650ad131be2478e811b01305e64a8d79093235ea4d0c6fb0dea162a4b3c7090e5915a606d8cba882f2d3c2478109082e305c63d89670ad2125424d8c6f1d8e489c6cc456980da01a46ef8109082e305c63d896700da15a40b489a08ad3305c084841718f6259c8858c730ad222da639c06d1343363463989a10e7a13a460d400381ba0bdc40f877b0eca000c0384967a216259c035806900ce017400e8013198231d46cc8e891cc2379426e84eb01ba0bdc0ec8edf1a7244ec019829d0ee2025c1be8193026933068858967091e031c05a85490d8201b4035806900ba00740098d8d1d0a376c72a8c1b01ba076417b84dd09d63b3469a80890a0a44ec01987d30ee2025c16381931e4238da4b3c48f12cd31ee8f58c1780ce335c885848f182e259c8914c1780ce33cc8fa89a1091e487401092129343488c30045ed8e7a1064300441780ce105c64e84171b3a126c6cc44178212105c5a7806d0bda343c885848f018e02d4036806b00d20a4491186010a921b3c33089a1093639846f28ee70ae619144d249a180da306c26e806d00d601a476e8e391cb2377c7118ecf0a1a0c1490545eda216123c06380b500da01a403391f7244618042a486cf182e33946528cb50ad217b44d04c1780d601b4330910b00d2019c60b8ca719823f9c2b989a4982f019c2b389a10bda32e220bc06d00ce105c63d91eb199e334c60b84932426333263dc06d244231ec24d84991d4531ee74d84a31d31306e75f84a11db1105e247806d082e008460d8c7518e612846364c75892a126c7634417891e1cf420b860123aa2d3a368c49b0da12d3e0368067169e217463a922519c531d624d8cee969f448c91286d189323b8220bc73d018a030c05a841d042a17f436881978d2a0d3a084c1091b36388490d8c750932126c63d8ee1091e125424d8c6f00da3b1c274873d1f42065c68742e1803a004c1eb9218832f031406180b500d601a420b82911c76389c7308de5006e036c0b281cb00e21d943b588110f5607fc0cb834f0d9e3b9c3229024832f0b845a78d39032e3812769c21f110131ee6cd8e21243631d424d8c7b1f420314061806d00d601a46878e271cc2379474480db02ca072c43482f71ff20e247698eb69f43488c7544ec5a2c218ca63dc48f092a126c6378ec518f531be0108c6e9d8b126c24a873d09d23b1263dc49b092a12642478c7b1d82481c39e4ed785fa3e8263ad21b2376366c7108c749da7102c1fe4ebd93820c9c4af4c7580da3b5c74e8c750942128c75e8ed3244f18049119212a44b01b46f6521b9c4201b4033921b19d2019c6798067092e33ba911c01d00260dec0db8134a44301b40338ccf19a6125c66847d58f5e1f5260ecc1d19d1487e347873ca4373884033921b19e532b605a80131959486e90d921d80da019c6748067183b124c6704c1b80da019c60f8c1d0926306a90dcd9b09d21df290cc3db0269485e38592159f5e3d3a010c02100261c0422f521389d21cf2710c0671c4233da908c01d00261c0c09d520f80ce33ba902c06d19d138868dd9205092a127c0368069241e17ec6ee8e2102ca22c2907c06d1da548169028d9aa40f0084009869108bd48162478ec91d0300840098e809ebb1c043488f5ca397482470e51bb821225f2891c06719e53a0622f86910ef9393644287dd1e9d37b676a84a31db136760368d909a133674367873d1aea0bdc8e54cbb832e0eb2111c223044220da4acc7290a4720dc44141098bce481c8fa85230bce0ed4903848f00da019c08485b519c9148e2f38dec82130ed429192070212256424783b50b6a019c00e8895197525661da9207091e019c2da8cd28213481c28e8109091e019c6778cb91842475490441098472481c24780c7016a01ac03381090a922564367829c99eb185431c4959891e04248ea80c7016a152411c806b00ce342414f848f076a16d4033895918421cf24acc06b00da19840348067082e0dec1a08e4d0b36448c67a8ca71982227c4ac850b060a072c10d81fb1101393611c806d00d226f48fe84670c7226ac697c6f70de2161a684c06b04722076033829c8efb0074009813b229204da323c81d1119042628e83b500ce34242918cec820f0bdc02e877d0f0646ec3a68f790c8e190c083810904de20dc09f88830e522312108c0c3016a01ac70d8e4d240a084420e81b51d020ffc0c98f271a5d48363bf87b6a417022443e5207a40e01b476d5209a3ae1cf2903c49b076a123c2da8ee4a397472c8eb8d5ca39701748e581cb1ed919963ee83748cc319943788660a40b030c05a8214a40300cc7b651eb80da343a6f6c3b50a45343e755849b1d3d342624783b50b69))) (q (q (ReplayFast.packedGroup 6 0x31bc277820b0ec5202624c91cc8f531edc1374771831a000c04c803b091e008424c80930f52036404184fd018a030c05a806b00ce017400f91cd198a44cc8f7841903b2083c0c983db012e0ad43b89177198d1ea628d848f240e13d2265c0e3039603fc02e84cb0f27068c0ff45e38eb61cba2bac2ad0f8e4502265c7a90f4a1e3c40f8465029907de0e580ff03ee1e3c3d481ff034234c21d6c0db09d63e0c0fbc1f71d91002e0e580db01fe3e9c17b87650ed21e2c408886b08ce1194005421180060eb42f3818d0422058407f84cb03b214242b981f70bc61e4a265c18d09363b921d6c3ad000608440b088ba875b2d3c0c682110936000c0b08c7509d634e406985d1075908460019123031a058c2b5806d00d2162445b40998006019c04c8211099605840b18cd2899708440c6806900ce328c24d8dcc8423000c08f80990286019c0c6848f00d208446518c3909320b8c8ec42118132000c0b091f68133019c66b818d00da126404c80d319b2325c7534099800600d4038818d0932000c01a80c500da01ac034805d003e1d943b388090ee633647258dd11d4e03fc26e84eb1d4234b4281842f099602641088669057e0adc73542db8ae622da0fbc1d90ae605320c6c06d031a3a7a0cbcfdb0e5d06360c681f7000601b40cb8e87112e15d400181f705b6058406e806d00d601746f684dd1cb23b3c17b8fa70eca3b6c0ec913a912f123c2ba8021000607dc0c682e313691dd6163821b05ee225c62383ff0eea1ec43dc913904de0dac1c483c498df030c05a8013041e02a42778f2a988f0b1c04a49b5832e0b6c0b0889902c201b4035805d1cb23b547438edb05ee037c7d381d920b515d60c681f700da123c2ba8c1b05c6207244fc32708110b8e63785fb2411065e0cb857505c5065e20e8196903b3afc24f8ed4832f031405a868d032d206e148863885c70b8c20e80c5018602d400f820f0e7a0f6c15a829100da01a46ef8e391cda34dc0b082c511450b8e20e82e30aea1d8a171c0c5016a0b8a3b1c0c3016a083c0dcc1b90e7915d60368c76831b06340368e22831b063425281f70ec6000c06d80350aea0b6a252c5e709491e160b5803503fb072c0fe418d8ec606340fb800300d201b46ec81cb01fe05ac06d8035091e2d3c0388ccd0eca179c3c5886b0aca16b23b1c00303261d8c00e80c303151d8e0ca806d1c0515d60e58ccc8a3b1c243b1857488e3031406183fc85cb072c06d8ccc831b06340e582db80d201b46ef418d831a0b6c24791d500da31dc39e40d5a20e035216dc2db03ee000c0b580db006a01b403887670ee6035469b42db818e02d4247818d0a9207dc001816b01b600d403680c500d2007c27584e105b601c43b287671efa147417282b508e2375407f812c88e300d4036806b00d2017472c8ddf1d9e39b407f84708a3b036c03680c500ba007c3c283410d9e0ad428e87a71dba425c76747a7860a0bf4737478580d6207228ec06d00d601a46dc8e511c7e38ac72d80890602141c43e418d83ee000c0b580db006a06347e187a8831b179c0fb800302d6036c061806d003a07fc0c9818d0316321a0c6c1950326030c00e84eb09c20b6c28e818d09c24044323c6ed0b8514760368c4720210b6e05a8193002602a40ca816b01b600d4061806d00d601a402e801d05b60b940c58e011be237dc6ff8df31b4210ac7f280ff04221d9a252c5ef0a3911c6215821081ab068406a4211810e087c3a640d581aa025a084c68d0c71041e0d087a6801b1ca432384a4800704240018211001a206c642810703ef019c902410780ce338424785090f0a031c05a91d50a9201ac034806700ba00740098429193a32ac2b9920903b232e466281f70d9e332c17b873d06f6041c09a8c890362020c01f8f9f195d07de036806b00ce198467c805d060a19144da88bf113e11c47cb81f71f31321610891f69037000c108841780da019c67482e199c21244677400d8422000c20b806d00ce0034674806719c2019c17085fb19710b86248920e801b08440338cd7042201b4033800d19d1041e1708cac801b07ac108881b0c06019c08384ed001a321241fc06d00d61c843314107842204240348067020e15cc6554107891e105c1088ccf020e16c400e8013026e07ac40d8603018613b426f81c1210206422f1c83f0bc534262488ce0903708443c28ccf0e791e16033801d00261c0c09d8c0e8eff443c36241078b4a25ca006c21100ce0074009800d078204ec64e400d800608440338ce101aa020c084841704221dfc0e791f30ae614242c6806700ba10a401f8d090522332c17b8785020e206c0064d09807e03546678509039e0314033805d003e308465e873d0d2a1a1c15b8cc705fa20a61628828999f019c8ee8c9c8eff08443bec06b00ce3312108c77f042201b43be8d90999b059465dcfbd00e11dfe1088d9d0efe00e424f8211082e0424247806d00d200740098ddf1daa07648ea8c6f0bce388c06d816500e21dac3d5901303fd31be2fd91d48eff000c108806d1d7d15a6445872e8423126424a80031d861254001814f082e125400182110bf622c40b28e1c842322c424c84950006123c03485691b1208440b28dd6842348443bf82111c3638d4911837d23a51dfe90891d5239515a60368cd8829f01a46eb4003891e3a040848cbb0a12) (ReplayFast.packedGroup 6 0x4b60968f7f03fd45b6380916ca43f0a24399521d8e460a0430a865ea437198c32f92198a321212728c6911ca1297e52f8bd8a4273e6c25f4a5f8ba2297a907cbd90b9a2f3a905c12506e947ee1938243206947c678188850dc647ea88fc243223e47c4904c6df21b1481e0aa858aa40b1a5c36a4c0b8c1e302a5fdc7230c421bf2538c04f01d602a2535ca6b17f6173c5384a6b8b9a174453551f7a3de18b28fac58d0e5d47ce224911ca3df3c0439451eb8c36094431c51d984f6188411b51d78b9e2ba28eac68b0da5474e58a85cd162d47362a68aa4a397472c2e685cf14b1472e5e485d114ad1d6e3ad872aa23b44748c950a7863a429a767cecf16f546ee5e985cd17b946d65e585cd17a946b602c845e92b30d4c4ac51ab8dd21bac32e517788ce16548bb51a7847218e28bbd1770e5946663fe8882a2ef222c4298648a14707ac85151618486450630487071e0544fe1a9870f106d44ee2e88bdca18318fc31c845d21813d7e1ef8f5ea26f0d2420f51338ba22baa095c12b0db5448e39183aaa21316b47a3510784863e9e7d38ef29eb70d4c7ad872ca1ab0d2436b50c78a7a180a853c1eb0811425e29e85fca0b714f43694fff86963ffa817c721202711f42c050118a721b4a800c7130e813fe67f98ab29fef1c1c3954ff384863f9e1a9836e8887110c8d54fe5847233d23d8c7b104913f8628b80ce868b0d1436d4fdb863a0ba27e5c2810cc53ef61a08fbc9f8711143134fbf8e4219727dec25905d13e9e1a98f5a8457110c08d822b09b53e8638e86fc9bef0f4c6fb46658cca1cb27cfc4db0a1e13e24e4c1f313913e5e1db83a49f1f0f4c8194f8387c244327bec00312e125b6001896c9e731fc4790c17b21413c16015801b02753b3e2e68b7c9d9b14ec0674ea38a3626d2750c55b005d3a1e7f0872c9d0721044364e818e161caa737c44509b539b628d86c48133183c38380989cb3145c18a8e589cb71c6c3334c858d2e321272cc2bd005a136a61cc7071872461272ac6f70de21602728c4572311393e07b85489c9b3d6c3974e3fa35a136a71cc86110de1b120cbc1970811199633288849c6f157437e4e35a1e21022715c53d1f65388623e885c9c37007c06282bc9c07032410a4e01a14208c47e34dff88ce19226fbc33d05e137ce22b863c9be3116427c4ded8fca0dc26edce4d1de5098e22e82630c79367629c8d9788ae12fa6c9c85b10c536360ee80ce9b13096431f4d7584b218e26a7c3150db1232600188c892c3000c4b04311845a0c4415e4d39817202dc15e8029031534de38987449a6b16444fc4d3189560a72687c33f05e1039e06f80e68af7167c8d344418af6110267cc25b205d33ae0858ff29113035c4444c75885646d2404c51b1011306e63a8c1a85af1cec16b4ce781b2025a66cc30d226d333e346900080e705ac0394ccd83be055a665c3192211331e1de90d490cb034c4324cc58d0a431a130c3d704c132f61888f04997724f4657c085010e4282656c3df1f95325e12182cc9913427c12190a710cd321e1f991b0990b0f7c8d84c6f8e3a1d0a623c0170056117a61ec0e91fed30e684e872c98271be43314b4f8c2e1a1431c49b58d96443c39748bb8df60eaa44cc4132231225e1608f8e90d7145c18a86770d7d217638e85590b0120ae7508eaf0cd639aa40ec9fb0b9e271216fc0eb05be0d3a404c49910391b463688cef10ba33ca368c6d11bd91e9610d830304dd1e4e02482168ef718840174771886a40da291c22d1e71132e83883fc894b044c7df43ad8d0e188c26a867885c70f6c90f4225844a0a12170c05301510b6e042810503a21d3a108c5930b322f720fbc01b09090636383860923321caa0a7c97d01ab16444b940998a461caa010c6451055002e06380c50d1a339a001c069031a002c00191f309363792001c003013201a4005818d091e07dc24a8499004237848ea873c8007002c0c6806900ce000c24a8caa8007002c0c6800303ee01a424c8de10e7201a424782e3029e36c403484eb006a036c0b580d51a090266005818d0006026410881f6804301a40108c3c842317ec0348211211e073c6f342118bf601a46d8849500d208446eb806909d63412108c16b01b600d42f381a1197507de0348067001632aa04cc00b23e60634005806909323782005c18d05b6125424c80991d860844247800b05c6041e2fd86ff0b69002e00182db02c222640c684950132084407f848f018e02d4035805d03ee041c2a485650b6a0ed470e8e4f03b2142406d800b0ef63a0c18286cf1d9507de00182db02c2063424a8035013203fc2f38e1d01b60eb40fb42db81320844001818d091e019c458815f05b60b8428d85fb1826129220bc6ed0dd2162a170c099082d0b6e24785b5091e019c37f82e10a361292083c2db0b65026604c848f0422000c08388b102c2132a3b1c5c509b5132e01084a580ce33bc1718cb885b70b6c1da41078006057c458409980061d8c0af84a51132038c0e5818d093202640358067020e322466284e519d6132c665877100820a4465e44cb82be0bdc2654771831a10bc033849900d63314001815f0396038c252889901fe02646658291197a1d2c3d28792820f00ec0834763831a126424787710ec647348eb802100ce1cf42778c888ec71dc40c68499091e008403388091912)) (q (ReplayFast.packedGroup 6 0x4d9e30b868524714d960b0815f19714d8e1aa8836a6c300dc073507984ba36d23a5c0370e9641e29afc0df01c605da9aec4fd01cd43f687e8074a6b70d6c1f0838ea6b34a0c11c82a505d14d5e224851b097d4d562b2814f133138ae3468e2aa6a708cc15e47bd84361ef43d25085814e4212132c3d904c9098e34a82629cb319dc72c518b8d2636227aac6872315094e34982529c6b042c666477581a61dd209fc061027d1a9604486a4903307247aa40218c8a206401043439c6a3f3a19ac343066a033a9a8c7130e820c6c69b534f8d2a0f6c819534d809201fa9a5c6c5221e3bda874c3d721d14d2638d86bd0e854d1e8458746a68b18dc8f58452a6870f5c77e534187ae1cf299fc36307014cf607b8fc0a6771d1499cc1e1203d4cde3818efca66b083499550afa15e1caa999c355266304947b150b38d5a42ca997c4cf0b854cb63a2932b87ee0fd406751678c2a459a994cd7d19a605846e653278116024427b5325811a02442e45323983633ca990d0e320c613c298fc1510b094c76391828102a20eaa1d4c3a905120eba2dfc5050b7e47fa97ad2ed25e94c6e37986f502394c66345845d247d4c5e39182812435186e0b5815f194108de30d825104f208da98ac9f90b422ea232bc6570df94c4e1ea820b03894c463918662a6074c0c59042538c36094c31c4e038172380a983c1c503820434449525d80ae04ea8f0c1e10379476e392925ca2af183c8ab42c9854e0b22731d1db1966478464a495b92b619ba71bc2c1080538c616090389c5b1c8471b4d219cd239e41618d289a3702449834d119a22398c69082c51c61344668882c1058e346a688cd11058638b2929c6f324a54b7e0c392dea61f0a9c1e441e383c6055a673c0590c6d00fe01f8ce6a61b089c15d530b83c6044c0aa530983ca0642983c437005d32666538d5b193205946a34cb781fe0532653ccb7194e05ac6d74cb782be058465b530587560e9c0f38156a6072c5c2cd8b10a603134c27852ffa54a2f4a97ec1850b894bee420866ea5f30eac97bc1170df94bd63928e36a5e719fc35482b4a5e318e437c86190c360e14098c131005d4bbe1b08363005d4bb61b28367005d4bae655857319d14ba64fa859f17590f1e73a8eb7078e3812934ca0724d22f72973c1870b914b5e96b8b86a5cb1c942ae83670df94b8e05384f4a5c31bec1d3410f821e044437e4d758176032c10a4b298c2e1a246ba409da15a033c04e8b28a5bf15842e252dd8c8620da96dc8750cc53c0e30582431e061b7c8c052d98b32281296bcb790b3227aa96ac9dd0b422b92969caa30b42273a968c5a113f14ac601192b0a59f2a942cc89cea59b2f0c2cc8a02a5972a942ca8aa2a5932ecc2ca8bc2a58f2ddc2ca8b78a58b137c39e52c3978e281c2cb8bb69d8b3b141b748e180062382960c2a5098e19c295fc43509114af6305866c9fdf145c7f752bb8542449414d52b98a86130a95bc7090eb54ad694d837ea56711240c652b1802a04ec8ac52afa55e41526ffc6991bfd4abe2d287351132180293fc5370b610b3e93f82cea55b16a47a352ab9ef643b2954d0b50e814a9e1de8420a54b15345e350aba54242aa951c53709854a8629f852f019d4a7e307866ea4134824316477b8e421bf430f877aa49b188492645698ad218b28b4c68d0a7245a288bc5911549436686c9116a53b0c9c77885f508114a6e127825b005d4a6639182810c3e11dc33150fb8d1a13e23bcc55b21f5149e3bc8526a5034a047754569908615a294bc6c705824a0a949d2930e5d15d617a85748fa7039436182fb0fa525663858958a52b1ca4949cf011a194a460fc8cb702c236ba3c0c4c7213517763c088390bb94a3e42a884f100e21bc20192630d8d4a3641b884d1a193fbe0488feea06301548185175878645d2945c8492325490e1939242a513200444f52878b9a2a9a942c02d0052158a941c60b0cdd4a06686927f8fa2215293ec2432301208641086caa4f70c9c7789279a4ce100a878cf5721e20dc293bc7dd0f2949d626785c6a4e717345e5447988f21622938c5170886136a766c52d1d9949be1e0916ea4db06fc0e0926b809e04ea2c7c58f1752164c4fa522b8e1248aa934c59d176d499e3ae8804a4cb045c0ac52638d2e0f7c3cc52618ab63e8292fc25d0c7549762ad86fca4b7131c22484f08b1f163c2ce89f884cb04cc1328384a4b312dc14f525787be34da92ac3270d8d21b63fe886ca4a7156490d52518d5a14d4369524f88fa130a926c27b0cc53dfe1138f7ea4970d4c1c852458e464912924c68b19e9491e345863ea48b11f4331524383f21022920c04d053943e6380861521f148fe12f863ea47b0c9c3ad5113a2261caa91dc70b0e0e2c6a91cc4570c6d48de2e68baaa46b0d4c385838ea467019c03582a0a463133c278514d8116024405980c1229948be575922d8b9a2ba2915c60f0d3245da456c00311593a3e2e68bd08bdf3b8471385ef1dc927de74789f7140e48a61088bc69d1f2ef45ee85951759391e2e68976829737347238cd31cf235f474783030716058406e814aa44f145c80052258c1e1a643374acb8e161c24565522388420a4421149f78b3e16442cd89f6a28b02cc05e821522892c2e385870916153af675e88f0a44314847784f9f9f3e13da7bfc309056d2c96384870b1649) (ReplayFast.packedGroup 6 0x1b942bc41a18bfa03dc300419b8342066c6f749bba6d21b2a485c9bb11e6090c4854cc9a3c605c40b28dcc994332840b881651b8532866648ca099ab1e740c14cc982ce332265ac105030532a61ea81c0994f079483d4ca59b3615cc6c84a9784663cf2541c42f0a0611ba1e5c35b0795186e5418fcf152d10ce219861b192522860a188a08f83087416087c0887300b40158369087129b604382f505823dba525ce4507163a324e3c04d1e2201fc25b8604935f0f6c3449032933f29b44e381f91495078e07781df0429044e08981e292ef012409d495f82b6056405b801700fd145628a843d09190f8e34283e28f1b018403183928eb320bc3ac87510f1a018c0a649418e761b6a49fc10b02b124460f3815a921b243436e9208921b47c4395433181ba0cc403a48f98aa21d3247ac3190449237e02c826691ab097430a837f0e7618e2463c61f0902198a1c7d30b0b1505361c7839303ae053245cc6fb0dea1612455c9cf1153167c554489da59e2aca43fc68720652126424862a8fff0f443ff484787a209743ff48178fca3f1a409c2411f8d20461d888348fff0ec482e47e981ca13fc7b747978c16210c42b93590c5919ee71c866c8bd3016468d45e58c8a3a7a2eac1dd031515c60d581dd0316007484a456d80be3fb2236c503085e11b22aac1010392060a11ac2b9056a08d433c443382d6059469f43e38c2e19ea1dac6a70da9088e2aa880083f71a9c33d40d58e1617947ad40ab92e603548f2897d044602ac0fd81471161088e2c88593118907ee0348de501ab02ac2d788fb1162051c06a83b50e8a0f7c4be85d50e220d4c1c887e90fba1fc41c4881712ee3d3c06a8745233a24bc1ef80c50186175c1fe817b07aa070c2e384e7206502be06e8074815702ac8c88914815707ec4be85e9129e07ec05a80c3042a22c40368067003a004c42381fb016a030c10a806d00d236b42b6857100ce327c6d5897d11620f8c47d88130b26000c02e887f1eae200c3ff8797044605cc0938121015601d43b2881104de09cc057846921f902ae034822300ce327c0368dad00ba02b405580dd04de36a43db82910e9a3694219836d106d21fe1ef8d370b5d211e2b98cb502c204ec6ac481380da01ac0348da70ae638221f1c97d0b26030c05a881307c623d48c888f9107308540fc85f89027204c8c8890c902725f42c980c3016a01a4033801d0026085409d8c988bf301b4034883887c725f42c985f901aa030c05a806d00d2019c1f18813042a329c414895f03f220e66d785731c3d20a63848f64902701a403391910e8a24ac2098709194e3d921f1cd3707be0f8c1e183bb12210f8e1aa897d018602d4034806707fe43c410a929083f725f406180b5076a204c46288a5114e16444b39191110a223c10a88ab11521f7440381fb1f8e16bc03580691952397c6f18e2510d2417c1f18402902703544be80c3016a01a42c98829102632a46f181651c4a0854209874490530ed42d74817803a004c09d481380da01a46e78ea90ad63a720a7c1651c49035638980d510261c740a7481381aa1c749aa89aa81ab1c4c06a89988bf301b40348e9b0ae637322f2c2390539035638f80d483f7223c403888d108e07ec2fc80e50811035606a88fa84db09b432540d5922a1c1406a872d110a1f747f38239111e201c03580670bca1e9e8e784028bcb0f8449740d581aa253a2eccdcf1c2a3352010c50b043600822aac7f10bad10c62e888cc87db090c87640d58e0a4ddc4be88fb0e361c7c38e814f0e5a22143f880d50dd21bcc1f685c30b8a4dc4263868d02f632943a383df0bae24fc486894518722504344868511be441c49d43ed87da0f542e685d111a90fb6382871b0e3e1cb444187e707da0f7c39f870500da173448e89af06a63ba41c743ed8e361ba43a3800b0e79035647d897d26ee1c741f680d50e3e1c1439688850fba15549b788a7118e340c21845558e0a1c7c39688850fe20f542aa85d91236175448e45d98e0a1cb444287f107aa15542ec85cd133d17662ea81471171155638f871b0dd21bcc2e185c50e7a05ec3468ca50e8e0f7c2aa85d71152051c48645d786aa0f2a2aac91b10fe24d2218c59f26610fb647d93770e3a175c0a7871f12360d4c38d89a507fe1c1403680690e5a453c442888b11060f7c3ee88530fce1d1c1c9869704da09ac1f68dd51bbd0fb60ed8003113a017437085d90a1210c42368813102e1fe441c83ed0bca3f3c7e3855500821d322ecc7050c91175e38f871b11f625f49bb87050b2217642ea85d7105224944d7835312ce453c44187e7072636e42b687a69b730c0c7a280030af2088c41b843320cd20a64be93770b2223ec38288290e5a220c3f38f450af236e41a983931bab190c4ac4db98e0a164439688831e8a15e46818db90e0a4b726dcc06b00d236ea681c71f06aa2432652c0c7018a19cc35f482992fa175c2ea85d926ee1b84372856d0f4e25f42c8871f0e0a24744b3914f11160f7c42987470d2e19223d3c06d00d2019c652806b1b721c6c37486f3018e031402e85c30b8a4dc434684d70d7e386c27184df09ce47446de87a71baa37646818db30072037c41453778e2626629bac4951d854dce3f890a0a6e3030c00e873d07aa062a9b7d1c51e9d4db638e806d00d215642c5536b8a72130a9b4d10f0e55)))) (q (q (q (ReplayFast.packedGroup 6 0x19320b8c16902de05c469d539783ba1712455c8ab15654e562ac90c2a727054c9c8c7250b094e3e4e78a1d024a29fa97acc8318ee191462d4b3380a64bd2566cacd150e090c5994e199b623864707538d892a38729c5c0f3269948de91b8bac977348dc5dc4d098932342280bc057202d4e0e05f80b3053e4e0c150523587be48d29c4c281054126c679389b0a70f0c9c6cd51678d22459a7a4cef31e923bba4c0c8d10ba2354c4c05385802a00941a08266a0231a34808538384aa0d3a6b0c2c505863582786c6951e194e061d9916ea5f71bd437c865c8f930b2415392fb0f914dfe1538d9aa27f153489f51738a0645ca8a6c691229a115c993537d854e252a9bdc6150e2a198c90f8cf4a6f31a4467a5377852a18e29b8c28f0cc54c5605f80bd22d60ff2609c6f5182534f60a38d3ca5bb14e422f52098122022c29b84f4a1831a4486051ef8a721cec6cec45709f218fc0288cce8e63185430c86910e62333c2468d9ca2b300b40158368a1bf0f548b64deda326447442a86df1bd9404e51e85d116ad3f7e2af85c29f972df42e88a449f5f47bc8c94f7b8ba2296a7b4cb550b9e28f2793c08f012240ea1b8c3d704aa0ba21acc35902460dc22cecc210b3a31f2432cfdf10c9318e26392bc8bef126424f85f6915f134433c48a98dfe16c244cc6eb0dd211f47e547598e6e1b6a2fbd37118ed167624c8c768aaf037c06e8c628aa73ff432f4221843608841b743ed843609ca196c70b1f5e3f9a0f1c6e306dd04a6072832c80ef45642c686ff0e061d6403b89dd15ce2bd42cf812915d501de2a983ed00ee163438087390dfe1cdc0f189f913fe281c2cd89f52026280475491410aae273a0f1c3ed0aa6058c0b6816f0b3e319463486ff0e022f941f685e700ee064c6228c5118420a3c14a81e318b631641ff82431e4e2acc0538c2a8aa70fb403b858d0e021bfc39b831d0aa617dc0b6859d0b3e2edc5e38be517e2404c5f5860911322acc19e8b8708122084400851b109e18ac0538f689133090c876884f10de17c436545f787da154c2c687010dfe27e44ff8a07140a166c4fa901314020c747548ff7139e222c447833d0eba201c4f586cb0bee10222a9c7010dfe0d042a989ff140e3aa44e7455386821c0437f816f0b3e2f94559824318420a4c62c43ed8b1a1d6438086ff0aa62ef44fe8bdd17aa05b42d092e920262f5c44c831d1fee2214447884f100e10245be833d07da22aa44cc58d0eb2154c37f8bdd13fa1c045ea80771d5222a408f87390e6e029c8c181c305e20a940bd82391c022d5a3c5c341199d1d668f189728aa745642c6855302521bfc98a8bc68aaf08e486f4553a2b216342a9812913f1154e03b87010dd61ba439c86ff0e6e1c0c0b1816d02de154c5e38bbf1d524b3c2ab8bc118d231146288c210412082c0ef8297051e0a541e282e92622197c23d83152335155e37f8bc70e022efc75492cf1fee223c4038557063a0cf420492d68aaf1c045df86ff178e450411c8ea9259e01dc39c873721bd154e2c69159025341547ba85fd0c020c6c96e933c80ef45642c68703238a4ddc03b8129241216842cf8557024a294c2a98a588aaf1c0c8e2915915ca154c57541298e0604a44ee4553a0aa17f41fd83f91df109a62e889fc82534ddc4e280770b1a09a480989f5050222cc4579209024604a41c487030e024684486823f0c821c0437488c718b609cc3db874d089631c422f8053034e30aa134c9c5116622bc904812302521c0c38091a114021c1c304872b110a213c876818d06da08fc43d85cf085a155c008414d9ef618aa03bd3770e0609a403b814d13b909a64e2814d82da31a4628889920a901de90493770e061c048d0858d0dfe1cdc09281290246277c63483c50aa601dc4fa8c21093612842518c7718e231f497a84eb00b237dc88f92d280ef1634381870123424ddc90481250252048c2a9848f06a61c2c61080770eca1e2c3958fb1110608e412187e7139e053419e82690539154e1a9870b116622bc39c8737052e0a3c14a8c5b18b2086c12189cf05e2011c247901314021824395818d110a220c43d87e70aa610b43ac53778e0627e452a812515cd4dc6638805925e94dbe2508c70a6d313fc07353598e1642ba9aac04d1fa54bd63808fd2a5c301ec22c84c4a5bb1ba437681df0b094a465eb859f1401482637f870323e32bd4503812514c5456608f87390e0645648aa50138dd21bb4809433986721abc36a51e38dd21bb4034806d0b0d473e04f81c4a33b0d548bdc2a7079d444e3539000a1e3392c6e8838b1d25419e307869922253f6e1f08eef08060a947ed505f863a1e5a82ec327251d172e2e590870b153fb6087802e9f7f0a047b7c6b10c3a1c6c32f4f57864e3d5a7adc3270e56222c447875d100e3d5e36384031dd31a5c8bd4ea984862432746c61d1cbf11f43588fbe9c8b1ac46434e3984b21a4c31c4ba1a5ea00ba5a6c6b120012a761e2829a8fab2a745d082a716990d5e1ab83708493037417a821d006e0b0419687d50491389639d81c09b3b115c6ce82930c7d04b607f81cb0259387e348863e9c37043408885c49c2b0ecc82e4df98a7a13c26f7c08f062a4cf213ac30304e9375626984469b9b1bcc9704db9810e02146fc4daf81a601d26d3c31505793696288848a9b373bbc1f08f589a07) (ReplayFast.packedGroup 6 0x144c51880ed07f6033aa1dc3df063623443858a3115430fec5504fb9a8720f6c1eb83d3148a2b7c5bd89eb168a049438e874506aa05f47e783df1f7150e61ed83d314dd34ee3838d3aa86b0f841e54a6fa1ce1c743a2864f14dd44ce8998a2ca3df35749b28db0a1af0d548c0464f8e4a156439c8f7521ce1d14a1a83f907f650dc2e18517210e111433a818b21ae00a4220864f0c4e47bc35f54378ab2439c38e90870b0929be0f28c90942307cc9ac42ff86060bfc71e49c993922e5c53781ef142150d62ac90e70e3a1d147d0943383ca420aa18d417231d50be87385d50c05505e84390e684671be437a86fb04660c446d3865ea81f1ac488053ad81ee503a97cc30327593f7e2698fde99d71bdc67550bf8d2242fa8ffc50323fd4bce34a9416a07f13f481f52f18bce21da855c72121551b3e07c86ce9bf31a346fc4daf806636ba463c721118d15560ca855483f71a0c0fd52c389724e2a827c685209d494e38e9060a2ef0f649784fbd86ce4be275dc68325e51f4e28087d29d731c248bb42db80c20b6a01ec0d7007933ae2af925299cb005c6754ce3a5a24b0a5fdc6931f790d961b28bfa8457170411547719e461dc427a4cdf9b560a823c1c06103ae1e0a66ec2271e791036206873c91771bcc45d4cdb99b6337c24d84970926337266dcce519b6128424e8ce299b73ae42518cda99cb339475d4a4d8d2214dc4f8c45709e127264e481f103f229324e4c9c913e150b6191869f0d8d50ae34b921ca8530c7428d86caa84f17240d984f4a84b0f84a0d54238e2e439c69b84a5231d48a60a39228a8430d1c1038424a83f089c6d35029898a40a4261541d88ce3b72a0dc35b1e99506613e82810d7d4446888872a9da31244768541788ae362290fc7150c2a33d490f921aa82b1c547a35413828a05043a751ed8e0247b2a08c3df174944361f083cb032a4432a07c5131cc9503682a8e651ee9502e18e8e86a8134d6c42f8eee9da318243244ce599ca3b42a03c24323cd4806898817881a7020c02f80d3240150162e385c303ca1bcc3a45403a0f6171aa00c6b70e814ffe38f9304a7fb369c17353fb8b5e150c2d851df88ae477a9fcc4d70b86158409b8057009e3d52968d3f90b2a4b429fcc9f50b322ea22c7c58f175a27f42cb8bbca7ef015c22f53f581ea085293bc14724ed0dce1aa8372a7e70a649f8c31705092c361f98b0ca7df174450e53af8d0a4eba9f6c35b10f5078e121884f0fba078c31653eba77e1bdc86653e980c2017c0bb53e7868e10920e5c1cb03fd07f60b281fca7cb04945224ec586aa3b129f1c71b27231aec3a0518788ae387a7d8c7071f61446e9c8918702a2446a9f0c3d920654f7e8378484a09302e482453dd805200b4860845ea7b7015c81e53d994ba28040928aeea7af014c81e501f8d4e321a649c71b0e89324680f8744991f324464982c1191d037e18180dea2e702248b953d5854e4892750c1111d4137ae3378deb079149de092817324ee3d3a3f7d06f0911101e1f08eef0fde101a43cc68710f14f4e3749008a17b00b415a82bb062a0eb2826c4d720990b3e167862c8c7742f431d53458d4e1d0a91fd34523d642f4229923e868b1a3c1a253d183de2e9243bc8770e0a1d029e7c33f05394f361ed81bea79711f49e4c2810cc148a639781730ebe2232855c61f090219727e6c3410d1e3fea5fcc695278d2f261eb82551c2921de91486ab17f221dc5e44b238d2a0b9c72c84f4961b0f441af87ff07623f3420f4aa1a1562e9248fc29d047215a248ec3f320a921de35d86bd0e1621dc59190552792247c48e8b0d07ee2a829e4d19116f52c8e43b87090e162c8c8c88b88a3eb1cec58750a3854e39aa43bc6970e0a4f2428d86c510e221dc44388070e8a428c8fa8600a7931c143a285fd0c060f7c2c68fe0a4531c1c5e64fe183d62e925fcc92917f138be530812515e5348e52b812515d1084610892290b3e2ef268ec09100d60c647f04d139c5e348c68982c11a394ca639d841ea18b14dc27c4cd19b9635ec0b08cd09a6b34d4503416fa65243146a0816f194543160b48163192934d669a89fc9da70f548624ce599be127c6724cc985fa3b4a659ccc919654cc61a99330a78f1c0c9a053c58d321b129e1c69707c54f063448678a77f135c828513ba276298a9dec4f109ee4eee07680a8a5c71a5497147c98d32183c3e453b98d26096467a513589fe076c40f4e65863644d23dec1391cc503fe07f838b0f7938ce1ea84229c5f38bc73282c51c6538be16382c31c5d47860f291e08d9f0c3c367834e90230f4440853b78d2a13e26cac5731b294ed62688656a76716445bc53b1886a12123dac039093e4e82294c52927410fb61f680370f694ebe30b863c9f8303e47e053ad871609ba9d5c6750ec5196e329865b0df9195e343908c8ca3194432b4787839e1e1a7e0c30f1f814ea600d807ea07f124481f53a78afa16c206fc0df0ad94e9628c848ca5ef045497b47b58f6a01d23c3c4ff0f0d4e8e03380f1019d4e8606f80749da7021c769539fa196175a760d061019d33b61a586db01e60a8a66fcced19be12647604ced892212546765269a4d24ba6974939d8b42166c4fe539b86fe20d402a8136a733167c5ea43718d1e0d041b84d3b9fee466469d4dab844a0a8a659ce13196605a46d54d3b8c12)) (q (ReplayFast.packedGroup 6 0x1ac033896711161d74330869708e2471c38d896f237e198c4b486070d8e0c7448f447180d601b4330869701be053c2c68967111e201c445875d110a1f7442791c70e3646fc331860719260f7c238856b0472164c1f6894507663f1c483459392760ecc7e389028ad7253c03580670f4d0fb603680670c564d5c3624169a8160a720a7c8e11092000c036806b00d2019c47886610d2e342438d91bf0cc634bc0a78169098622b44b7896512da25a42cc8709252a37947308cf32222051c06e83ec82d3053c036806900d623c4470871b0cc634bc68491bf0cc21a5c00180670a3605a42b5859312ca269c4d184c10d8a1124945459380da019c3848593115a230445e91f30981164e28d934a8ad7000c06180b512de230c4d485930b323eb42fc416991e21c6c036806900d6198c697856b00d2019c7728de702d233da2b5c56b116d164e0f5894f118607e4300897c829f01b4034806b11e21c6c3318d2f23ca000c0338971118a26ac26185931072479446280c3016a01a40338de3129233c410a814e90734794462894f018602d44a4883912f925268f2806700da000c95189708b27164c72d48f19092000c4b5806700da130c8f28537137a22fc4a780c3016a391a470c849000601b403391c726d625aa424d1e5136e2384001894f018a02d4034806712e223144dc884911e207e44be8e37069e3af4650484980ce01b400189710986146c26084490c1201ac424829d047209544848ec51291212618e83411382212436548f193721824033806d000625c426180c5016a01ac4789075053923c64dc88f100ce01b4001897109861304224894f047218c442a8807113e14e44e04c9f80d2019c0b88c9f02c632324dbc06d00ce384447091e51ef9238606f80030e0e36dc73189b70e56223c403910b115a25a4858829104b2470447050b180d6019c5a7829d216225b28e0c94f00d2019c1938ca1113d442e6db898300da019c70850b1863a32ca731c8b1129e030c05a89611c6e391e4be82150b3e07e47134e3780da019c95c49b7800601b4033896f136e384622b84c09b6f4acc6db4dc987c238dc7774db792c201b403384c099671c1c6594cd1868224d2659c6992221328e18e893587b6029c422c69505e1037e06f88b085ab0b541a745d981b6037474340df8bb22584247894f018601b4035806900ce007400990b111f604ec44d816f1cc621140f58fb50b4633444b98ef7110a223c3ee8807080a0f7c1d289151e9e051c1f481271b92328c6db84fd01bd17664b0893500d2019c65985d91c8e384403489730ae637422ecc06900ce1762723c5a326da391c4be50b1a2de266249ad16f133251c408f81eb129e42c488594730e161cb4446875f02e6051c7c18934a217030c05a821522162582858c0c3016a08544b090b12217168c88550b183d6253c0358069122a0e948e083df0e0a42c4a39c59912e551c606180b5041e0f6487a83810dea324299bc3d9266d51be0358067053d51b634793c6a8d70f7c9bac06b00d243c272dc53712f915ae03680691dca3b6c2b58de69a1301b4035861d0d62396a48dc7090e16246a404c80919de4dd476a480990123424674546983ea3a1c06e8178a4c7498c2015467922234da88bc457220939de11c91868d371a6c28f86c49b1b0fec82a4d27a22e2aa267cc02b003a513467c8e149a3f02346c640d98dda1bbc08e40d781ae349c0728d1e81af035c06c8e76a8cb4de422f54639d8e3b642488ee0a58f4b1c5c351db880239ea69ac68f20392e868ed8ba08423084469a4dc59b62374c2008dc4a8c315345bd545f8dfa51762b0855f005d516e34a90c49ce3021c0448e70a8b303d420a834ea5d71d1430093ad0bf91f0638386991fee419c8a0911111161f043ae80e50d89419e3839066855f16648b2421f843e0bf41575091a5d633da83ec16101a540fe81f909120f93e2e0428f8aa13b02dc06585489ecf3d9c84e92248bd717ac2f74fed80ce01247f654578312439a757c5590b09179675785e51c9551564ef8b130b322c826b0cd6119f94c062289300a8a700d406d816b00e1514604382f51f31513e29e86db09ea03ac170544d876643d2170c4f505c213c2a25c0a70d2a3e7aa24c2391f8d511e38f8744a88b0fe49a4422382f6088a6c4c73b1b1150e61dd8a329b130d0412c8b4f0daa1cec12c8d8921ba094ca2042319e9e08c4a1a508d8e3a10d41ca84869097102474388010dbe212a45cc6b12119088e111840481db03b4a1c83db239503b61e980ed0b1a22e4a1f544384b20d0492386d504a62d3c86e944189d64ff2a1fc71d0e8a4ce4300543d87c24d62a1dc16719154e4e04582e691731c94076858d07b60f4c2fe86010342032c0a981e12726162445c83af0ab60a0429b84869f731ad48464d238b9e2dea468cd2313f506860d0820f0c0103b61ed83d301da0684300820f0baf078482a40ed9f721694a1c83d701da23442eb90bb87be41522ebd0bb13f6281c4f2817d0bae1fcc443872ea17707bc09290bb2823173c5e950bb880a200440187dd110e42ea468caf513ba232638e874503de5042076c3db07ae28b42d283db0b4623247dc8a3d14c62714468871d0e821d141aa831b07be4594a1d872d110a223c3ee87f1100e0dbc1e48405080608e415281eb02be0c74301914f05ce) (ReplayFast.packedGroup 6 0x41a4831d125626d4493417992c2000409a80ab06920c740368067118a230c0bc870b097e130428d858d0d96443c3944179828a229a09ac01312c202d40558001067a01ac033801f053e3fac13340dfa6ea229a05ac0df003a004c05a8001077a04dc0008179219d02d645880ab0002004c00e813501be01a403391c5033605bc1f8841d0169066e218897d0b46258206fc2eb00d6004c00e819b026a037c03381a5053d037e17582cf033600048de88b70e12037a175c2cf033600041db891b05d6037e45380df114a0d4c8e28f6285d70b3c00083b7123602ac20e8013003a066c09a891500d2019c17588d312024cc409280b485d723342cc933111f50b3e009801d033604d40558001067a01a446288d71356242409281a5059e0edc7be9187125647f469e42cf918a02ac000806b00d2019c0b781430b1a07ac20a83a524ee24aa0d2c0ab00020cf4009801f0522099c8e881430e0241920cdc0ab000201a41de84711022066c46289ab1256050c0a3841528d6374a0cdc0ab00020ef41e88471070e01ac03690cf1826030c8418239198e204448d819b082a3a4ca35892105d624920cdc0ab00020cf418e81431142228c45e88bf0c120b3c0cd81a51ab911c600e8013026d0086214802088d3166491443f1800201a4033816f083a32621f6c00100da019c261906d09810356133829e815701ac03382a11332019c035829d12c20fb406a80ab0b1a08e400083b711f63e9c48a40ab80ce01ac14e806d098214dc05591e323a2007c22b83f111bd03561f688fb01aa000491983b712290fc6795800081ab25844cc806b00ce47a42c680d487db00040358067077a0a821d8c68721a50b561ea8fa282f301b403489a082e31a444f8416982ca057c607414f824a3d820a2c001076246f206fd473116102d60b8943b193d025611c8b4e80071a6492a4001916225840a780950b4625cc000800302be053c238858d01be051c05a8829125d049e3488f14816b24541d988fa8007037c0a7858d07da11c44b080950b4602d4446875f110a1f740008169028e24541d988fb0006049c0bc803706e9000e001894f01be053c2c683ed08e2258404a85a3016a223c403800102d2051c48a83b311f6101444287dd04424be43dd87f90f6e102417b889b131205040a2870900ba1d342a7861110f60d541f84169829e258404a85a312e502d639689670e0e269204ac001129e037c06180b5003a25f410a81f9012a225423883ed029e16344a7806b00ce26243838168812b019c9b28d5c8007253c001897d03f2030c05a821500d6383a001c001029e030c036806b00063ed43be81651c1214ac70640038002000c0b2877c800b0c8c6594003829e000400284690bce037c001806b003a0b54295859302c202547058d51112a4d8470340958bce01ac72e8d65036a025468c459380d6019c661452b829e00044b085a30ae625ca16ac5e700da01ac0338e53197e38240b08d63036a345404ac03301cd0016036806b000a025427e84ff1cad0256036806b1ca6142472e4005818601b40358fb5000a059470485091c190016036806b00ce330c2848cbe800301ac0348dbb00020fb44c4400180d2019c655814f12c2253c2c981f912fa07b40fa81eb01be11c42c687070e5a222c3ae8885109e01b4034801d02d6000404a8037007200146a188951b6500162d180690c8611ac002862f1b6a23a412c89a2812b000c03480750ece1dbc3d7882d012a0b542848de685ab037c0368069003a004c6a18895027636cc1b59138812b25840a7897d0b4611c42c6894f0e0e1cb4445875d000601b40348537000a376428092550a550016322846b24aa26a42a186028003053c06f84710b1a253c383872d111e201c39384690326000c0348001000a025416a8d0501061dd42b6830308050b560348db4812b037c001800500ea1d9c3b984690326253c034801d112a33f41488083012a34fc18f856c800b037c034801d006e00cc67e889519fd00060a784710b1a253c383872d111e201c442884f05aa190c2fc8001000a00dc01c862f0b4e11c439380df00d201747cc87b904de0e241e29079130517e600185f9113615b22fcc14f08e216344a787070e5a223c40385a786060bdc20142d588d2037c00180c5016a01b4034801d187e350c8ee8895035e36cc6d08037010a15b417b82fd1b8236f482182d48b2711c40a7858d0e0e1cb4446875f0006030c05a806d00d205cc0bb80350b4e36b410a8fb50bce164a2d3c471029e1634383872d111a1d7c0b98177006a000c06180b500d2423c10a8fb50bce4d746f045939bb24da46ee447192c2053c2fc8961029e179c238814f0b26037a234c961029e11a42d1843112f911a646688b112c2053c06180b5041e169c4be85a9129e01a40f7899912e636c44a78ef7111a1d7c1f689890e0e226c00e8013026e030c05a820f029e163406f800300da01ac0338147028224541d988fb238a1994a348c8d1aa23564234874a8cc3137c2e1456b8e3a16c21f6c96107da053c2b585f992fa16a44cc456b8ad6169e0a780df0bce164e05583c10b5d15ae1f6814f08e3169c4cc43ed88e2053c8e3806b00da1c6c3318607237e260c2c6856b00d601b4330869713261cbc442888b109e1d741f6456b80062594639883e88e3053c2c6800300da))) (q (q (ReplayFast.packedGroup 6 0x2eda40cc4d70286430c2e393bf0de643cc3a244e389c62ed23d3c4030f0b0a9418e918289c72ebc5a887850f4e49a48c88bad16221c2c39485d1110a294c3f8886107aa206457291071f4e2a8c11c84e290331c0c5fc8ff515462ecc1538f6700da2ec2408c69725791fe62e88a528f4f1e145a8926916ee2eb43d38b110e3e1d141ef857b13e91e9e1ad8ef307c21744442888b111e2e9452987f10eba201c2fa83c908063bc4152831d23062a8a3c2c001175e08c4683878512ba1dbc3fc852f0f4e4cb4995886f10e21bcc382871d0e8e218444390c30b861a5c39484c7257a4b223fcd191018617f23d3c00112ba146c29786c5265645c23c2c23116a22ddc3d387850b1a04c4300871f03d650f458847a78e0a1c1c38487410e8a2ec45d4869707be1ac42ac8b3f17651e160008d070bce16dc3948885111e1fc440385d316221c7c3a0874507be0c6c550477d9fc2180a2e9c35b286a0f848a78819080a04140cc81830f36174a3bac69718c51dbe000871b27c64cb2332c0010e264d4469b895d07ee4cb495092270b8e3ddc83d42318cca1c4c8c68230874b0f5487242318cca0e945d58b51175e2ddc3a78a5324de2b942c9817d046204944fa474f8d1a1bfc8a48f0d15ca2a8c2c98ff30fb63edc77782a722262eca3a5c7131a6e4ce486346758dea1be41b093451e7a07ea332c3a50d1a2eac5a88baf176e19d4551873515ca4524332473586aa090c7d89197176119d61d2862514a6173c5d546259e1a1ba41a089352306089c3128643857a369c18987428c4b3c34374852b8d4e1d021d2c3a50a562d445d7862515ca2eac2fc8aa3246e190c332c5cf14a5190e121835507aa40cc3188bb3054e45fc3e687f3059240e418e8cac8c4b2eac38983bf07a246443a28b1107be17e4551923706b61cd443f8ba917661534312463187aa21fa312c7110c160a9c83445f98d2a3e3a295c3a50dfe2eac5a88bb5175e2ddc2958ae50b9e294c7868aa3064e169e12184e90b27470c588452b96ee2d445d58bf915460c9c55185cf14a64f843438bb3054e14066cd9381162113a61f0903487e31a1c45c43a587e22eac5d78bb7074a2b94754890d0b9e2a8c11c8a5309c70cf449a43a596a22edc5d78bf915460e941ef85cd0b9e2eb42718a52874b464458883a507622eca1d2c35b0c160a9c6f583c90d2e1fcc7ba83a50a9a2ea2271c3d104164a9a238c053187910c638f8b0c87e32eac5a88bb5175e2edc5bb85cf14a60fc45d9843115460c9c1538f0325022b9411c83d91c2a366c588443197662d445d78695278e029c1ed8ae506aa460411c893505de0ccc15e8019005a117ca2543f18d0e4524572890d048608e45518935014e0f6c18e82ef054a366c58883f11eea46c45d483df256d0fc634b86b122221c1c5d843ed8d2a029c17743b58eba417c36343a586b61c2c42d4181a2ea2ec20bfc17f03021d3a175c0010e3646549f187450d2e0c6c73690b6859f16240d2c1e71921066e9758f7482f316b48f2416990de49520a2c4d7194e171a0a1c6f70de2170c33a8740826b000431241318002341c975874081bf000495a40d5a4aa0c9c93c40c7854a4f0a062c6830769030e2d8871d21ce4c2c8c740b589ae1a1c86185c71e1615840c540ab8d121cf2036c71b19261d041ef869707921b8c337406b8d624652034c1cd222226ec183850101c63f72033c1b5027101762b9903e803f00040998130803b03e47fe400ba5ee055a000c00100160f0c8b7800a8027183c6ff400b803e004c00080b507aa488c00f81350002002c90880ab081a13a4301806700da25840558135000202d40059211081a13a426184ef003e389400e80c30b5e4db40c8401f8156004c11c80b5026a01a4000800b242211244b08349063a031c062806d00d6105410581a920ca0fb44be84e30d0e16bc8a18c6f0e3a1a5c35f86630c0e49cc318884f10de1b1c74740138026000400e800b02760ef4a37400b803e002c02e8135000202d41ea80ab038a13bc82b401f803e002c09a8449000202ac19e8143118a228c4528069223e22f2034c13508ae258200fc00b00ba04d400080b507aa02ac1de88110286071406f84ef0819002e02e8961000202d4055806d00d6107420a820b003e433c609914907da002c63785ae803f04d44b08457000202ac20e833d00d6019c009801f01a901760558001067a01ac0338013003e1c0c380826700ba107414f405d80261c0c0558001067a007c380826700d6019c02e8411053d01760558001067a04d405a83d5038a13943808703089201ac03480671f2e01740a2817902d2231445188bd223e22920bccc4d071624520a2c0130e0602ac000833d003e1c0413380b503260ffc035806702f104d64b08001016a0f540c980ab07fe01b40358067003a004c09a83bd083a10441db8291027612fc260851b0b1a07140cd84ed09c2415c02e8145071605e66258c1518a600dc0fe4145800202ac09a841d0822004c00e83bd02762584033806d097e02d41ea81c509c213b482b805d03260ffc6268c2f0f0a306202ec06d00d601a4033805d188230d46168c3f182230ec044850301b600d40b581cd1eda0c0c61b413580d237440338cd702f2258409a806700da12fc28d84c10b1a05940a2819b00d601a487880ab0002105470b419b8156) (ReplayFast.packedGroup 6 0x3672731cb591cbb2c645f08aab18f62dfa593c707164d396e27c85152425395e28b82e09ca74e644ff467d86920a8c150822506320c5c33e413da866079409e83809c23384412d824f1c1937c60518df082670f6471b83850266391e48185809c6f1bec2c04e1187b241ac1c38133114d383e85592fb003e0e12706c3d9003e229c1c04e0b83ce1622704c2050c05381e70f845d116d37fe37b85c4994b0f5c347837104aa0d0477682f1008e0a72593c7090e162c9a606d16d03012e66347944296e7096449a4b3b994a2f5a562cc0d16762b145b98dbd173d2dbea198744868b14f41a24b35878a011c1514abf98122e6459a8abf1b7a2dba6f7c13919f9379e82a895d1189378e11c93789bbb1c043488f089bb32c5c2e88a30991b0c7434b8c8c9ba724940c485c89b831d1446988c327cd36f61538f489b6f057c8a746198c3236da2ffc9ab0bfd36261ed91ec97f736245fd4dbba50e2aa26d6cd6520c236b40674db788aa44126d9c10f026d36c6151839b053936b64848da18a8e43726b2c3f90d5e46c26aec25d1c2935665ed859f1409354612f8251005d353e22b8537149a413c79884ba9a7f14bc3014d3d82224972205c40b0e7934d62cd8bda9a5f26ac3014d1f8b46493a68dd0650c053466129863f169e510268ac01f28990c2615b83091a9d34269d286d299ff2d4c2c88b56941f4ecc5be499f8e4a4c7a0f9c99f03de07cc50745318a8214c40674cf19e82043a66cc71f198d32fe631868d197e513a5c9cb93177d33465e085991401331e1fd8744998717345e64cbf8d2e468a656cf4125c9329e28a84be994b174452e4ca39796173c52d4ca18ab24bf233ed3290da908d611a867c993f4684121938e99330fe40674c8d8e761b521cec35f073a055c085838098e7027c0674c6f89e24f5c27a4c638d1a416a629c53d1201313602c9240989727742cc8ae6987f0d0469a4c3b8202060a61bcbdb0ba2298261ac4c72101306660c829e874711f42d190551caa16241d19310972716644ff4a499492173c5c94c2f914212fa616c07d279d15fe2bf86fc9833305494c82810e4601ec03e88a3074e0eac1fc9058982b11ec35d93c898233ef49824c0f850249125eacf7b17a91dee2ad877a976308349f3412d82be04b25d7c23919452eb63468ffa8b07439c2ac90810b6a4c2c2c485830902438a5d4c17b07b640525d1c68d22912e860cc935890bf0c9c42f46b58d661ad4067483987c220e21a6c34d1e952cfe35386d2961b0a9c9414ae58b7a426a420c84d10824a0a550c9210e8127c60f7889e9383146c93d49bd86660cfc06749b980fe0a72265c74703c2132a4dbc1df02b5017674f8d2d1d5a3a9c6e8805d1d2d26ae05d80cb041d26a61aa927c934f10543a249a581f623124d1c3f3262a23124d0c6bf0e8d26669848744932713b47bb49898e3a4e424c1d30920a925f6a14920292e73f9c7a78239023e25aa4b8c88f0472047c403896a92df0a9c34c92251d0649524b6c3e103f23d4ca0d43f189ae0fc24b5d0ef214e24d24b4d29315e10fb61ed83ec92cf0d3c186830f0e91259664891e10e8903c6078807e92c745649ef496185364e8c14f494f9e36011c0e24949914a24024a2c0bd0192032c0f281e1120224ee2768e24925f032c35f492b84723342000c0011a3d249e000945e924b0004a2e492180024baa48fc0011741246e000940c922b00049d6490980023ffa31dc0010c75241e00093dc920700047504901800242da3bdc0010ef523ee000911a91e300047c645e9800217a2474c0011f8123860008e6491af000476048d380024cb2466c0011bdd0cd60008334918b000499548c380024cd2460c001267922fe00090b2917b000491f48b7800245da458c0011a3522b600092a8914f000497748a580024a82451c00125d90276000809c91430004766489b80024a6a43fc0012181114e0008452903300048814817800233623fcc00121291d3e00090ac8e97000485a433b80020cea067c001019d1cd60008ef8805f0004017466590c221622d3c7032085066e00087130b4a066a271c62324c108c640b88548303138c389918d0cca060411885a70302138c0bc91c30e9519960c084e30e262d445d7918d0e9e2dda271cbaf046206045a8866514a6138c2e88bac8ccb2edc346862522922a8c39a8ae48bf31a9c26b94052805138e8cb909709c616c2189c68d0d4e135c8268879046a1bc418993448b4f465c271c71d2861101e2ac905525fa3e120c0cb510462138c5d784070cca2eb43fc85f915462ed43188bb3054e14045728355048645fc4319225030114061df916e880f2ebc2718b510462101c5d685010ff1164e3fc8bac8a032ed45bb86ff1e1a2a8c1938593176614042d38ae48a031bfc7868aa3054e2ddc5da83270a01164e7868aa309ae4e543438ff511722ea48a48bb115ca18241aa824310b618b42a5884f284e21bc28d8ef0880f2ed45bb84e316a208c4389874507be27d440c8a5303de05145d987df15ca2fe45518327054e101c2c947df83de04943ef481989c61c4c118874520024d445da8b7716a2258c37f8f0d15460c9c40c8bb3054e366c2c948198002206435b83fb17451996683866490b7182438692aa9093182c946483f89ae171a41cc2a71bd520b66528d4890530e7448844e389c6)) (q (ReplayFast.packedGroup 6 0x493409982890a8a0e3c31683d914de3e8c8e5438f88fa1c6c71b85a3071e3a3c55f462d8e060e1430f801f9f46007a30fc61f24c115162c0828d05120a3c291847d0266163492784c109d6356468988ef0a89160623e871b0cc61bdc60988c7249a04cc316858107b23e8c61b4581870a16042d1801f986e451400f462d88fa1c6c3318607026608e43168569158918b637b84778b1a40ba1d1c35f0e460ecc14083ab0e0605443bc889a827b29542e78bba82671c6c09e83a3026611dc1af83b305020e9c1fd83f307561c9c1ce83d90b62068223bc3a3027a0ecc140813306be1c6c1d383fb07560604381839d27fe002c9ce83d90216181c86882390ad22f521d1c13d06be1c6c1d98281074e0fec1fc83f3075604cc38181510ef20e8c9f18f750d2e11dc2eb85fd03422a8428d906b0d8a08e44378871109e221c39486dd0c5a261a2ebc5d7002a02cc80193828baf226c4b044778302168423b88b51c210e8e381813d06be1de41d982810e360e9c1f981330e4e16d42eb824987b24514708413d8746092438d83bd22d60f443938a41026616cc0c0939d0efe04f47ef8e10827b0ef41e88745030204f47ef927511a612141a3842501ee03bc66d845f04b6015c1c3477f877a1c6c1e887451ee62904365cfad1cd11a7658a85cf1461188655e85d1144509261d1871b02660604393824925a216c4098862116122c4c4ef86cb1509188638d86411266188434e8b828d97132477b46218e161ca4442886111061884524860b252a3ebc84f844d0d96173c5238a3b0a9a4fb2365c70b17122d244f6895706b64fb42a883028d3b1c2c394888f100e220c3f388850fe2217c2648a948c431c2c39488830fce22143f88a1f0992286c2e78a908993223c403888b0eba3d5a124c1810c824e741248b1d0e161ca444588830eba1f9c264852117063bc47da44c9972e27f2124c2490b6e33540c984c9162e148458489b5064e2a12264c70b0e5222144458883109e21843ae87e70d36188484f929523261134225896d1f6a426c941823d09921a7441188250f7220cc13885210d963bc41948b79168a27ac4a6941306b60e4a310cb7f15561c2c394888b0eba36f4778852116d509267d691d31b761c2c3948885111e1fc443088070492483c5728b4513ca490c5ab424996fe3d2412443a38e3604cc39383a307a20ef48b58a410e8a26244d18347084a081c2da85d7a86e472a23bc1810b1a04c423b43a382661c0c1d190551f0a175c0f290e70c420f644a2873c8c433dd434b818108ee180c397851b0efd11de2d0881c87471c9c93485b51e6239d42c18fac85bf28642e88a8684932dac2e68b6482670924099835f0e460ecc14083a7182a0fe41f983ab03ce1c0c6088113073a4ffc8cd86f70e76008c03e8961271203e416f85c5161d01ce7028d991c4e01cc679424982660a041af87230766303c31083a3074e0fcc94c824907b2451468a424987460d7c39183b305020eaca0b91ca826709241ec8133077a45ac708861f08ee1c6c3a2865d07ee0fd435d80cf040e3db2099c24902663e645f949338e161ca444187e711161d7444288610fe23ed44998e5d15ca2e0c501942517852b961ad8c7b054e0f3c5728b7a926724cc1754bf38e4e08445f9872f111e201c7d8cb1713be2c249218a8497e71c9c2d782111e6225b473a4b97972e2fcca128b6c92db1c9c108870b0e52223c40388830fce222c3ae8fb51f622f645c18a03178625b45ae4fb595322a3c5529425139d3ec61538b45253a2d5a7d6cfad1b753cc629182bb057218847984fada41e0a9c707cb550b9a2d5a099c47d071e3e8c8e9871b249a1c2c0998729110a222c430875d1c1d3e8e2d1943e9c1f36ec1ec9145241e46d47d182391c1e1a5c94b4e0f87b2383a099c58d287e163438d83d91ca6451409982391f471c2c890920e849309247d14e478b5e3aaa124c3bd07a21c6c8b58745027a0fd41fb8f7314820ffc1b587271c8e2f546ec91cb0e1622841c792750e5216bc46988851cea01f41a3884f098a33cc7448449049218ca723d16b07a2290438d858d042211f49268e469a07051c6818f4c871f1c6c23e8559071d3e8e7bd8f998e3614dc7c64f8fa8c22de242fc70b143e3d241f0935b10be100a7c6d33b0c053df69b884be9ef7190466acdd923963f2c809870b0b6e0f841ad872b26b2221444187f10fce3bbca1a8cd526b5287e6de943507c23e0c0cc8a1f2836270a444c2f511113db638d87410e8a109435d83471345184e09083038fce051c7a6839304360c0c13887b70e9a184c2a788369bab187c23b84510abe3752723ce37077a3cbc867825b1c8d3d8e38d89269e631c6c7984d3186b645ea582c27b1a624932545ca8b054e2c127a9d42516bd29061de8a409e974f8c8ca86bd1201114e37c836106c6114c92f4dc18b462a82527c25d230d290638d93e31b81289651c8a77144a293c63d8a409e631af432f4f0b963e4cc45024f03a5b22f1277cc71b02613b5e58b859f13bd3b3658b8591162520464088742871f0e3c8734ec1a68e108a75ec5130e813a8682a90a91ee915162a2847d20aa3dd42d1901b0b1139b625c82a099ab3b5c1c881d10332041466a87b6966f1c2c3838b36953b2a7477682e88db30f1466f45358a6a1ab436c4e658c1e454a6cec68b0a72) (ReplayFast.packedGroup 6 0x32405b8e931c2e4f341a791da8437045c779888b10a6221443087dd0e16123c19783eb140228144ee860f04da1a648c28cb306a63f9c7a789590c961924195821b008215442b7892107d2453a1f5cef311061f9c3858f5303da262c3068aee83db051c77988830fce5094446875f11161d74429870b0c1e09b4235800320ce1a6465993c50c960cac031826b0aea0ab40f687c308d205dc3b4803527410cbe39383c5022e3bcc446875f11061f9c44287dd091e1b0475585af27f630fc753832f139e27747f38ea90472461c4ff432fa84a051c6e8935f02b6057448887d503be36e47498ead1c2e0f9c496878685c71a2c78a411796122de44f581170e4e16c4132c1471bca056c49f895f03be3664679816b1c4d045e08b8b0883eb099445b411796f2045c0d38727003e0f1475581f513d61c9c1e28eab0b5e2c2c394888b0eba051c5c28dd102b2008c17541f58e4e16bc00f83c518d20b8c9fd8e5108b5045e2478b0b0e52222c3ae8853110a21840fa832f0bce045c5c78b910c1e1a648c28cb3278a192427d846d01ca3c5a08bc11703ea2c2c5278b8113d62e145bf87291116214c30786990c96018c3ae93c519660394833846b11061f9c94a87c114da0faca0d411783ea1c9c1e281171ba2289c5bc411782b2056c0ae80290056045c06480cb057a1d8c35f882a865f0cbc5bc43c784aa4032197c1f50e4e16bc585872911161d745c08b8513d6419c9e28147054a146c6f2815b02ba24440ef83c71dca17ac5a541f583ea30fc2a1832f149e1e023d8d2591d551e060fa8c3f0a862c2c19787b10e5222144308b9d1f5e11243c047b18c1e2c2c394888510c212d65d18cbe88c3056c0ef8602865f1c9c1e2845b0d1647ac512832f13d5116e39383c508b60cbc54d8b8d1d522b8222dc9db13de3aa44e6432f828e37440ac815b127e008c06480cb1b0224049f28a2283eb1c9c2d78eab078a0cbc12e868b1e2a116c2308de5144e255445b81f488c3097408486f90d163c541b5848f02b6057449f81df00e60e1425a829712810cbe5858729110a213c5c0832f0892464c5bf432f8e4e16bc5bc87271d560f147638b0b0e52222c429826d065e183c3d884610a2a192476f866b1cea1f546f28a27828e27aa3d8c53909750cbe1b586c1057e09541a083711c763a247768045065e39843eb826b0f61289654d8b470576428a309c6130e51288e57889db14fa2b540a382a71ba21f5473546a1956a31ec5b141f5948e17445c54175828e11a40ba81ed03ea15b2235c60f0d4211ac324426d8c1e1a8c1364785a0ce1e14659460d910a1f744418fe70c1a3d3a50dc97315e1279e0ee89088fab05640ad802901920ada3c0cdf90faa1e02352c7f10d4a2b0463d8b708d4b1b0443087f1109e343450f8a9313ce07bc9e8840927d20fa41f383250582426c3529282942707bc9e8838b02ed27f634c8ed1278911061ca844093e3341c7a549ed8e3a37021a6c68d0699276638e8aa093ab0f6467c496da11a4afa119c6ef046523be01288ee888b1bdc22245f7891e17da43fc61910fd160637a858092c314f487d4957861a51621cac71d0729001e032800681ff018c07f493380be43f2490c06522e5241e1af939a8e631cc48ef48ef8032241a222c4452755232e6688bea8b37166c55940138e1a004a181c72f11061f9c7548303153d217e3978613910a2184427860b23263434224823906d9183602087e706a61e34309457191020e4a1b6c3ed25824212181c9d515122adca128a948537112c306862a834f007c39383c50272217c6c08fd91ca21cbc4428861109e220c39383c50272360432091a11a1a427c11c8571193e0a6c18181a3034e067470b8d2d06da37f22b8c727078a04e46c08a2d0346069c0ce8e171a5a15c46fe485f803e1c9c419c3c5049115c6824836d935615c2181c36d0082271452a8a3111960484384830290472b1c5688a7b13b227c4513459b9546166c554477f8e4e391a316c9eb0b422dda30fc9e50b322d4a2ebc6950142343a2e9cec91db6125467b458385e20bbc19982bc853709fc199829a8b031bec5b785c4803f2fe48b3801e88031aec469439d99c609262d88eaa803f465c00f41578146016a099ce2708023ada00fc01f0e460d7c14083b3074e0fcc00f835f0e460ecc14083a70756079c1ef81330e0616041ce815718220f64015810b0c0e434411c82491e0624a48fb8b9f14264f44539458186be0ecc381877904921c0c1af872307660a041d383ab03ce1de40a883f927c63dd42eb8997124109261248c3688ef0114181401f82661c9c38d801f07a20ef48b58a410e8a0fdc6ac8c371c2200ac0aa8e470e36156c240858a803f04cc00f84768a8b3be493f8f8c88ef3c0c1c7cb85163e2fb45588dbd16bd007e00f818102660e3c167813312521ca44478807110a179c2a287f107b229bc23b454582661fc482a89290bce1c6c381873d192207944a290e708ef289434e8f690b9e174c5c2438f8e4e007c0c08133273a2afc2c18e8e859f1684502401f8e3604cc23e8545003e0e3c82a85a3059d0e3e23b838f20d630da00fc5810516007c29b8d1e803f04cc30f801f07b229bc8e5461f88ee0e3a00fc1330a8a11f438d924d0e06187c00f838088ef11f42c684770aba41542c48e0b02a915162c0847d0e36))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf147358eab0672465c136828504d241541ef8f85080602dc18e92ba8537045c34591490e4e001408b81330d1647ac15d83c51cd63aac345813324a60ce41369055262a314a136c68b1f5a16d496f914b117909ae5a282a7153104ce12c93b9026603b40fa42698b463aaa132d0551d42032c7c2423d8d2a1c0c10dc0ed0e7907d61a0868f1539045e0fa8ef3110a1fc47318005022e007c0fa821b1de6223c403888510c21c2c94a823d20aa3dd41ef86970806101494182c1143a07bc4e742618b6a472c42e90e3210108f63858faf1de62214445875d10a61fc438183d9048a08f40c089fd20860e3a11ec48f252a3ebc0228fa3208608f41c74245955a31ec5ad423d800630e49e28aa90b9a31d210dcb7f0e161ca444288610fe22a645a282a7213630d457241f597f2045a0a0c9d901823a8208bc70b000a1ca444287dd0fe2045c0a08e630e161ca444187e7110a21843f887dd109e15948c98d0d03ea29fc63d8ad683eb3fcc10d414196fe2a647f98ade822f1c2c394888f100e22143ee8005028207d415f870b0e52220c3f3888510c21fc43ee884f0aca464c6868117043627744648a2c8437011484f860b0e160d4c7a7823f12b21e3421681030eaa1d443e3882f0b7216ec95e909b286a0c0415641f595da3f9c7a78239023e25ac8d041418e161ca444288610fba213c5bf8adf13d6182c8c98d0d22ba112411c836d1489045e385861280e70d043478b3505e100160398005163901ce039801f164e001439488830fce280c5c18bc3284a2d72039c005163a1c9c1e28249000a2bc43858729110a1f747f38239230e00140398af106062f82039c005163a0014397888f100e22143ee8af106a62e0c7268f4f0472047c4b58fd6800b1c9c00285b1022e01cc00f814103ea0b8c95f8ed916222c4c2338b1a828301cc00f8117000a07d46528181164e1ca44418f451116214c442884f13be244c48b8b1316322c6c54292950c160a6c75c8467048a08f4351864d04de1edc3a68551028215e20facb1116262c6c9158b1e82ef2b2458c81759d522a12099c2610d26381a097c2610d2609747034117822e3bcc445875d0e4e00142d88073003e04bc099826502e904be08b812f02ee3bcc44187e7110a1fc40028a1f0e4e16c484b9012834f41243fc417780e60f648b6807307b204bc00f81171de6220c7a287e7110a1fc43858005181a3ed463d8b5916b62d4c4f2860b08ce3ae4681869707be1d1a097d46d00e71c9c4198005822e001400f8b270e52223c403888b0eba01cc4ef8b1b025e28c40f78409063a05dc58f800320ce2a1415283c682ef2eb42e88b16825f2c6c593872911161d740978b1f00061e14542412f9636183c5938729110a21843c58a8516020a9c33780698d2e4042002c07316261c2409781170e5e223c403888d0ebe222c3ae8853110a1f740398b1f13be2b2448b8f3b00d2069c5188b1b024a4ccc0f793d108d60014001906706ae0ab40b987c70f0501a608b80731592277c0978b1f122e244c397888f100e1c9c1e2817716320cbc6e881f5150a227c193815f08063d9403441f5a77209641ed918b0d26094c3d88a9d03db0c2c14241778e5e221443092950c163ebc754823908920db4542412f80e61c9c1e28eab0b5e4fec61f8727078a2b245428ea916321a2c8f583091cd60a9c580407380e627e403981171de6222c3ae812f003e05dc09941df8d320ed2099cbc51782000c8338cb302662a920bbc12f149e007c03981171de622143f881770f161a820bbcef3110a218438587271f5e1124346853909e2131c28a92bd09761a5c63185ae825f01cc779888510c21f745738fe722ba08e452a812f230e2efa097c2390e16182c7d78ea908920db45524073822e3bcc445875d0436007c039812f02eb2804502800320ce32cc4e78133854a0c741e3412f9de622144308a010c1e04bc4e2878b096a09a2097c8b5025e1a2c12e845303e904be3858ef31116214c235826d0c1e22144ff812f27da2792097c70b1f5e4a540228ef3111e201c44187e7110a1fc4372854f13ca0f84a1a8f831e920aac201839101c20b6a039c1170436007c2478073149e3bcc445875d11061f9ca128175025e04ca0bac3d7151e2d7c0018b5a82673bcc44187e7284a2d6c38581471de6220c7a285770af21424446875f1116214c13681ed013226545f18351252a3ebc11c8045070a047c0ba412f86d63bcc44187e70e161b942a8878d025e262c5ef929508ee3eba097c70b028e3bcc44187e70dca0e4c2a78551111a1d7c0f6826b025e26545f18a13252a00dc2ec8932825f07b40978be280e7051c10d836b022e123c39383eb02ee37940ad815d122224fc0ef813300e60a5c74441778e4e045c10d801f0b5e4fec61f8a4f0d82051c779888f100e22343af88831e8a1f9c442870b091e0f9c2bc85770a1205dc22d86a514b9116e779888510c2183c65f41778bce051c30181eb040611a40bb815b006a37849af852887cf3bcc44288610dc212d2097c70b028e3bcc44187e70dca0e4c135888b10a611ac7a683e70f1a153c2a8888d0ebe221443092951f5e427c02281750ea21e2409743eb9d5637442d793fb08c1086e39383c5022e3bcc445875d0436069c75585af232e0cbc6e88147116a0bac502432f82b60574488893f03be) (ReplayFast.packedGroup 6 0x27dc75546a38d1237da350c3150569188602b8db28c27083445f460da2f20d842ba45eb87ea235a2ecce911b9e0e2c7244435886a1b422d1c66b1dcd164624f90371dc1085e1af821685a30b447bf4033806a00cc67e457785424fc420f4575a7e6107a2b7cc1b183914a67538cd7093e3a5a280cee71d121b0c770449999ae3a9c24c8e9e877f44bc80042498492163467183bf1e3112d65e38147164109261de824888ef24443a242498a02092222dc45b1d2911b65048bf503e2299a235c2a715650dfea088a62842f0dfc1c08055042d118618786be88b7334c24a8e9a88a7015c9fb802b026d0f0638a83c10e65113e69a8bb488132f442e78a6087d71c7c09843e9a3321caa1f3d1d714590f1e6918a448727213c430919324b64af21c7d09b250610ac283880c870b420487384d3030e00ba1b6c28118310d5e4f5859f16f90d467548a18865f0c643a1430b946a173c5964309839a3e22180c08f01160bba171c71d192109168cf887312c108f630a8f628437152c9f6419596a216545a94177899229fa0b1c5d11779053e52a8a5d08ce294a0a4cae70b222baa099c3e902920e42008c3e1286a06549ac40058022280c09980050b3e16840088bb3132227b45ec4133800a16645e18011826600444ef4133800a16840088b1100221c9c00294551dae24644f64011802204cc0a7870b0e5622143f889cf18f627920a7c9eb02670014099816d0b422d44002859f026605b45ab858d0a6e17f2021ce771fcd00465fc8163000a053c4f589dd0e161cac4478807110a1fc43ee8727065a3d3c11c801123421a4c8c38ce301da3f6c4f240118e161cac44287dd1e9e0cb402088830fce0d4c3c688610c16427c88e823f008621ec1ac85cf085a1d44008882f101e1654227414f82c600140bb8599029e163410d88ff13b1086e2cc814f0e1616341a98f6122aa27620a7c70b15ce053c52a4177800a167c0b1870b14b22bac0a7c353029d058e99b817702c6086a021c0410e562214430860b213e447411f887b020610b48168042843708f44ee41638e1605dc395888f100e22143ee800502da058c2cf821a82c7058c56b416d8e161cac44187e706b60f841c8816726b1058e2c68f4f02c605b48a3943f0c3d08f6385872b111e201c44287dd12e5086e4b98aea82ef27ac099c0050b3e1c9c31692d712a627b45be412fa7ca27aa08bc6f30e8901ce4be8934800b045c58e8005025e01cc09981770436007c184421b822e04cc039812f000a1cbc442888f0fe2201c542869d1046439c0bd919d160105de08b813300e604bc0bb801f04361cbc445875d16362a140018b1e82ef1cbc442888f100e208c58c81e3150904ce002812f02ee01cc099868b23d614f46a99319289e2eb4631861902560d2c28b802f019e515c26d4133822e01cc0bb812f000a1cbc442884f16321a7429e919321ce50bc22490c7002e46bc4b0407397f200141718727078a00140768177025e045c3978885109e1f74430813300e608f43908b190d3a277c34a85d72102439c8d484c72616426c75782a50b460ba41778333008e00043de423d8e5e221408b8861025e001458d869d0e0e4204263918515a23c2c51c4073987e01ca0bbc117025e3762099c23904b2343451b8acf2416278a097c133000a0cbc0974133974604be08b80050e4e0f14097813302ee2c24397888b111e1d744038f7520aa0c04783931505d62a2c7354177822e04bc099872f111e201c7d88b1e8267086c097811702ee1c9c397888f100e04cc002421b822e2c22097c00501da47b408b885f1631045e002870b022e1ca444287dd025e091410d823d06a22bc400f830b0e161ca4447880713920db444f8620847b001411e835686db30242e88a7686af086c08b870b0e5222143ee8af106a33f5c7a7421b825e001410d832f803e099210dc21b065e007c002812f04c90cbe12281170e161ca44478807110a1f7450d43039e823e82097c005025e098629e90552232180a097c117025e09144e48f83147e17445b6412f974604ba122c117170504be097821b8e16045c394888f100e22143f887dd15e20d4c1b78b83155e37245ae412fa8da04ba0faccf1026d04be00280ed0e16045c39488850fba1c9c5788fe70472465c0fa411784360984122801f025e045c184800484c3045c122825d003e04bc00281090c0e0c0c779888510c232fc3938a4f04c10c0e9798ca4848b04bc38580050e4e0f14394888f100e091410d83030272360414d938f064e42ec201430b9eea3a842898d2e86133dd475086910176144c72b4303825e086c08b870107ba410a14dce2f140909163858729110a1f7409789eb15be4574522412f822e3d7410d8727078a04bc385829b0e52222c3ae8117000a0914755830320aa3dd41ef8697174a07ac301851b0d8a0e3a181c7271ca216d2122c21b025e1c2c14d8729110a1fc41228004860341547ba8ea107be144c8d24245848a41547ba8ea107be144c3be4245848a0e3c61c8f67098e42047d642e381da47b216dc7010e7909a62da8eaa825f1c2c14d8729110a045c134801f025e2184156ca99170a2e049ea8b4484db14849e2426984361c2c14d8729110a21843ee811715320e3c56f8b4506a60dbc9ea823926f22e0210dc1170e020014349821a826704cc34591eb0576)) (q (ReplayFast.packedGroup 6 0xdee2c68727287e4b5c967848128aa187c385837987c248f2082c70b1f060d6c7a483e1286a4d6c8a7923d039204140c187a1043d05b638180050e4e1a1c8a48ff506f20dec0a284cd0b1a50fc96b94550c3e05b440e44cd800a05147b4869d078e20747a48f8307c23bcc1ad82a503de453c447815f02ca201c201831d143a323c7cd8d60828b430c0a2811685bf03c41d980050d0e45248e580050d0e4e5426b88b9164e404c7e58dd9186e0f8416f84cc89b7330c5eb44d99d1e2f6a16fc57b09b228d416f85cf247a2cb49ca8b2489b315ec3859359247a07bc51044cda47a274c4e58a111385130e1448f6e896b0a940bd93ea83e327cc0f88a508947386c09b4461896e11820abc07b02ad127630e9101197a197a240cf0317e111fe87190230cf111ee5d283c688eb198439e42178f0e1df464e4111a1c6085c016811088e7097408486f90705014629c8ccf21f60d2c7cd8051015200640f6446ba3d633b403f81ec88d306242e24461897213e2228c8b109e90ec61d8802e886b10dc26e8d2f09b510c67cd938b09f10d3e538834f01f213e220acbef08d62d82200c0470b6a1b421dece110c460ec685e84cc8223188c0884387861e0d3a1c0d46307023b0c24b8ebe870312742498ed483db0a8c0f6829e86ef1a1c82886a10cf10a4e9be88f283e307c40f78b9a844b16b438b85b4842f121c8d990e3019a08d2088c6831d7619e2078c43100960ef48b580f102223b4c1fa83f70e6a3dda088c3bd07a245ac149837704b6226c4538381022204342e2881d01e2012c1de83d122d629045d8847507621c0c1bb825d04b60a4c44d88a707020e1c38e8111021a171412a8ce524de11442008bb108ea085c29985fd0c06033411280cb04722fac21a847f09020c7420a90f1163a2c1c3e48a8c886b3fbc5f58bef0d3210d2228c0f100960ef41e8916b14822ec423a83b1042e14cc2fe858d0c0607ac14983771136096c4538381022204342e2825d0e060e1c38e8705023e08e4651869d252a11a48a08bf6886b298c5b08bd3096a05f46d1438791a636cca008f4086ef0a4c1de83d122d603c45d88a410e060e1c79786f50df20d844698fed0aea3af44d3860285270ef402583d122d603c45d8802b003604dc1c086fb0dea1be42c0874511a6128c1fa83f708e61d047f78376842f2314228841e81e30ec48b5804b07a20ef410b824f04b603c437a871b070210d40178e0d021a0a4c33e8577068e114493a91ca886b0f441de80f10e3a1c6c10b916b009649bc23085af086a0fd41fb852888eb0d2489b85351189118601583bd01e20f4437a8381042e096c09b4451918a11843a340f1877a085c1d8824f04b609748b5804b24de0f44381874507ea0fdc0788451005e383445385af05260e046d981111e822284261847b0cb623141a382a088a303c41de83d122d6012c9378475284216bc46984731d7a114425d447581e20ef41e8916b0e8a0fdc1fa8217009649bc14985af08a2228426240f1877a45ac10b83b1049e096c12e926f0e0611d40178e0d114e15747d080f11e8111d63a283f7009600ac23a855b240d128e311802d11a6128c35b84d92781128e3a288d31e7a128a149c07d05261ec4462841e886b5084210841f066e0a4c21a44a38d6e136425146e18e3a5002340c1d91bf5183695e8c0b0cd9169e14990288a53114445084bb0a2a11cc63984f2899b135482844a38c461a02240c4b7054111fe45086e109e5111e25b84f8886b0804067847308a230ba200ca790b9e301a10bc703077a0f441c391790dea1be41b0916b042e3fb4025807d0df6234c2398451099a111a10bc3bd042e0a8a1bbc451088d085e1a38337077a45e437a87ff22d6012c3de88d3080211ec97d40f1803e44ea025c3bd042e03c4149804b07a23c9421240f1842e0f441c38fa9084a085c1e88387009203c210bc2170ef60ef476987031e12251410b83bd0ef60b54769830d06c720ec143c8a51eed092621a84a2842f0a1c423828704921c941de835f042e0eac1e887030502241c1d88cac842f0f4410b428787a2169c306877b077a09241e8916b050e1094102878906ee0e0437d86f506c60d842c583bd04920f4444d84810aed0dde3bd828722d6183402a83d1077a109410287890492093c48185770e420dda143d16b0a5209241de877b07a20e045d883370c1a0d8c44d847f082a0a1c463860307621e1223fc6f50df60f442108205019e1e2423f858a8a531dec1de916b0c1a14a420a83d11762180c29788c48a530cdc1e8877b077a097402a824908423e1c10281370056117c0c085290ea21622294c8750a5118361de82490f0245ac8bc86f50df60f441c384250c1a3e1c1bbc3770b151e0619b877b07a245ac52083bd0f791dee1de82490f821c5e38b87328ca741043c043778e060a8c02a8377049e1dec32982a08c1b0f4430647c1877a16d49348eaa8f7b45e414f836105091ec679484248f133e1c99f8154886b10d422f45a39dbe168c73a4787a39247ba2b7c56f26451b963728caa8f0b3dd42898ea08f0318743bdce2d0ef600ba251c7810946128424e8cee894733842518ec28f074b4c5594549813e15223c0cec71dc2127c679477da6ca32aa2c8cec7264616446794763918a3b023a8c5fb10111b966f0849f1bad1b860288fc48d4b) (ReplayFast.packedGroup 6 0x2cec34c8a5e803749bc00d405188be4c9a027c8a509e9006e00d83d90e063bf4027801b17460f6400580f1020a35740288e14820b002c027801b174603c403dcb6116422e1c5598bf1082a4e1a028c23916c212f45c3404f8a52006e132837b0d1a006c12a83d721d20dc41a086f50df20d8432183b105e1006e00d826500a20d7c13e837b0e0601ec082871f0d1a07d402b804f288e13e427b83fb0a8223c2082c051026e049a03dc35f04fa1c7c9a283fb0209006e132805106be09f438f837b0d1a1c0c41a90d108e6093c12d807b003636340828cad028210ea082c68d0d4e412c082407b8d1a0c4c7ef86270282249a00dc05104ca434412d824f106a0dec239871f06be1a34381801b00f604c48089271048904c62d5903d03021fbc1c093bb1f3e110c27b407b8e3e03c4830856880a303c4005837b04c20dec132825d00a216bc0988fdf00f6062429c92e109450626346818108a61224218856e80f7002c02885af026226741bd82650312333c808853900f61ab42d3418982623f7c02880f1001609940f8413188da01461bd826501e214f46a9805102623e3430185b10de626ac66785c5121206242ea4051a12e16c40289011048a1a9c21a425d8d1a0974527931908d50dee5fc837a88771cec48f802f026a3f0c21d93bc897b2acc5f28bf10a6a2fba1c1c00b06fd0dee132838300160dfc1bd81988707002c265913a80f73f7c1c186fb114e170c03d845900b6145427084bc8997002c07884ca83e3122410985b119c62edc70981f11d350996381934301e2002c1d982650aea0986130913a84cb15d41d9800b01e209940a2837e8aeb03c41d9800b0e0644ec2658c630a7a354c82186a70d5a15a40988f8d0c06030c3798ccf13ce17122b4c53d212e47d42d88f9b048a10d465344cb86fe04c40a280c30a6e180c4d590490d7e132a098c1310c021bcc9cb81a08ac74d4435f4499893206022aecbc717d6119c5db455b8a2e1d02271c67f0cf21ae4895446d801629aa0f9d0730f3107c623681f108ce07ca181c55d06050cbe14293f1065d13067838f730e85116e1fe8744888307843a243b18d4e1b5c2708678874f0ad479e86b90e850e764148744844b42940c7416d805e240c085858480171c0c00580f1179200143449340822310cc6aa8cb102c236a2005c00b0222357439d8f150222002c393813784ba0ecc868805706be1c7c527906b0e06188409b816d149e0e720b6c6f70e3e042c4cf84410b150446005825d01e22d3c002401f9ac2357a005c00b232e002c5d182250016044400f816d0e4a1a341af80f10e0635949298d8d195a241c5378e3f048a31bc2988015028109163468539199e0d2c170422580161c9c112858d212e0842112c00b0e4e09142d8909704490916005868d003e08946a9901d1ea20d2c66c88be844b05b43bf41fb891a13042b781808283009c04880b3264e4b741704135826a0ec2088c00b0d06007c38f8d650d4e412c9a283fb020b14c4369401f82da002c0788005003e1a9c34186d304b61c9c1d690110a7a150422f818102224494934822508b5007e00580f1000a05b433a838320d600143538f75000a1a9c3938313202216c422982452395006e353801b03f61bc43a0401b9e7a3f52005c10500163efc00f400b820a1c7c271800b0b1a0d7c0b687270e060e9c00c8015002e006c708862701be1bf42ad85630282472a1d3c4e3001604141af816d01e20e9c83582390ad215d44c69141130d15d6082800b06be05b4835824f0e3e16343818e11123e41bc72a43a7820a1c7c271800b0b1a0d7c0b6872701e21c0c1d381f5070608e48e581410ad31c9c30f92cd17264b5c44e85351e050e9e2ba855b049e385213ec71f07f209f41d344e3820a0d7c38185690aee138c2948727020a002c127825b0aea1634078857f016602f41078601239515fe082800b049e096c38f858d06be1c0c48f889b0dee4c7a2bbc727001615a411c8b932282232a2bac71f0b1a04c410892690ab2452c47d456980161634082835f02da1c9c0788e1520d6156c8e58cd90341156e38f858d0262193c10843ab87561e4c14c4535854e4a02005c10506be05b4005906b0a6a1c8c140801f074e187466e940e8a6b04141af816d001641ac11c80f10a521c7c29a8b7f15561cbc2648be28a6b14d436e85688a6b1ca494a8885109e43b45f3452987b21c0c7fa4385a2960e121bdc35f27f2135c1c1824f0287050c1bb400b820a0d7c0b687030e3e0dec1409123003e1ac41d381e70c3a199c2bf800a86f7041407885290e3e0dea294c105028a06621dec4490a363cd2156c2ad17050dee39783c706f213242044379943a173c5534199a88e336483883f92132500a082c0f1000a1c0c08283d91fe904160788005020a01ac1bd80f1000a05146518f690d3a0f1c1f08ef31f06221444787f1100e50d42018199143a0c9c6e4914114e904160b680f1000a04141ec80f1228a0ef2082c10501e23dea082c0f1000a04149ca91ca820b2c9c0828a0f1d9a3bd4693837919fd0416396888511061f9c8e587f10b6e041225ad435096a3bba24ec2a527d50416002866920263f2c6ec8c371f0650d40cc810485bf1c6c358849c82db05b407883b3000a0b7c5d18313239505b607883b302d913363538c6285bf0ecc078816d05bd))) (q (q (ReplayFast.packedGroup 6 0x25dc92e81910616268c011835109be06042da92e921021642185c4cf09e607f62e186f31d79072e00883d501461094157931507ee0fd417487270e7a07f404f89a30396096e2c6926908f208420e5c01101464c5479f81cb07aa41dc1fb83f505d21094157873d03fa027c4d18ebd0e5e22143a086970726092657881e3155d07f61ea83ff03261c9c0e28ca9021a25dc92e813b04b600c42da92e9183e310c0fe8c4e83970fdc124809f0396268a124c3d506160712051c2e9002218a405141fb8fba2bcc0f1861a81470f5421184210e4e0a5c0fd80a308d613bc2768249098a41542d742498e4e06042da824888d741dc3a241fb87aa10842118297038a32a4782810d24ba11ac06590550b5e324c0fd446b866e06440a984cf09e50eb61ea92b1040e080434a80a7067a37dc8c182b1019e134484292e30a5a23041d691ac88a74c1c09d80190b050ed606788a124610d4604f83470a7603ea1a6c72711563aa41a2c9dd0b3e2baa19dc4d7030a171a185cca9021a49747aa819085d3004416bc2d705c320ec10583d51eee25743b7852f0ec50b5e1ea8ff50dd220ec7bb895d0a5e234a157cf9d094a06fa10fc2270c85072e3438131115d0046005801080370364002401183960b5c157870b003600143959217110a1fc40a282e100223da20e5c01b000a05148e582d700363aa40028669055e051417085e71ed203c6385872b11061f9c44287f1242e0f849ad8eef01e24d643ad821f02be03843e287ab03950b8600d83c685af006c157800505ae1c2c39588850fe205142e78ad915c60f845d0943485af0abc385801b000a28ac514872b110a1fc425a83e6855f1a7400d81450009048e196830a81bf1874343846b09ae3f7c7dc8657277e0acc01783ab0d6a228486440d98d4e404200dc00b01b2006c34a83d301be048c157835305ae17448c0823916ae0cf417482a50e16485c395819d26e6221216bc3530e160f4c34a9181047228f419e872b05d2221444582a520121fc43cb83c90dd23ba2157c0df1bb1048e89980df80361a5406c93d301be0b5c157834506a6460411f82470e160f4c30592170e56447409188851116220c430887b10a61d743f3909f085a1e3440587551ef20a6c1da89fd0d2e409491a8742855f1a548a88b0113be0494157916509aa2c4a16bc01b27a60f4c34a80d914621c2c1a2872b111629841da86970e81037e00d83d31dfe4f4c34a915107ce4cbc4ae88d28037036400d80df05ae3aa422942d786a20d4c93e8a1c81bf44cc00dd16b01b2182c314801b05ae3aa41a6872f25260de4442888b1106091c11f8a8f109e1fc442987e712ba1dbc5428ddb12b20d5465791931562037c385842d02062a943c6880b00262ab216bd16b0e4e1a3429e916921aa1ab416b8de70b62467a00dd16b01b2182c334862905c20d3439783e7110a21844ae876f0036500c26384cf0cda23148b842e181b2182c8b5846d145a2b2c56482e114fe2b5c5738ae906b605f42a686e71a610b8629e833b05c111ce8b4818088db379c8d483e681b311cc23680d909962c7226ac58d13b1132e3858fd7242912f6746930281b303648e583d309ae191c7fa40d9a2c6128c0a293d3044a1a5479583d31ed21a74486870b242a08e4395811f067a1a8c44282e9014a207423b87f1054a0acc09280d92142295c52a802f0b7a051c26a8c4089471b846f3447388da3aa41bc8145155d11b6578814507cd0d362c689d907ad0cee16b860285c314f47048d530d1a0d3436b82e1099e0cea235c0a508b23d52185c30b0ba2173451944538ba22aa2222c0ed07b9110e66c871f02621d0221dc71f0a550abe09282ae886b2b7c7548a9888631ac47ba4337868e0cdc8b580ce87af4b3c5c98ea918950eae00b83aa8783145c222417f810a05fa1d9c6931a310ec625b894e81ff010407f43ab817a374a1d3c48f258d0e8e0c988d0870730242e68c0287031a5c94f437b8636108a1b8c7412112180a1b2cd0711590d86152906686bf2a046988ada869f262446942fd8d4e0f8a16bc2050c250b3e1ef903885774efc1598925218509f6432904684cb0bf479b42619e9e1a7212ec2cf1769096e45084f8845f4a1411742558a622502127c3a7057509161fd8c9883eb22940f8c3f90e8906261fd91b082a7144c3a3405da2fa01720a8c8411a19050638d87410d76324c4698413239d04de217882723fd04c635c86b7019d049e1fa934881bf4e5406f40f18e160d6c3b040df8e3a15647ba874506361afc1ca85170b9502ce9f78aa880f7135c16b4023934a108a00dc0c901960fdc4d0400b80360f0400d80230e0601ec059800b0ab20d948a5801b06be1c0c3bc8d1501bd002e00d807b06be1c0c01183b30ef2002c1c1899d1c21037e00d835f0e0603c41d9828122461de40a888d517920e8c06f873b0e420a041d5827d06da465c229834e816703c400d802300f60d7c1d982812246054c5e4800b0e0643d441a90d10e76093c12d83a30ca602cc46c88f3129626fc1078cfa8047006c1e08023003601ec391835f024e0a0489187031822044c6ff4023803601ec391835f024e0a040059305004627541bf407b80362fe416f80f1232e002c03d4127824e0ecc5d183d9001603c4381873d1fea1a5403d4127801644ec00d83b30e3603c42a28382820b) (ReplayFast.packedGroup 6 0x1a441c19019217e37c461e8602872b14546d292bf09e10e3e0ba86028707394429b8a4d0d22115c72d435f8d22185c9d784d709c50d46642866e869b1a2c8f593190c3200ba185c25f0502231c451931d1aa10a0e141892486071c7c9a28f3d05f90ba630b93be85c7185430c931685731a5c157c61710f109a676783271b75096e11c87c88493115422e88a2846b14f48fa421f88923d5207dc0a101f507ee67e8d61058e35a20a8c69902a107d626794028287135c00c814283db146c263900683ab02e43438145013e135c02741d19ed6033a0e5c24310b506fe26b8f35213a500a0d7c1af04d900ee7aa803b0a923cd20dbcf230ee213da0d7c86d002506468ff920d0fb105d666c871f03e90146052845928b5009e00a802700a10456992932f019d03fe047939281e3004407f862501e103fe07881150a7a008c0028313001603fa0a9c04d08bd0456011800501e21a1c59f40f1802205d415f800b02a604542f38023000a19a40c98629032214dc0c0862d25aa16844ef80f113c906468b1800b24064b8c26880a304060642051c0a707b643bc05181c082eb054c005817525a63aa496a41758016008c00281150c52054c1eb916313d9054e0ba801102a6002c0118727078a319c78641758046001403580110046001408a815322c606bc00586870e4e05d20d7c2030bf64b8c26881918e9e26f4158918282eb029c1ed90ef038204349858f0524ba516c99085b1082e1cf20a9c0230e4e0044002811502a601ac00583c51d5616c40ba820305c505d62d8800b078a1c743018f7520aa14fc4b386b92576337c9f880192005055613382272055054e011872700160f1475580230016045429b848f0e4e0f142f380050d0e00440a98c691fea06e40db90c5096e3a9c66b8ead224e4da20a9c1150a6e180a0a0c6f3192104560058011004604540538727078a00140a084d71eaa4b8c0aa815309663aaa0a0c141022a008c002819102e9050601187270282054e1e282688283008c39383c5000a050430e8eab1cbe16ba0a0c0230e4e04541e280050022050411c81528283029c34383ed05663aac23081ec822b03fc1a6872f110a1fc408a814082ab0044011800503221cac0ba939502a90646393870b247612f476641758e56004401191d3245e223c40388850fba25cc7674155911e201c44287dd141e05244b98ecc82a745044868aee8283008c53f888f100e222c3ae8adf15e64a7457541159d52008c54c8023000a2a3c25a817481ff36ec754922e8047002c011403b8d0e033426882350d0e134428984f080470044314802300760eb4030c69507aa3c3c05390ef1952043423590c3261100ee1ea869520ee01144d3803a808b460c10f893480770f5434a80a721de32a40868452804700441ea80232562081c100803b0d1a22fc83b85eb0e8500ee01d801107aa41dc011874507aa1cf42098c68807700ec82a80230c5200441ea82e904024ac4343803b00c2107410387270b5e0f5c3978885109e218408a80cf024e03fc0a0817b02a60924949804502aa064426391712579064622484f31c9e123c2e6838f0e8a42e47d641558fe218a4566835f03c62aa20a9c84f23f2464c5f3414181fe00440118201040e0f5495882e9007618a43438061083a1c9c2d783d70e5e22144278115019e049c593888b0eba070c08f81fb02a6050428d91710d89050643081410eea14020a9caf103c63d9454a4141909e13cc2248d3d2326172490740ff8022008c100820707aa4ac4174803b0c521a1c030841d0e4e16bc1eb815b0e5e22144278115019e049c0da81ab09de13b42738351091a00b421390bd087e39c42e4874703a21a5c66580ff1b7621840f182c125062bc207fcdc31cfa35cc07f8e42822b004434380cd02a60ae408a81ab032203342678154822b045434380cd0572054c3149275028205540c8c4f3089218cc8c982391a222aba0aacfef0e8d05062778350822b14643a340618e4e1d1438e81ca8077004417486870e6e008c103820107fe064c314841312ae268c7b98061035206ac01d8f750a2e06fa01dc7270b5e0f5c6be8d211a5239a473c803b111101860088023040e268c17486871ee6255c209873704020ffc314927502821c741ca8ebd022a16242c6806103a104560aa8115035d01860c88e6b1cf636e47538dd11d5a0bd416080610fd10746949920e832306443408d9e832307440ea8dce82831a1c7b987270c5216bc1eb86ca8147043492e402381460ba4008862900460504343873707ee0cdc20883d50e4e0644273825b24da46dc0d781ca84b71c9c0df81cb8b5e0f5c75541bfa10226244c190ff060506461fb83d5038a32a4086925d061606420a0c41107aa31a439e402381460fdc174801107aa1c9c3148425055e072c39b86870d1a008c04f84ef09da139c4d1814104b6004439386290e5e22141c181bf24da047c78280291df646dc0fd81af0b5e11b435d850088db1c9c2d7872f110a07ec31486270dfa1cfc28043839ee600443938629261243fc014802b1df606bc2d7846d0d7614042d1838288db1c9c2d78f730c52189c37e873f0a02168c2f78c08835f26241814141813e268c98a83d50e4e49d484081af0b5e170c37981410abe1d049d2835189761c9c200818080470f5498a83f70e4e07146548f05021a)) (q (ReplayFast.packedGroup 6 0x25e484825480cb025c00180112276439403280b301da1e2c0bc4065800637641a991cb0bf249f452f400380ca000c872913b014a02cc8b68bd51d52025a052c0a517aa019400190e522762604a36871f1aca44cc48682390bae331c46b40a580ca45b4001d1c32276037c59d87070e56222c3ae8885186e002c89980a50166078c5ea800323223f2a052d1c3001644cc89d80df16761c1c395888b186e01948e58695015a2f540d1890d031a077c18e82390892297c80582f101fe175c26b82b1056606fc0528fdf076a0eac01740ada38644ec06f8b3b0e0e30dc8e5870120123f2c0a68cb3015a444206fc0df238644ec032800b2266053c5ea8ea9121a02cc11c869506020db406f91c3239610942da9436829f1a448a68e5119ea0c2c17140df876e3f2c8e1913b186e472c06f8bd50e021a448a6871f029a053c31c910508ba0924268414f8c2e185452f8cb3167505368a691c3227630dc03291cb063a0c9c0598263277209648058a5f06c22cea06fcfcb0426037c18e91c32276002c8998ea901661a5403291cb029a42042d7821118fe1cf20a6d1c32276002c8998ea90166243411c869500ca0bc4052900b054a175c61b91cb098e135c52f906721362cec4318281110e0a74397807f0b1a388410840dfa38644ec0059133121a08fc61b91cb03462cec1408fbf14be037c263814d0d2e1b1c74192bc829b1c8c0a685b5279616ba0a6c749286e0f7c10885e281bf44ec8e5908102c616bc10887091dbe26d42f18e611c4e4444044850701c60734183888080cb019404bc00b226501960c480b301be2cec03280fd23862f540c6913a80cb0624059806507662f52032c06501be2cec0c480b301da058c386901306aa0e24304878b0b26119c226844b238644ec39591411d7234ec442823f060a018c13787f110f61edc65788f880cb037c59d8189016603b40b1870d20260d5407e8bd50c12479c123823f012e123c8e1913b0e56063444287f110f632bc2a785511016018c0328d3a812f0624059814f012e30dc07e8bd520260d5406f8b3b23ce08fc1238609064603b40b183892396164c233819d12fe25ec0a68449037e297c082801310b22144430887103d90536304870d23f20534426854f0aa21ff43a687a90c9906762c980df1676062405980ed02c630dc07e8bd50c121c348098355239606bc0fc8a5e82c7058c52a414f81be2cec0c480b301fa2f540a78c37034606720fcc1bf089205342a590c28347472c3838cb3137606341de8a5e829f0624059901306aa472c7ef80ed012e037c59d91c30f160d0489d84890b5627dc3838f611d0a3a1c0d1814e833b470c89d418986d6025c1ff82bf07b9000e8e5800324aa02b615c8a5e812f3f2c1db8fcb190e1a5c1f9901307a602cc10e80df1676472c2db809714be135c86186f71b9a4efc1168376812f1c7c1aa83890cd20a9c30784c11cce139c3379153033a0404431886703a6060c7a187d10f463e0440987fb0eee0fbc05682f9012e0b2a06fc3890c821c8c06f8fcb07a602cc8098e4509820fcc52f82a705023e5c1db8e3d210e399c13a8df505fe1eec0e9889081bf1cec8e5829b01664f1c89991c322764ee45ea890d04720a0480980ed0e4607e461682730312037c52f4273a64e4c9440a84a72229062614d80b3238644ec076818904221cba0c4c29b01664ee45ea860b0f1630dc39d91cb110a222c42788610eba18ac22481ed288a1a5c0c483b483f344cc89d890d047e0a041ff86410712472c2db89f70b564594730821304e6389c3db81a3106207e44e2429b87fe0afc129c00b07b908761e883d5226503f6349870100164ee45cc825925e6094c5a78e391c3e1bc422e8f2b23da03f48e18453065e02e419989b881fb362409c8e1f01da4afc5a782bf0c5216c46718ed91c763664032855d22aa14b414d93d91fb2010443f8087043a30e412580fd085e1eca1d9c2591c3e4ee497991ed01da4afc71c86f11b122e640058b4f04a604e42c785ad1e8e366414d93d923e23f646598699063a3b9c2c993fd0766100209bc089026d14b614d91f127b2419c7ec4529800a2e9c5a083e116e9088e111811f1f9e1f6c3ee8fb710021e9c81c4223814e0f6c87781c303d6088a28cc6930e023caa280d1a101e247c2213c1450d2a1bb439c86e90b8a1d043a281e50636045445280a11a72180c07a82ec83f7002c57841598712051c24781fb084e4afc2448da50056056437241fb9bbe26dc49f895f1c4636440b58ce8803f07ec00f44ef881e180a276ce310eb5139e153895b1f9d0ad615a8b4e82d3078c0b444d5a7c63364a2280ce89a3094449341c585ee33020e0c1c5038204344bb41a58e26069469b44cb921a25a2262c023000912f668484be856b089c15a912d261a1aa434186d486bf135c842835e89771a446f9448d848612320f6c6c503da19b2242c96309090b8617080b5867602d2248c24306aa4362246c00b15a50ff605c80b707f908a694282288917078469b42ef85620bba23cc5d50b8911b62458da50bfd11ae389933a88c30c343cc44538e26116c21fc0cb07ad109e245848901764ea2212c5ad1e3216cc3524417867a2dca209cd7b1aee12446bc4293852626fa1ebc56320010aee1aa8dea84c7185c13182ba8147028c90143ad8e3e33646d643838a6e) (ReplayFast.packedGroup 6 0xf6c005814f245e243411c80e0829f010c01d800b000604dc0a7932525fa4cbc0c481790472450457f83f1068a132a0bcd32f25fa4c940bc4189921a08e40bcc9bd1269053e021803b000615645758211027d0536319821f099504fe1aa872f22ca25c47264137800636245f28b7f026e04fc397888f100e25ac5ac811f22ca002c576413f9ca62f9209bc0031b122f9411c800b15da394c6c48e4d06aa2d62090c103023317d42f88196820726d42f9882080ab0f6c57a8b6100aa03861f680e1054a047c4b581c31e72200202ac355014e0f6c11c824d04ae3f1c49287db25fa4cbc7db89bd23060a941e7817b0386015408f871f04460f7c1ed901521ce07ac71a8343063a460c11389250752172426988a281c33f3c3ed8fb706aa0f6c1f68935054a0c741e7834302f607ac80a40b380162bd2056c3e10445019649292e7005d00ee0218a9900762aac3488ab3001629fc547806508ae462455687070e5622143ee8e771f8d01960218ab3153236ec547859b0e5e22143f88065008636ec0018ab3153200ec555800b14fe2a3c1aa859b1c9a08e49bc8aad0e5e222c429888510c21fc4441916500821a4438085b703261c7c04b8ab1229a02b431e845d0492249c10c823704960a943d683c9079e1e6c1f28c3a815b1c1c6dd8a8f0b6e181c30b8837155e040c83391850d32238c15581370c91025e38f916d20c2359408486f7264a4bf404b403b9566002c53f8dbb151e0d5431480ad156200ec55683f1155e02cc3979165110a222c42787f110c21d748c98caf155203840c085210d8a1a5c8ca40e191c62aa46dd8a8f06aa02b401d8aad07e22abc078890d047e091c38f848f139e04842bd880b07be10ac40840b38b1a166c7108d2680772ac4486823f048e000c6dd8a8f06aa3fdc3838609031a222c4418f61106e1124216875d02062aa447288e3101609b4247803b155d02b6078871f000636ec346831320c235945579197155a02640c6854b08924c9497e853103a1019654284b50009010e059814f153202b455691c3150a010c387800b14fe2a3c1f08355096a1fcc3f88f430fd620047a78391080a057c4e74043829e002c53f8065016602b48e18a85155a2ac40018aaf01c22aac8a680a5030e15842e484c7230a218c0ab8f43008503860a78aaf01662a3c0568aad0c1e2a6403291c3150a0f840058a7f06aa2ac434c8deb05560aa404391e7048e08e43898189087e116c05c814d02f245bc7a3839d0232067414e84b7096212e409f831b1dba37a47658e291d160384771413f9b8a3acc7588e7f1d6a3864070c4fd085203842fa813f13a506761c381f282f302cc03280ad0e26062488440ada38619040a7800301662a3c0058a7f06aa019454c85b7150a0f840ce8aab034608fc05681bf098e135c557860b20021a5c95e8deb10c6219c1548f430fd6201c3fb8f4f080a50d42aa81c90f3e1e3c3dc827126b60e343888fd1196d055e8738178815b02cc0a78a9900ca2a14001800b14fe2a3c1f0819d035e05ec1e587f31e863d3c08f81df015a055c0f640ad800602b405941ed811a000c0598187029e2a645478a8507c205ec1e587f11002100c18e8065033a06bc38a8dd5005e09ec926829d096247920efc14f1532000c0598a8f150a0f84005817b07961fc44008403063a061c0468065033a06bc38a86ff0872077ca328b05005d077e0a78a99000602cc5478a8507c205ec1e587f11002100c18e81850e2a313413f845a837f171c05941a3801629fc0d18a8e835f2aac0058a7f151e08e40d1cfe70fc21f6c4218fb7096a3434557419da29a4b7c0524189a72a46a41eb4163830e1584866414fa69e000a0a6c277065d04662458214820b09348ec40df8806499c36440b380064d3c6dd407b926a507c8c140658dfe410c800806500060f6c6dd8a990e7601ec55591c3150a0f84389831320c2479419c86ab080e2abc2d68aad0c16333c29c870f063a0d2c40a8403019e200410d92fc80f7019400183db07b229fc6dd8a990e76470c54283e100f60c7466780ada3ca101c2d6407ba3862a146dd9035047249248c3810921b61bc439994230b59019600183db151d000e03d800320322f52001c07b00063764005913306a6019461b801122761bfc7fa873d14be1a540598243015a3f2c8ba917f1676218c9ea9012815b002c8998003002244ec37f807b0e7a1a5405982431bb2019461b832709d2404a03dc07b17aa002c8998003002244ec389918d1bb211140b187110006004489d87131bb20d4c8e5874520021a5c64881e50b8e171426384d70a96297c3058d93257901ee032914d239602942b091cb00063764005913306a60ecc059873b23d601948a680a500f6439c0b18619186e43342e480ad14be131c082823901be1f8442b918516761c6c30a8e5104fe486a082d18719ea164c59d80130cca461203dc01700ca453439c8c37239605ec08c9013047a041403d8b4e820b2cec52f81051cc902b68e5932f00ca1cec30c8739001644cc61b800321ce43342e48a5f098e02b411c80df0fc2215c8c28b3b0e361854728921b0c6e164c2428289051613748b785ab0da1037e0018fe71bb102b60b18619186e461c67a859309122cec08286bf2839029630c8d5110fd01968e5868d130201945ea916d069a0ce42b0932f08d2)))) (q (q (q (ReplayFast.packedGroup 6 0x25e01d80b50012040458f83270006474c5808045080e040c04b83f123ca2c742d68e511632090c0564103808a002400191d3080e00ec5808355016a040458f8327280e2c648a691e5014a16b40b1918704b62c72080c009000600ec15f91d31602011434683131746001458e8ac9080e2c8438990610e6647942d68ccf202214e49808731052e1aac25e8b190892124205ac009008a2c2204bc0091635024e0228b8080ab01145c140098012024c8e180550e02025c5f58e510c2a02d4171914d25ca029204bd1bb16c2000c01d8045170e01540808239012e2fc45a7896f17dd04065b08045170e00ec7e387e10fba1d74400810117e20c9c92a8c85080504063ed8fb70fc2215c8dd8b6100760afc1898bef0c1e0a9c08c40558076015404991c317ca2d84121823121d902ce022803b048643b442a87e51f8e2d1482e8b5e80ab0154049d1c30165015601d800300aa090c08084db17d61bfc5ad83551f8e3b143f084490f9e024c93e8be681273fd47aa80930366127464b41018202470c5b0410180760d5493e91c323760fc45f74055a3862f92004c0550206465c001803b026e00247548bdf2632025c11c8251070a040439788850fba3f1c5ad410380aa00ec15f813706260024754800b008a1c1c39588850fba1fc409f8b7f16b23f1c0818c8509d904fe383872b111e201c4458853110a21843ee805500760afc09b8003062616dc3468009008a025c11c8fc706de2d145ae86e3027e1a5c337864b0cda0644324413fa3623d7c36a41378d1a00ec0048ea9057e46d48f58e0f0606483c7d680b509b61c1c307872b110a1fc4430811986a240e205ac6ab2439015601d80091d521c9c05a872b0e5e1c1c0808055236a136c728926882031c9c10840558e4e015494840b5807600247548045110a222c3ee87f10eba02d409b85b7020204fc5a282a7023104062db800300760afc334872703262d7c5f183551f8e3f3c153919d079208e40bd81d302020f7c8c3927521ce060c22785ab0f3e1ee43d291b11e0e5064720413f80761c7c2644137808a00ec15f8ecf236a13641348cb324aa50ac26d40b580761c7c02280b51d9e132426c40b5910a1fc401d80090e3e16dc05a811909922d7c5f690a109ae05ec2e3411991161d7444287f10fba01140018193168a2e147e790a12072074c08081830f461fec1f7830705f21b1a05ac03b057e222c3ae888510c21f747548045054a046405a8b4516fe3f1c3488239058233d43638697055e0ab208ccbe305d22fb205ac4c900750026005871f00760afc917806d00122bc4189939515e60524264872e80131c9c005803b245e01b438f800915e60c9c6598aef099202d4397400980160464442888f10c2002208cc00b068a1cba004c7f7100e000c01d922f15ae0a9c2db806d032604641ef8403080a0f241e6831f03921b8c1ae866f0ce2141c1928008823300ec56b82a70fda46c41c08aee816b01540a4406d808a2b7a030cde30659011608c8003008a00ec0308ddd016a46440118b5916322f8438582a722be1fc4430806c8233000c022806107aa377405a81190dda410c09b9191004504de01d8b5917c22f8c153906717bd04660308045007646440118b5916322cdc5f0835b0e560a9c44287f110c20f3c0bd85c9098e19c43078bde820700ec383872b110a21848ab803b17c2458457840e180162b22030c06101660f0c1dc80e100060e94318806100162bc45798ac906b6040c070803b054e0f243fa885700c248948ba8aee8207000c1ea83df0842107c38989a681c305e4030c0031bba01845f2800300762d643188be1054e1c4c07082cf0e890386001803b16b20e945f186310fea215c5f082a7244a45d45ef406180060f54030903300762d8407089a917dd0386022803b057e01841b584d70286055400183d50076090c62c873c815b0b248ad87cc80c300ec12187190d0e2d8486b8bee808b00ec15f800b245e0114343868d0d22483c7d684d9236a090c03091bb22ea054426d40619d5200ea022c00b245e00ec0228061237602b426d93791d5246d2056c00b245e01848dd8003007645846ee91b480c3000c1ea9032808b000c1ea8045206646ea022c239001648bc022890d236901166ee8002807703840818003007602b4022869500c240248a8820704021bac0988878815b00ec0018103082e02b48dd80232369011608186950076000c80491510dda1ba499792fd066a0112081c0ad0076000c55980e10046377455540e1a32200ea056c719007501562c68e2124d1010e0e182a51e4100ee021803b000603845c380551642002c57a80ad16c1015602180e10076002c4ce8b872376000c053805481c30384021803b026e000c053800b020604fc495890d023248b209fc003125624341a24103826e000c053814f020608e4486834502331cbc780814c820704dc0a78003126a0c740818b8506ae1cbc4da88850a36213c90192e30892135c8c98b828207000c49a831d0232040c5798d59000604fc5af414f80063b3c91784d9121a2ebc09040e180862f745be8043007604dc070814e82f3002c56b414f9272383c00180a707b618940058b5f15b6243411c8935063a053c4de8185194240540e18cff03d6047c425414f9c1e000c8d484cf19fe3a8c97140e1808600ec09b8003014e) (ReplayFast.packedGroup 6 0x3dc07780e9078a1264247850119fa35ec6b58d71192a35046bf8d79010613fc17a81d90ae6001a02ec0a907fa07840548fe903c2050405487410de617148798115019a0c5c107814b035a05bc054900100160f1415085fd2002002c05483c51eea1d0437985c502ba170c28a83b100b905be3a086f30b8a06b43748474828344a409341158e821bcc08a412781ea1d143a386f3061e170c28b8000822f02a408b85c70b8607740a04117822e02a43a387410de617140f0812701de083c0d69018824f02a408b874703c21d0437985c52002002c1e290f307c600145f58f7502ba042409385fb034205bc6c489d713e627a450a896f142d052e0d581a6824f045c80085fd1eea14546cb80c2822f04246838517024e1d3c0a286be8003341c00088e1022e1712093c0fd02321bcc2e2800b015240640d683dc8153341c8c881bf0392074c10582051186049c106891b2806033c69b87450e8e131c68e86b9061e0c5400586f30b8a41fc2ea8029002e02a40a585fd0b6242fc2c6826703be4ca4223829883bf10642809077003e2acc0118ac31e3e30e4560414b8392074c10582052806341c4618747041a033c3a286f30b8a175400b907f0dd20c3c68e8d372322246c0a185fb0a6e137c2f68ce300fe052a0e9c95d0c0618040e491911a0e1dbc4d18d370a6e030a0e8d38d1c45072669f80cb041607d20dfcd0705c206fa0e1ce231c3a125465c41bf884e40220dbcb0d180905e60bc8a8c83670cb44ee41afa3ca16a400141a39f22000a0cec1090005065e389856a83233c44892863e8313326c2b98c8a8307339c31c4109a18e354c34590970bf61b6c084818305a21b4c005834917f645b41ee82030e95061e245820e8213042434590db0bf61b6c3808d1b08d6470c084c53d23aa06240c380f503061a2c31c924705b61bdc08481e10682083c23881ad0b8a1ab411a41898692061e0c381891c3e437478882a2831310648b641878d161b540c18187000a354c1d641878d5a1abc0c1868b0e02061c0dc874f1b123c1c68988f2830f368410781e102131d143788108830714f43458b3e82f3123459e41638a7a000a093c20d040a049c9f180ce82af47c46f74151808e4d340de414f808e07020a6c53f1ed5010e1ed80a700860fb2012c70707d2192a00ac025011e005404882670d1219fa0a4c0dd21ee00dc7c94143a61649942e2413f82321d3a09bc1f1192104663a0810386361d12080c5af042231fa070d0271b5d031605c830f0aa5025e287843d09c244f429b84df036d025629b800281271a440c04079858e09f2036cd5917e10156085800b12ed01160058138807f017c0e784ff28a21da403c403b8a4e00fa004cc330e79000e0498045016a002404b806d0076015402282a71b360254348831d06b6000c36a86971072183c8a486ab15dd01b6022806c812b01140498095016b002c579409580161a3404b8009007601541538d9b063a31ec3fa8857008a2bb4902928280ab0114049809500062fb45d18af0808b025c04980090712011404a80050076000c05a8055018a483c5f68bef17c2090c20391e50b5a13a418e8cce818b015405a8097012600ec04a8009071201140028c7b0fe63d0c7f98be317ca465c87280c517bd015605a8009012e024c1c48045012a001401d8b8500aa2e1c5bf82a721ca090c7f987e10f9e215c1648c8d250502d604b809300120e240228095000a00ec00180b509b22e145f88bed23ca31ec20387f31e863f1c73b85ac816b00241c48045012a00140708ecf016a2e1a070d16d012e00ec04a8009232e038405a920f018a136a05ac0090712011405a800281c3025c0048389008a0254002803b17de2fac062c35b054e183c6cd8c8d1071025e0498003012a00241c48045000a383c5af8b61012e2d6405ac713080e479483087310b59025e0048003007602540498b5f0d1a0e24022800516c240cc1ec8ad706a649f45ae4093812605e40228003012a024c0048389000a2d8470786c106a6025c8a680b506de08e48c3887f030e055a05ac0090076011404a8093168a0c9c1c4800516c21f843ee875d1002100c1ef879901671a5c92a409780120d4c01d809501262d7493e8b58812701140048389012a00140598b8706b600ec02a82a70126495c1e44093807602540598055054e011400480970fe61fd47a188571fe63f1c9128b7f04724de404940b3812e00ec15f809500120e240228005064e0f842748d9b080647ec11c82a71f5a20045f0918717de1fc4a1a817b02ad025e04b806d801601b204bc009012a00ec1938d9b054e07ea04ac03b057e1a1c001809509ae025c30b84e306be115c81d82af11de1a8204bc09507e21a1c00480450076000c05a80b306b6025c0498b7f280e452403640b3812a0fc401d82bf00060c4c343800907122d6c5ac80f116c202cc8a48ad6816b00ec15f8003012a0c4c3438009008a2d7c5c28be3096a1fcc7a18ff322922bca04ac6870012011401d80031d9e383c1f08095236a4524917824323f613a426c831d0189025600480451d9e383c1f0803b057e02d417e84d904d2100c400800b0fba48bc04a8fc6816b383c0228ecf001200ec15f82a51b360c9c15a84d8812f0c9c1f08f590969002600480e1001204048e980450006025c590800501e2058c58c914d0149)) (q (ReplayFast.packedGroup 6 0x1e0a00ec7110265005e77580c724a9001e5868ee9261d000602d800b0002324c1ef8ef90b1a01ac0548d07006600141c781eb174a001c0978ade800f341c00080a900d600cc00284d5071e03bc66c93e3232a1af43fc83890062001c6498ef919fa005c2e290e70b62123c00e8f73050201ea00eccd900024f8c8ca86bd1a0e0e3c3fc8ef90e360144a2d89252126493200bc0330152000403580051df2163439788850fba213c64983df0016016c683838f03d62e9466c93e3232a1af43fc84d5003a500c0ba858100621c6c2e0818b210e34e487c8029002e007c34a842705da0b9c27c86fd0742111411c84490c0e20b41ba862f15ed007e133801f153100ce02d8031000e002c00091950d7a01ac64993e30152341c02285c503ca033c452801d0c061fe48f8803308f20f747b98029002e4064133801f156500ce022800100d6465435e8d07192617140f288a527c6180c3fc869509f2016c003800b23e202a406780ef003a03442c080310e3619042f38479210e324469c8427002e43e417683a10ca240f4222848f178e01740198d8f1a8635b46b184ff03b23322019c4fd031200cc073405d9b1636546a24045800e000477c855900ba018c2d885610ab2000438d80a91a0e14dc02886031f1a3334022406380b6001c00580a90002324c1ef806b07ba40648f88af515662d84031824317c9018e1aa83730fb63edc9878bee80bb156437b805b000e002c0008ef9232a1af464993e3232e02a468391f1078a16c466c838f02ea0e6c0f587f9262212a49db8ab300ba290c5288a79145e0c9c1a1405d80023be46838007001602a41e2817519b24f8c8ca86bd071e1fe403585590b62324c1cd86f7262212a49db84d5003a01f414e8f3300b6055c2b0818b23e200c40cf84151a95016e01880010e36341c4f880a900b605d4270896480b7000468389f1232a1af402d8c928063002c09c8031000e000477c80a9080e49fc4f8405b80ca171a018c001232a1af46838cd9114a00c2022c283117500c6005800113e204e2003d1c3000202a48ca8d07000e1c6c64989151f19001e00091950d7a001c68388a50c05007607a80f90c05001e00086ff232a324c38d80a91a0e122c30181e50b8a171c37b86fb09c2137496280070d9e0b747868bf905a6041409c892722de0a5c02d400780023be42d4848b0c061bfc64981e50b8e4b1427085c5016e01ac054801d02a2001a00ec0011df216a42458603192607942e384dd09be46240c086ff258a13842e2856100d6025c0f381c70152179c2db801d008a064c9a793e11ee604ec44980311a26017441e879d0ee6026c6858cb51a0901762e985df0bc2424423281d105ca377a022c0a900023be4649806b0b5207942e285c70916180c27086ff258a011400ed1e1000f45bc675800b05120c4402e40018002431c00380010c0603a41eb8d0726a234dc45281e5107d001e0008d07071e02a4005801d00c6000430186011a0e0f14003831911ea0a1400c802901861cd425984b90c7636ac3678d810a0206149e64007801602a41e2801d0002180c07480630c02341c07b80c90186150c25989ed0d7e050c82781150e7e36040038500822b07a40c285011b0103de00e80010c06341c474800b01520f1400086030c0239b4061401d8002180c07480a91a0e40048388f750e821d1c00586f30b86171428a81e5078a00742f28beb09ae001200ec01d062e23c40798cde81d3143c0fe406380c605140008603218e14bc29b83d70c02341c0ba80c280c7000430180630de61ba42e281b108e9035e61080b198ee125463840638002180c08c87451a0e018c032c1e51149018e00081190b8e431c26b8370800f000408c833b06e100066838001000e06a42e285c70de6156c09f4007808a0006003800107d617eca2390710e3e33640f58d0700c604fc1b285170d6e171c2e181ab0dda0194786895680f735bc6b380e11939019627985c702f60fac84085b10b86002ca2383df0b1a41c40548d0700ca01ec78340658abe11640328279237208e40588fbb16c22e945a240b195ea2e9456f4063801600041f585fb288e41c466c80a9041e500c07a80ef01d2018c05886770ce63e5439e86ed0e0211e4014801704ce36c2058cbad0331018e66c8d07128207540cc405d85ce0f72003d1c3000302a423580a90002001c0f0805d0e821bcc37485c507fa083c0d6904280bb001c0f0800b0152000468386ad063622fc40b80ef0db1001e00081271759000608b80a91a0e017469b87450e8e415437986970b861714263815d03ba001c0988d1d0002018c28d800517d643c40028b1d16862ce433d40639a6e00ee00583c4800334dc05487470e8a1bcc2e281dd1a0e04c400285c31a3a41540ae8515098e1a5c00581410002060401d83c521e100ee5f58b1d16862cac00986650c1900063a387450de6170c28b800105e602a42e281dd1a0e04c40028d1d20aa057426386971a6e002c2f385b7091e083c0a583c50326035c0318d2b1d4a3a7474885d909fa14a459e803b21c1018e725806301ae179c07b8dcb1a02371c27f808303b602c207bce4b00c6035c82a85e701ee3a645258d2509fe00ec58e90e1167903de0ec85090ae626b42ee400780ba41543a286f30b8a05743a385c310d6145469b800b022e050405480d10412) (ReplayFast.packedGroup 6 0x9ac5c140838e5e020c0548fbf0e561cbc041870719a1020e0018cd9026603b448e872f0b1a020c0d041338e5e1634001813311ce2762099d05507be1cac0998929123a1cbc2c689d90bfa27044a9413380061cbc2c6909682373f9c5804097857e025c113871f049d025e11c809710e20f8c34b925520761ae438f85170c2e1a14793870104a2097c8c886370bd20d9c08786fd124e046c2728003078e1d3c0de40979e86221c04b836e81ab000c7ba869720aa0f7c0998b87027e1a9c06a413f970e002c57a82bf027e2f9408480d581aa2fc209fcbef0c162d8420a82ba8267267400184a300162bd4001891d16420d4c7ba869720aa0f7c5b082bf133a2fbc20a8deb0c1e2fac4c48de68097012c89a413180961e42095c04b0ad9049e02587d281b3012c3a640ad8096207a035c04b10f90076389801d00d6000a042d353250a0af2035d0610a7a354c5d680d1121101a64749000808707bc532401d97a2002c574806912f2010c00d800303362eec4fd8597003a01ac224934f14ae04e45aa83a303de1f7c7e783e10fc62c543af83bb02ea480200ec04b00162ba400189fb12f2066c5dd80430036213442a884f251e1f9c3fe87e510de0cac1918085179e1a6c00991c3162a0d4c7f38711028e007411f8570810b2ba44d78a5716aa0e8c7e7406ba3f2464c5e6806b179d010e0058ae900862a9a034cb7b0c520ee40424043864e078c0b4880124c5006e0218bd10d1a010c00d819d030206bc4d992510006150c095890106fd006e5d58bd1003611cc86f8bd100363674239401b801602b40c08bd10d1a14e406c8af9232e006c57d871f1fee22142958af100d20e4a06ccbcb1d521e2c55340ad801602b457e8b67176a394460087070e5622143ee8fc70472045c00140ad8d2202b48ef853902e2494406c8e6e815b04245dc4043815a03f402141178e022d3c25d86f90de229349388740808702b408b81190006002c9788bcb0e5622143f887dd121a08e45aa8fcf023e010c4684123817202ec04e4117822e2f4a056c123015904869b38004815b045c08c8bab024e048455d8bff16d22e541218355064e13a405691e7166230147df8bea824f045c08c8bab02422a9c7548bca8243461c11c812115762da45ca8327015a4d9c6024121847204840938a90824304c49b38b49064e001438f812110ee3d6a098c239024f3f1c3f2888f0e564bc400141238232045c5d581271bba2f4c09391870472464409887e5111e048c978872a82633f1c1968b02824f2f2c093802316620d4c55d82431fe6479c3f087db17d6215c7db871b05be30140038b68824f321c34b812715762da412183551f8e479c3f08beb10ae39140db41279d522a9a08cc00b15d1045e0d78baa81c7012c19392211de2227ca1685e301c6147c18440e781ce0b141638c5c81cf31541618c56816b1ce42119020810f49b409c402b895a15f4043802b11520e62044c89506fa40c2043c4ad0afa4862042cbcb00461c645e9408380164ac44ec40818a8e1a3c05080e68097045c093888501021cac383898b1f7e012a040c1170102243c09388851d0102060938885022e3a040258117010a021c00588f71c0208e40788b4f1245012e025898f213e218c44380828097012c4c58083110a21843f8800b0112021c098860f0ce1012e04188850fe2002c08c811700960ffc0028089010e020487c921d26f2097c1288da71ce608ac6dc40818466045c02583ff000a0d9c0408089010e02d41cb93791aa2304c21e8e72816b021c73540838006045c39780a90b1a02044ec404b822e012c39581170e0e262c025895101061cbc05a8e45015102d648e89508107045c38589168097254444287f10096020c05a800b0fe2046408b80230fe2218484f901f0261049e00587f1126232bc47e40b5928e32bc05a40838106002c44287f1195e06745794083833a251a025c8850fe2254408b81330046012c28c81268097045c01188850fe2021409f804b124623ac698893c80972184043922513161a44728804b1fca1f743e5808302822372041c083010e0b3209fc885027e002c3f8813082833f9c46d413f827e002c47e413f822e008c44287f1195e04fc03d8936827f173c34389850e023c244674133a3222542098caf1195e250a093c00b023332ec48241179336000c08b800b11fa3e444a888b312ea24c465787f30fd650948e18916822f000c4cd8119022e4d3c47241178006266c87585a9009623f408b88b2823343ac2d4804b11fa22cc08c8117919e049408b8930823343ac2d4804b11fa0f5481986872032263c4c28083010e322208bd0cb195d04560058ade820b1a347e440f7840238ca029c45f00a62112074c8170e8902a600180010152000c2c687271726353c67140a9a59a002c07480f70b321c243958885109e02a496740f795ce3aa455240e9898a1c7c001800b01d2163478680f7089244743848ae700ee37b207bc695264e2a82074c07b027a01ec2cc881c81cf38ac27a40d18882180a063c8bf019e1d0c18686d681870c3c23040ab87b602aa054cd0d0016090c4ee409ba4a636346b280ce812f1b7c395407d8e16221c395407b8002000a032c9cf0dfe3c34031c0011039017607e818080b7051c6a340518e16492a022c68905dd00ce000899880631acc9da401f891e))) (q (q (ReplayFast.packedGroup 6 0x13c21b807307be1d12039c72700e607ac23d840525ad01ce29f8605078e100c18e80fb096e054a029c0610d12004c66c86e120aa03b41fc9163203227b422188a50142180c27c804f102e10dc029406181fa0204006802300263364030869500f601cc09b8d2f0d7e1d02040c0130d2a05d403dd209004d01ce9f194450d2a336400084d5114a02847d9804e80c3354c0098d65001a418421d8cd90002020406740138022000407e8ca2800b008c002400d8006000400587130e3e1c6c38e870500c2042403d800d17d64bfc57a8bc716422fc41a9807317de183c43d885900260e0c5db4073800601840848713001a2fc403d8ab300162bd438f8b210de21ba434280731e1200941938b61234e13a2039c713001a01cc00140178e56221444587cb0fba1d7400b400d801601ec011800300c2042438f8121000a00042f3871b0e3a1c14395888511161f2c3ee875d012e064c00b8239022e003200bc0171f8e046a006c72b111e201c44287f10cd218a411c93af089202940068b1f156237245af400d8e56223c40388831e8a222c3ae88850fba01044898b0116262b2458a8a8516223f3c2ca84670a9a038c00681610af1010639588830fce22143ee80a714fe4b2c5478f4f1e924d6c0208264814f1cac447880711063d14445875d110a1fc46e4889f1de2065456b8b5516a62d442928ddb04821534233812d0af1029658d8b5b1b922ab204bc06100464064005807b07b9005e53f801715e501ee07e806080e700041bf40618006000438986e900c201cc786837e80e71c4c38d806117d6000c0008bd30e3e2c8438e8bc700162bd45f28609227e1f6c7fc40618e3e1c740788b930e3e008c078800b15da2c6409087050e5a3e9c6ed8885111e1fc44038b59221a0f846e48a5b04462aaa017c22f065d008e017802322d6000c80c8de720aa103c69f402f8046464403086f90dee45ac03d802f1bba002c112847702720474052406180461a4491c802f000645ac39385b1154100be01180030e3e1c74378807b0016377480c916b00c20814106841b0832063c0ad910508aa117422b813900fe065c98d802f00e6094413b829880e7081445285fc80c3008c34886f10c6e008c0018457032e1802011c0030046082c41d83d500c202dc06583f701ee180c3b788d30e8e422c3748ff480c3008c030874710760fd4143406184160f54030836280a746b40294061861e0dea011d19100f6008c65140459aea4012018c69520650096005809702662b7c0018025168a018406c8b87010622143ee812f1f9d00960a28b8500c203645c3808311161d7444287dd012e0094224807304720542012c097014e0f6c03080d9170e020c44287f1109e00945c089530c66464c11c8b8307da011401882a50e9e2d145d490a0812f01848e1809716fe2a645c38ea90229025e03080d9170e020c44287dd004a2e045a2800b02964de2012c061017605145c28141153200940058adf0d2e03945bf869917060f8c30b80610e3e1c044a98097275e0abc12486fd1eea4a1412740bba3862e1a012c0d9170e1c1c0a28b8500c203645c3808311161d74362851b12a600943078b830006000422183c7017202ec48040d9a3860182012c00b15be03945bf8061071205145c2894d12a6020c0129111110a222c17b87dd10a61d7432486c50a36050454c822104de1edc0ab823904820b048c3906716ee2e0c23180d900060d642218603041229120abc061010622143ee800b15be05467e38b4482830394099c0fd16fd03960308389028a2e14304800b15be04cc5c3808322823aa4445875d0282009436386c501ca071417b8f2c8283002c56f806102662e1c04188830e0e182434b8b4526c6000c0008f751f1d04ce0058adf168a0d54a038a99000600049a783c680c301845228121170e000c0998b4500161c4c000822515be2dec0be8141027204bc6a64061961204cc5bf8121170e2d141ad80611702002c9a78adf280e2a62099c121170e03f4099414ba8922b7a090c0f116fe03f408a80050e4e03c45bf8145161204845bb8b8500c22e041968239275e112454c870f0e5622143ee8f4f0c2e220c7a287cb029626ec888851f0d2e1a7c1f188791eea0a945bd8b79074e3e3c1658467001a14742bc85db20f9052e00280f116fe0514584812116ee2e140308b81065a08e49d78a9904761c3c39588850fba3d3c020835311161d743f88883129a0c8419482c70582052c28f800300022dec5a283cf0b7605fc30893628297185c343847f0d8a1a5c66283e309ca13747768d170c8a34ca030c151170e052c08a8151170e018458441518006054438a81410e6505469dc8133834604cc584412182422e1c0a88003255a1bc488b4121824205460d78b87029703c45bf414580063f340848b7f1532002c56f8145170e465c5c0860923862c247c88ff316f21f6c89f800116f50516005843516fd04ce389838908ee27ac5bc814700162b7c1a98a9902861f6c7f98fe716fe08e45a78713026613046df41438fce495c7a64141828227ac38989530002066c5bc8f8f07762c2423b81470e22002c56f83bb16120d4c5bf814304864d3c54c41439f4a36d45c084c310922e0a0a0c00b15be04e409780031f220eec5bc89eb0e262c2423b81471a9104fe83080cf117e1b5418687428267) (ReplayFast.packedGroup 6 0x14c17d850d00d63112020c02b1842041c00a80171b62144c008801718ca316414e804f016213ac02080791855013e32c8ccb005a121a015cc21009e00ac320801700ae017424784ad096631dc6388c650852037432a87650ea611bc2848c8080bb013c0158015002e1bfc151829d050201742fd85b480bb005c05a4057802a3162029c6ff274d013e00a8c591842013c63b803718fe005c6328c6b01ba0be464081db00a5007e00880170e721bfc39b84a1093631b463084eb05e230a4163801e809f00ac6108c7f004e11f429b804e804f144439c873700224dbc9d880270aca015c01dc077001100ae00a8017000630846328c5918d6320406e82f9006e076c29b8011005631fc029936f1e2631da015c537002e3194610801518b20be439b85fb18a200ac1ca90e30afa31e4622850500d500ae6288c21002a316401b8c77005600ea029c49b0a1204aa022c017053900ee0e6801718ca0be406e8c77016201d4095876d0a16140c3ab8c8318f2225c4358c5e8057308401b801718ca0be462881cd0056140c26e8c788057308400b8c6501ba010409840158dd21d14634802b05121ba43758059004e198c00286ff17d64bd438187010076005426e873702aa19fc61082d91856316c00b8c6505ee31dc63c8503122a320462881cf0082034a01dcc6900560a2437486eb00b2009c33186ff000a2fac97a851302061afa015c0950022035c634801118424dbc63f82390dd20a243a08c5b002e319437f8703005631142da85fb18a2059443481b3140d009e38084a71fa5005e01380170dfe338c2d88c7e804f31a4013808f0e6e1bac048867f0e72022c24787010dfe0a3414b829118b6308462f8c2b18b20c0414982c501c223b41c484c4804f00ec634829700a6005c39c87370e063144610802702d6311400481130089014e37f8012808b042c043403b98d21bfc146841d0076014c07a86e90dde4fd4701804503c20eba029c28d00a6080c20e80f50dd21cdc09f80e90e8a14cc839855b25c5014e37f841d007603d437486ef20a641141d7404f8dfe0402020c7390e6e1c0c6108c5102d6059400490171889009e0b282971841005e00b804f0dd61ba40298027066e013c0138347017a1ba41a74027804e1bfc020402799b2013c37586e9004e02fc06680c4804f013c37586e90e721c0c01380f50502083c95880cf00a7120c3314027809e0a0444c80270c06000a013c7010e6e009c37586e925b5013e02780050e021ce437f87370e0631a4208841d18d6314419e83b700a60a3414b817918b63084503838b02d63114004810b2616021a027c04f00ba1bfc001905513da3dd46348041052e0fec474805080bb1bac39b808f012202fc060867f18be31e435f8c830cd62642027c04f052e31a2027c005002e0d241a5804f00a608e414f809b2041014e62c829118d1014663e8c2100221674811849f18e1013e1a087010dfe1c0c9c2890b18b1005e1468c6880270014503401180221c6402e801123862a8c0058b11002206045a881a5033a2ed40098add064e0f846cd937f08060a94578880507c61d74059401380222d4406c8011030206745da83270dfe024c8b789f50e264dfc5d9832723d6185c5a7904f10364ddc27182390bd23f1c08787dd08664a22008cbb7000b000c011800d00160044009801707b64ac4002804f00a2014c03983df07f20182039c00d0e8901861b881eb174a0092029ccd9000251149f1809c80a316344ec80a8809f33640008123088500160118011002e1c9c00280ab008300ec63440178082005c82a83df009e00142188023001a048491d90af0e562214441805309921f743f38a85139e3d3c0af80508083005c82a83df009e004c011800b12522bcc0908b1f132e0d4c4f68f6104ba28146db90ae802f01040098023001624a4027800502422d7c0308b1f156201f43f988031b92005a020c07300c218a402780230242002c0028669002600440c980010bce00343958017110a220c264809704721fc43f38a85022e0104a044073809e1c243858b1280c3013c0098023001a002c09080610e1201cc5558f5b17c501ce02780f080c32a945738ea9177d013e0098001009e01840398691013e2ac45e88083110a1fc43ee8b5f17da0d547e3919d047216ec67a809917d1027e04180010046027c5538023010601840398097013e0d54445875d0022239c55780a505d62ab2052c083110a218404c85b92309027e00684c90049025e0068a8f09922d12039c04f00221c9c66c8f27088602e429f809f00e617f485f85b08103229448086030a2e06e427a40739e4e1b844a4404f8106004c011800d00c2013c0128be309922aaa030c0830026008c0058af300a7003400581770049013e009802301062214447880711161d744418011000200340f18a8f004a2ac455388e7009e2abc305805320aa0f7c1fc82eb080a07ac1b84053954a47343849362809f239c00884430d0e05342248fbf031a2ab2009c00d00264184002904b00a5004e6a98cd9001a22b4008c0230026002c00883dd203100460008ca3002600440418885001600041f381e306f100460088001009e328a029c6870d4e14f408280d10696031a027d0190046094c009c0fd0002004c011806100a6458c221853f01420034041888f100e1a2427c8cd90172)) (q (ReplayFast.packedGroup 6 0x4e4017c21700c9003e000800e8013002401740418012020201fc009010900f60048cf08077002411440378012121201ac009081500b60048f0880570024804402980121032013c0092085008e00493da8043002454b401d80123c3200dc009021d005e004873c802b0024807401380121bf2007c013001e036438c8012801f002c5748015154e003c0094015802a004c010819d17a2005c00d832700064abc00e937f16a9007624780130d221864581921f12de2cba007d34f001d00560048013003a003c00a802317fa02ac55c4023802a2f3c5948aa6802b0054010c013003a2f2a00ac009057e005400980170e260ffc0ce89b117a20c9c0d28bcf0c2e1a14010933b23d645bc5a78183052204d40878110802b004c01189d1003a005c50589e1033a2f441938027002a08e427489e4804f27449bf89e48047004c007801d1b12282a010c00300260dac1ff800f00421c4c99d8603029e03cc39d81908043004c2d48d4e802f470c009c00517a5003e40e801b00160f9c007837f14ae000c2f388770b424ccc5aa400f80063e44009801714ca165c0078003091e00842368a6908ce3a6c0ac94388043004ca0a4017801604e408c81250026000c007802503de3e445dd85971afa356c1dd89b700b62c52009c0030b4a005c01081190026008c0f791c314660d4c7a781430fb5008e00783c68043003c0218b88802f000c2d2813d001e002c00185a50272046400980170b1a0eec010879502e6051c34e402180261f741304017891e355c4d58fe3002e325478d8f2503ee104a00bc48f00de44c49d88c16802b282c5a78a0c8027049452b400f80461c641bf40098dda1cdc39c86e9001e00842c68013002e12bc0048013001e005c00a84af004d005e00a8c83002a005c39b86d700421bfc014803500d900a6010858d005a00ac38181390e6e00a4302402d802a005c37f87370dae008401685650902320c01acc650d8631f2016c0210e721cdc01d402b801e004c25580210b1a1ba439c87370dda00ac004c5650b0e01dc02a80088057003c00980150956009e8d580210dfe232c97a828f18d1004e00780131e2231a400780132716004401080150dd61ba439c873718e20024249807718ee15940158da4802731a400a800f0dd61ba4013801300570a3c32f40278022008463b849718f900860138c7f001e31a414a800f096212dc24780151906003c63b8c7118b20a3c0108c5a804f005437f8c7f1eea16c200fc00517d5004e009873721c613c200ac00f18d20a54016800f002a005c39b84b90db612dc2588c69000a1bac37486ff1efa007c559802710d613c200fc02d001e005425c801f0dfe12dc0028703240647c200ac01f005a003c37f8c7f00ee159400a84af0bfa084200ac015003f007c63f8003001e00b425c84b70e6e00ac38181390c0600a60da84f8803f163400780170e721bfc39b8703006a0bc40158139038200a4108889d0406007c46685fc8053003c39c870312ee00a409c92b11e0a01242c686e902d900d637f8005140e003c39c87370e060024033805518a2059c622402d806a001400787390dfe1c0c0a791f1005a00aa01ac00518d2003c00b87390dfe1cdc077829500fe011c00c804d05e22acc00f8315056e19dc27b402b8e6e1ce40044015990231fc63b856700ed004e007870126a9003e0078163001e005c3ac400f9842003c00a86ff18a205ac0094015801e010400b80151842155c01e802b0e021c0c01b8035186204e40518088806b1c0439c87370e063144004813911260224983810b05b2311462f8165007e3202007c01518fa00ac0208017002a30842ab803d001e00d2022c005156500d639c87370e06316c02287651b5e01d4615803500ce0022022c2f700be320427f804b1f1602b46358c4903b212946224041802e003c150403d9842005463e85f7006f003c022402d8e0604e2007c01518fa013c00782bf197a009e00b8c6518b20b0462f400f805a013c00b80151842155c007802707fe0edc7768c6518b2317c01b82f502521f5c3b480750f6a123c2ce896d18e1009e016804f002e308400780271dda36c41cf8017002a155c02f8c6518b231ac622803705f2075c0938c8310d6014463c848f09f604aa013c04f002e00546108557001e319462c8c5f004e123c2ce805121c6320c7d58c78804f005c007804f1842316400a85570dd219543b287bf004e36c43a24027802e1ba46328c5918be43dc013866919060c64497845a805b013c00b82a2801f308400b8015001e00ac32087390e6e31f401e8c830cb231dc2ce804118d20a24016403d8dd61ba434b803d0cb9003e01580151842003c32c8c7d190600f601e8c59009f0a24634403d8d860bec013848f093e31c4599803d1855009e01b87030d862bcc17d87010662090c5f1400f802e0054610855704f600ac32087010e0631f463b91ab0b3a010427e86970892237c0078c59006e02bc3b287670ea61ebc5418c7909ca009c62f8d130292438412540418b3a12fc008402d85e231642728037015e31e47b88ff08057005c63240278cee148a00fc01701ce309c61182c1184900560018537002a00ac6108c5918fe009c00f402b984200440158015002e01046d8829d27e200b44779063016101060208c811842041c00a801718ca316462891ab1906) (ReplayFast.packedGroup 5 0x18009001600640008005003a00a400d4005800600440078001003a005c02285650046003400a8005005e001c00f82df0025005600e8045004e00540128327004200343488741005600b4020851b01a100be1aa81ca805b1d043a2869707be037a014c02f0089004616b8001078600b416a8ed3002200a2016c3c3001600b409c8d80805b0024000811f005a264c989402b819204da000c003000200aa003c2431f8e1f843ed88571f6e0d5400340278006009c29e8d530d1a1334000800d20c2034411a80c701d62eb2002c00517c900be00280d4805700141bf4023800a4a92010c0051339006e0028bc68033001457a4017800a2d8200ac00517e1004e0028bee8023082c41d8ed305aa2514301830d11490026389918d23861c4c7c691c3002a000400891e50b4a002c7828f1d0b5240dc80085130e261d14004802100261be400b802309ba18d49bd903b07ad005e00581390bf6006408683c11276005c0dd84f68033002c09c803324d638941e084f68027006c009813b00320da200ac01123ca169496180090e261d148008015033a465c353916f007a225402540118016479401887132002144c01581930e8a0f7c9a885fb0b5200442d285e70a7e00bc04584eb008e13840ba88a52036071c4f28037001627740e1803501b607fc3d5876b104a01c4a2980391b0a4e7c6c185bf1b0d00d684889f880631c4c8f2900100564d443a285fb0b5214fc017808b008e406c10b402f837a478404688a48057002438991e50e8a400400a85fb0b4a00048b78829005600bc0318111006246342048327078d00c680087130e8a002400586cd206600d41ee402f801200041bc402ba2de479400487130e8a400400a85a90002011c079829500fe00641278d1306f1005628980f913461b3a004d1e50012005414a916e802b00ac00580090bf6005401783db260d00be01582bf001604e42d287130e8a45bc41485fb005d00ae2d485a500560efc9f180488057002400a800900021694389803b0b520044015880900b2311c34a845080570964004c009067e4794004802b0e260304065874500d200c430184ef07b626aa015c02b0d2a03f403d402b81861c4c06780e919b200c41ed802b0b4a519c15f804280570a5c8b74009800200ac80080090a262c8a004c0ff00561c4c173819b009a4d448008745000220641228695007e39645a6800909ee271c14e404d8056000429f8b232001012e0008713232e470c004829c80931c4c00591c3006d00ae8f280ff057e24d4050802b030e16a4023819b0e26470c23b80438016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30665 : (runProg 6 (evenMask 217) (s30665,get4 s30665 0) p30665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h76 h84 h93 h102 h106 h111 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R (R (R Z4863 u42 42) u76 76) u106 106),Z787,Z787⟩,⟨Z1614,Z5829,Z1614,Z1614⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7377,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨(R u84 Z952 84),Z5201,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,(R (R (R Z6702 u52 52) u111 111) u116 116),Z1805,Z1805⟩,⟨(R Z2771 u125 125),Z7707,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5421 u42 42) u93 93) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z6907 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z618,(R (R Z4564 u42 42) u106 106),Z618,Z618⟩,⟨Z1337,(R (R Z5612 u42 42) u106 106),Z1337,Z1337⟩,⟨(R Z2236 u111 111),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4930,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1655 u128 128),(R (R Z6022 u52 52) u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2548 121),(R Z7471 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3974 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5244,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1833,Z6753,Z1833,Z1833⟩,⟨Z2837,(R (R (R Z7757 u28 28) u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z443,Z4346,Z443,Z443⟩,⟨Z1186,(R (R Z5471 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2047,Z6988,Z2047,Z2047⟩,(R u121 Z3058 121)⟩,⟨⟨Z663,Z4594,Z663,Z663⟩,⟨Z1377,Z5643,Z1377,Z1377⟩,⟨Z2262,Z7181,Z2262,Z2262⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z881,(R Z4976 u93 93),Z881,Z881⟩,⟨(R u65 Z1701 65),Z6210,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z7574,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),(R Z4034 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨(R Z1868 u116 116),Z6814,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2878,Z7808,Z2878,Z2878⟩⟩,⟨⟨Z497,(R Z4406 u93 93),Z497,Z497⟩,⟨(R u84 Z1221 84),Z5504,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2072 102),(R Z7043 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z702 u110 110),Z4722,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1435 84),(R (R Z5756 u42 42) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z7241,Z2339,Z2339⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,(R (R Z5018 u42 42) u106 106),Z908,Z908⟩,⟨Z1765,Z6506,Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R (R Z7628 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4206,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1116,Z5343,Z1116,Z1116⟩,⟨(R u102 Z1954 102),(R (R Z6861 u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2945 57),(R (R Z7844 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,(R (R Z4474 u42 42) u106 106),Z548,Z548⟩,⟨(R u121 Z1270 121),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z7084,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨(R u71 Z739 71),(R Z4805 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,(R (R Z5775 u42 42) u106 106),Z1554,Z1554⟩,⟨(R Z2425 u63 63),(R (R Z7285 u52 52) u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z799,(R Z4874 u76 76),Z799,Z799⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5847,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z7416,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z5218,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1815,(R (R Z6729 u52 52) u116 116),Z1815,Z1815⟩,⟨(R u126 Z2807 126),(R (R Z7728 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4306,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R (R Z5433 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z638,(R (R Z4570 u42 42) u106 106),Z638,Z638⟩,⟨Z1341,Z5617,Z1341,Z1341⟩,⟨(R Z2240 u111 111),(R (R Z7150 u52 52) u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4938 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z7488 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨Z294,(R (R Z3994 u76 76) u93 93),Z294,Z294⟩,⟨Z1038,(R (R Z5270 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1846,(R Z6761 u111 111),Z1846,Z1846⟩,⟨Z2855,(R (R Z7763 u28 28) u111 111),Z2855,Z2855⟩⟩,⟨⟨Z457,Z4360,Z457,Z457⟩,⟨Z1198,Z5478,Z1198,Z1198⟩,⟨Z2055,(R Z6997 u28 28),Z2055,Z2055⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z679,Z4610,Z679,Z679⟩,⟨Z1390,(R (R Z5663 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2285,Z7191,Z2285,Z2285⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),Z4985,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R (R Z6286 u52 52) u116 116),Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R (R Z7594 u28 28) u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5317 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1893 u38 38),Z6835,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R (R Z7815 u52 52) u111 111) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z512,(R Z4414 u93 93),Z512,Z512⟩,⟨(R u84 Z1226 84),(R Z5513 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2081,(R (R Z7051 u52 52) u116 116),Z2081,Z2081⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u7 Z707 7),(R Z4747 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5761 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z5031,Z917,Z917⟩,⟨Z1779,(R (R (R Z6562 u28 28) u52 52) u116 116),Z1779,Z1779⟩,⟨Z2719,(R Z7648 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z362 71),Z4218,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,(R (R Z5374 u42 42) u106 106),Z1124,Z1124⟩,⟨(R u102 Z1962 102),(R (R Z6867 u52 52) u116 116),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2949 121),(R (R (R Z7852 u52 52) u111 111) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z555,Z4490,Z555,Z555⟩,⟨(R Z1282 u93 93),(R Z5564 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2196,Z7107,Z2196,Z2196⟩,Z3353⟩,⟨⟨(R Z754 u111 111),(R (R Z4824 u76 76) u93 93),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1559,(R (R Z5780 u42 42) u106 106),Z1559,Z1559⟩,⟨(R u46 Z2458 46),(R (R Z7292 u52 52) u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R Z4885 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1637,Z5962,Z1637,Z1637⟩,⟨(R u57 Z2521 57),(R Z7446 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5227 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,Z6736,Z1819,Z1819⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7738 u28 28) u111 111),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4318,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z5444 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z6955,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z651 u93 93),(R (R Z4576 u42 42) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1364 u28 28),Z5622,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R (R Z7156 u52 52) u116 116),Z2248,Z2248⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z4956 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z6150,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7518,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4010 u42 42) u76 76) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R (R Z5274 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1853,Z6782,Z1853,Z1853⟩,⟨(R u127 Z2862 127),(R (R Z7774 u52 52) u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z472,(R (R (R Z4383 u42 42) u93 93) u106 106),Z472,Z472⟩,⟨(R Z1205 u20 20),Z5486,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2059 102),(R (R Z7014 u52 52) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z684,Z4636,Z684,Z684⟩,⟨Z1421,(R (R Z5667 u42 42) u106 106),Z1421,Z1421⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7200 u52 52) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4989,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1739 102),(R (R Z6342 u52 52) u116 116),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2652,Z7612,Z2652,Z2652⟩⟩,⟨⟨Z334,(R (R Z4084 u42 42) u106 106),Z334,Z334⟩,⟨Z1103,Z5324,Z1103,Z1103⟩,⟨(R u102 Z1900 102),(R Z6843 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2920,Z7823,Z2920,Z2920⟩⟩,⟨⟨Z535,(R (R Z4431 u42 42) u106 106),Z535,Z535⟩,⟨Z1235,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2099 57),Z7069,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3323⟩,⟨⟨(R u7 Z716 7),(R Z4776 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),(R (R Z5765 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3534⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3828,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z5040,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R (R Z6622 u52 52) u116 116),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z7674,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4246,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R (R Z5378 u42 42) u106 106),Z1128,Z1128⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6878 u111 111),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,Z4506,Z564,Z564⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5572 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2206,(R Z7118 u28 28),Z2206,Z2206⟩,Z3372⟩,⟨⟨Z771,(R Z4834 u76 76),Z771,Z771⟩,⟨(R Z1579 u63 63),(R (R Z5786 u42 42) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2465 46),Z7313,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z4922,Z811,Z811⟩,⟨Z1644,Z5994,Z1644,Z1644⟩,⟨(R u121 Z2541 121),(R (R Z7459 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3895 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1017 84),(R (R Z5237 u42 42) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z6744,Z1825,Z1825⟩,⟨Z2826,(R Z7749 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4332 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R Z5467 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z6968 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u46 Z656 46),(R (R Z4582 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1370,Z5635,Z1370,Z1370⟩,⟨Z2252,(R (R Z7168 u52 52) u116 116),Z2252,Z2252⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4963,Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z6194 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),(R (R Z7550 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4018 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1073 u93 93),Z5286,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1862,(R (R Z6791 u52 52) u116 116),Z1862,Z1862⟩,⟨(R u127 Z2866 127),Z7798,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4396 u93 93),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1215 84),Z5495,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2068 102),(R (R Z7032 u52 52) u116 116),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u126 Z3206 126)⟩,⟨⟨Z692,Z4686,Z692,Z692⟩,⟨Z1427,Z5680,Z1427,Z1427⟩,⟨(R u46 Z2300 46),Z7220,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z5014 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1751 102),(R (R Z6394 u52 52) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2658,(R (R Z7616 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z338 7),Z4116,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5332 u93 93),Z1108,Z1108⟩,⟨Z1909,Z6849,Z1909,Z1909⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7828 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),Z4450,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1245 57),(R (R (R Z5545 u42 42) u93 93) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),Z7075,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3327⟩,⟨⟨(R u7 Z723 7),(R Z4784 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),(R (R Z5770 u42 42) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2408,Z7273,Z2408,Z2408⟩,Z3550⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3833,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z945 84),Z5054,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1796,(R (R Z6666 u52 52) u116 116),Z1796,Z1796⟩,⟨(R Z2766 u125 125),(R Z7693 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4262,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z5391,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6883 u52 52) u116 116),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z572 u28 28),(R (R Z4560 u42 42) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1325,(R (R Z5608 u42 42) u106 106),Z1325,Z1325⟩,⟨Z2213,(R Z7130 u28 28),Z2213,Z2213⟩,Z3380⟩,⟨⟨Z777,(R (R (R Z4859 u42 42) u76 76) u106 106),Z777,Z777⟩,⟨(R u127 Z1597 127),Z5820,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2479 u64 64),(R (R Z7341 u52 52) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,(R (R (R Z4864 u42 42) u76 76) u106 106),Z788,Z788⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5832,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z7381 u52 52) u116 116),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z5205,Z958,Z958⟩,⟨Z1808,(R (R Z6710 u52 52) u116 116),Z1808,Z1808⟩,⟨(R u126 Z2800 126),(R (R Z7710 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4290,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),(R Z5423 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6910,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z621,(R (R Z4566 u42 42) u106 106),Z621,Z621⟩,⟨Z1338,(R (R Z5613 u42 42) u106 106),Z1338,Z1338⟩,⟨(R Z2237 u111 111),Z7145,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4933,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1656 u128 128),Z6046,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z7472 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3982 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5248 u42 42) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1836,(R Z6754 u28 28),Z1836,Z1836⟩,⟨Z2838,(R Z7759 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z446,Z4347,Z446,Z446⟩,⟨Z1191,Z5473,Z1191,Z1191⟩,⟨Z2048,(R (R Z6990 u52 52) u116 116),Z2048,Z2048⟩,(R u121 Z3059 121)⟩,⟨⟨(R u46 Z665 46),Z4598,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1384,Z5644,Z1384,Z1384⟩,⟨Z2273,Z7187,Z2273,Z2273⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R Z4977 u93 93),Z882,Z882⟩,⟨(R u65 Z1703 65),Z6218,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z7584,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),(R Z4038 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5299,Z1079,Z1079⟩,⟨(R Z1869 u116 116),(R Z6815 u111 111),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2888,(R (R Z7810 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z499,(R Z4407 u93 93),Z499,Z499⟩,⟨Z1222,Z5506,Z1222,Z1222⟩,⟨Z2073,Z7046,Z2073,Z2073⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z703 u110 110),(R Z4734 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1438 84),(R (R Z5757 u42 42) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7244,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z5019 u42 42) u106 106),Z909,Z909⟩,⟨Z1768,Z6514,Z1768,Z1768⟩,⟨(R Z2663 u116 116),Z7639,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4213 u42 42) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1118,Z5344,Z1118,Z1118⟩,⟨(R u102 Z1956 102),Z6864,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2946 57),(R (R Z7848 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z550,(R (R Z4476 u42 42) u106 106),Z550,Z550⟩,⟨(R u121 Z1271 121),(R Z5553 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),Z7100,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3341⟩,⟨⟨(R u71 Z742 71),(R Z4807 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1555,(R (R Z5776 u42 42) u106 106),Z1555,Z1555⟩,⟨(R Z2426 u63 63),(R Z7287 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z800,(R Z4877 u76 76),Z800,Z800⟩,⟨Z1633,Z5855,Z1633,Z1633⟩,⟨(R u57 Z2512 57),Z7418,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z5219,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1816,Z6731,Z1816,Z1816⟩,⟨(R u126 Z2809 126),(R (R Z7732 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5434,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z6930 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z646 u93 93),(R (R Z4571 u42 42) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1358,Z5618,Z1358,Z1358⟩,⟨(R Z2241 u111 111),Z7153,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4939,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z6094 u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7494,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3998 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1041,(R (R Z5271 u42 42) u106 106),Z1041,Z1041⟩,⟨Z1848,(R (R Z6762 u52 52) u116 116),Z1848,Z1848⟩,⟨(R u127 Z2856 127),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z461,Z4362,Z461,Z461⟩,⟨Z1202,Z5479,Z1202,Z1202⟩,⟨(R Z2056 u38 38),(R (R Z6998 u28 28) u111 111),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z680,Z4614,Z680,Z680⟩,⟨Z1391,(R (R Z5664 u42 42) u106 106),Z1391,Z1391⟩,⟨(R Z2289 u106 106),(R Z7192 u28 28),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4986,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1715,Z6298,Z1715,Z1715⟩,⟨(R Z2635 u52 52),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4081 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5318,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1894 u38 38),(R (R Z6837 u52 52) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7817 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,(R Z4416 u93 93),Z514,Z514⟩,⟨(R u84 Z1227 84),(R Z5514 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,Z7056,Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u7 Z710 7),(R Z4769 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5762 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7252 u28 28),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,Z5034,Z932,Z932⟩,⟨Z1782,(R (R Z6594 u52 52) u116 116),Z1782,Z1782⟩,⟨Z2735,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,(R (R Z5375 u42 42) u106 106),Z1125,Z1125⟩,⟨(R u102 Z1963 102),(R (R Z6872 u52 52) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2951 121)⟩,⟨⟨Z557,Z4494,Z557,Z557⟩,⟨Z1288,(R Z5566 u93 93),Z1288,Z1288⟩,⟨Z2198,(R Z7108 u28 28),Z2198,Z2198⟩,Z3355⟩,⟨⟨Z758,(R (R (R Z4828 u42 42) u76 76) u106 106),Z758,Z758⟩,⟨Z1565,(R (R Z5781 u42 42) u106 106),Z1565,Z1565⟩,⟨Z2459,Z7295,Z2459,Z2459⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z807 u76 76),(R Z4891 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1638,Z5970,Z1638,Z1638⟩,⟨(R u57 Z2524 57),(R Z7449 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u84 Z1008 84),(R Z5230 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1820,Z6737,Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4329 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R Z5464 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R (R Z6957 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z652,(R (R Z4578 u42 42) u106 106),Z652,Z652⟩,⟨(R Z1365 u28 28),Z5626,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R (R Z7161 u52 52) u116 116),Z2249,Z2249⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4958,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),(R (R Z6162 u52 52) u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7520 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4011 u42 42) u76 76) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,(R (R Z5275 u42 42) u106 106),Z1056,Z1056⟩,⟨Z1855,(R Z6783 u28 28),Z1855,Z1855⟩,⟨Z2863,(R (R Z7780 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z483,(R (R (R Z4384 u42 42) u93 93) u106 106),Z483,Z483⟩,⟨(R u84 Z1209 84),Z5488,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2061,Z7017,Z2061,Z2061⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z686,Z4644,Z686,Z686⟩,⟨(R u84 Z1422 84),(R (R Z5668 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2293 u76 76),Z7208,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R (R Z4992 u42 42) u106 106),Z897,Z897⟩,⟨Z1741,Z6350,Z1741,Z1741⟩,⟨Z2655,Z7613,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z335 7),Z4086,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1104,Z5325,Z1104,Z1104⟩,⟨(R u102 Z1902 102),(R Z6844 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7824 u111 111),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z538,(R (R Z4432 u42 42) u106 106),Z538,Z538⟩,⟨(R u57 Z1239 57),(R (R (R Z5542 u42 42) u93 93) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z7070,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3324⟩,⟨⟨(R u7 Z719 7),(R Z4777 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),(R (R Z5766 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z7263 u52 52) u116 116),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3545⟩⟩,⟨⟨⟨Z163,Z3829,Z163,Z163⟩,⟨(R Z941 u20 20),Z5044,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1792,Z6638,Z1792,Z1792⟩,⟨Z2748,(R (R Z7676 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z367 71),Z4248,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R (R Z5379 u42 42) u106 106),Z1129,Z1129⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z6879 u52 52) u116 116),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z569 u28 28),(R (R Z4554 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5574 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z7124,Z2207,Z2207⟩,Z3373⟩,⟨⟨Z774,(R Z4836 u76 76),Z774,Z774⟩,⟨(R u127 Z1586 127),Z5798,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u46 Z2467 46),Z7325,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4923 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,Z5998,Z1646,Z1646⟩,⟨(R u121 Z2542 121),Z7463,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z3935 u42 42) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5238,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1827,(R Z6745 u111 111),Z1827,Z1827⟩,⟨Z2828,(R Z7750 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z4334,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R (R Z5468 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z6978,Z2030,Z2030⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z657,(R (R Z4583 u42 42) u106 106),Z657,Z657⟩,⟨Z1372,Z5636,Z1372,Z1372⟩,⟨Z2259,(R (R (R Z7170 u52 52) u111 111) u116 116),Z2259,Z2259⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z869,(R Z4966 u93 93),Z869,Z869⟩,⟨(R u65 Z1695 65),Z6198,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),(R (R Z7562 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4022 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1074 u93 93),Z5290,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1865 u116 116),Z6802,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u127 Z2868 127),Z7799,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4398 u93 93),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1217,Z5496,Z1217,Z1217⟩,⟨(R u102 Z2069 102),Z7038,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 Z3208 126)⟩,⟨⟨Z695,Z4688,Z695,Z695⟩,⟨(R u84 Z1429 84),(R (R Z5753 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2302 46),(R (R Z7225 u52 52) u116 116),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,⟨(R u84 Z904 84),(R (R Z5015 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,(R (R Z6442 u52 52) u116 116),Z1754,Z1754⟩,⟨Z2659,Z7617,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z339 7),Z4191,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1110,(R Z5333 u93 93),Z1110,Z1110⟩,⟨Z1923,Z6856,Z1923,Z1923⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R (R Z7830 u52 52) u111 111) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),Z4458,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z7078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3333⟩,⟨⟨(R u7 Z725 7),(R Z4786 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),(R (R Z5771 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2414,Z7274,Z2414,Z2414⟩,Z3563⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3835,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z947 84),Z5193,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1797,Z6674,Z1797,Z1797⟩,⟨(R Z2767 u125 125),(R (R (R Z7695 u28 28) u52 52) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z386,(R (R Z4274 u42 42) u106 106),Z386,Z386⟩,⟨(R u7 Z1139 7),Z5392,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z599,(R (R Z4561 u42 42) u106 106),Z599,Z599⟩,⟨Z1326,(R (R Z5609 u42 42) u106 106),Z1326,Z1326⟩,⟨Z2223,(R Z7132 u28 28),Z2223,Z2223⟩,Z3382⟩,⟨⟨Z778,(R (R (R Z4860 u42 42) u76 76) u106 106),Z778,Z778⟩,⟨(R u127 Z1598 127),Z5821,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2498,(R (R Z7359 u28 28) u111 111),Z2498,Z2498⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,(R (R (R Z4865 u42 42) u76 76) u106 106),Z794,Z794⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5833,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7393 u52 52) u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R (R Z5212 u42 42) u106 106),Z969,Z969⟩,⟨Z1813,Z6713,Z1813,Z1813⟩,⟨(R u126 Z2803 126),Z7714,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4291,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5428 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R (R Z6915 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨Z629,(R (R Z4567 u42 42) u106 106),Z629,Z629⟩,⟨Z1339,(R (R Z5614 u42 42) u106 106),Z1339,Z1339⟩,⟨(R Z2238 u111 111),Z7146,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4934,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u128 128),Z6054,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2551 121),(R Z7483 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3986 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1023,(R (R Z5268 u42 42) u106 106),Z1023,Z1023⟩,⟨(R Z1842 u52 52),Z6757,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2850 u63 63),(R (R Z7760 u28 28) u111 111),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z452,Z4350,Z452,Z452⟩,⟨Z1196,Z5474,Z1196,Z1196⟩,⟨Z2049,(R Z6994 u28 28),Z2049,Z2049⟩,(R u121 Z3060 121)⟩,⟨⟨(R u46 Z667 46),Z4602,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1388,Z5647,Z1388,Z1388⟩,⟨Z2274,Z7188,Z2274,Z2274⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R (R Z4981 u42 42) u106 106),Z883,Z883⟩,⟨(R u65 Z1704 65),(R (R Z6226 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z7590 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z4042 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨(R Z1870 u116 116),(R (R Z6816 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7812 u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R Z4410 u93 93),Z500,Z500⟩,⟨Z1223,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1223,Z1223⟩,⟨Z2074,Z7048,Z2074,Z2074⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4741 u42 42) u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1443 u76 76),(R (R Z5758 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z7246 u52 52) u116 116),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,Z5021,Z910,Z910⟩,⟨Z1770,(R (R Z6526 u52 52) u116 116),Z1770,Z1770⟩,⟨(R Z2664 u116 116),(R (R Z7641 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4215 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1119,(R (R Z5353 u42 42) u106 106),Z1119,Z1119⟩,⟨(R u102 Z1957 102),Z6865,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2947 57),(R (R (R Z7849 u52 52) u111 111) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,Z4478,Z551,Z551⟩,⟨(R u121 Z1276 121),(R Z5560 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z7104 u111 111),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4816 u42 42) u76 76) u93 93) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1556,(R (R Z5777 u42 42) u106 106),Z1556,Z1556⟩,⟨(R Z2427 u63 63),(R (R Z7288 u52 52) u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z804,(R Z4879 u76 76),Z804,Z804⟩,⟨Z1634,Z5857,Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z7420 u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1001 84),Z5220,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1817,Z6733,Z1817,Z1817⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7734 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4314 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5435,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6934,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z647,(R (R Z4572 u42 42) u106 106),Z647,Z647⟩,⟨(R Z1362 u28 28),Z5619,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,Z7154,Z2242,Z2242⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z4942 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z6102,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7508,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4002 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R (R Z5272 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1849,Z6772,Z1849,Z1849⟩,⟨(R u127 Z2859 127),(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4381 u42 42) u93 93) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1203 u20 20),Z5481,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2057 102),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z681,Z4615,Z681,Z681⟩,⟨Z1392,(R (R Z5665 u42 42) u106 106),Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u106 106),Z7195,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z4987,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1728,Z6314,Z1728,Z1728⟩,⟨(R Z2637 u52 52),Z7607,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4082 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5320,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1898 102),(R Z6840 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2907,Z7819,Z2907,Z2907⟩⟩,⟨⟨Z515,(R (R Z4429 u42 42) u106 106),Z515,Z515⟩,⟨Z1228,(R Z5516 u93 93),Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z7058 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R u7 Z713 7),(R Z4771 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5763 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7253 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z5037,Z935,Z935⟩,⟨Z1787,Z6602,Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7671 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,(R (R Z5376 u42 42) u106 106),Z1126,Z1126⟩,⟨(R u102 Z1966 102),Z6874,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z2952 121)⟩,⟨⟨Z559,Z4498,Z559,Z559⟩,⟨Z1296,(R Z5568 u93 93),Z1296,Z1296⟩,⟨Z2200,Z7111,Z2200,Z2200⟩,Z3357⟩,⟨⟨Z764,(R Z4830 u76 76),Z764,Z764⟩,⟨(R Z1577 u63 63),(R (R Z5783 u42 42) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2461,Z7300,Z2461,Z2461⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R Z4899 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1640,Z5978,Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R (R Z7450 u28 28) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u84 Z1010 84),(R Z5231 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z6738 u28 28),Z1822,Z1822⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7744 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4330 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R Z5465 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6964,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z653,(R (R Z4579 u42 42) u106 106),Z653,Z653⟩,⟨(R Z1366 u28 28),Z5630,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,(R Z7164 u111 111),Z2250,Z2250⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4959,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2592,Z7541,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4012 u42 42) u76 76) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1070 u93 93),Z5279,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1857,Z6786,Z1857,Z1857⟩,⟨Z2864,(R (R Z7789 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z487 u76 76),(R Z4386 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1210,Z5491,Z1210,Z1210⟩,⟨Z2062,Z7018,Z2062,Z2062⟩,(R Z3120 u128 128)⟩,⟨⟨Z689,Z4654,Z689,Z689⟩,⟨Z1424,(R (R Z5669 u42 42) u106 106),Z1424,Z1424⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7213 u52 52) u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R Z5012 u42 42) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1744 102),Z6354,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,Z7614,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z336 7),Z4090,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,(R Z5327 u93 93),Z1105,Z1105⟩,⟨(R u102 Z1903 102),(R (R Z6845 u28 28) u111 111),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7825 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4436,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z7071,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3325⟩,⟨⟨(R u7 Z720 7),(R Z4780 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),(R (R Z5768 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,Z7265,Z2402,Z2402⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),Z5048,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1793,(R Z6642 u111 111),Z1793,Z1793⟩,⟨Z2757,(R (R Z7683 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),Z4254,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R (R Z5380 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6880,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z570 u28 28),(R (R Z4555 u42 42) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5582 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R (R Z7126 u52 52) u116 116),Z2210,Z2210⟩,Z3375⟩,⟨⟨Z775,(R (R (R Z4839 u42 42) u76 76) u106 106),Z775,Z775⟩,⟨(R u127 Z1588 127),Z5800,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u46 Z2469 46),(R Z7333 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R (R Z4927 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z6002,Z1649,Z1649⟩,⟨(R u121 Z2544 121),(R (R Z7466 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z3939,Z287,Z287⟩,⟨(R (R u84 Z1019 84) u116 116),Z5242,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1829,(R (R Z6746 u52 52) u116 116),Z1829,Z1829⟩,⟨Z2829,(R (R Z7751 u28 28) u111 111),Z2829,Z2829⟩⟩,⟨⟨Z436,Z4338,Z436,Z436⟩,⟨Z1182,(R (R Z5469 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2035,(R (R Z6980 u52 52) u116 116),Z2035,Z2035⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u46 Z659 46),(R (R Z4584 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1373,Z5638,Z1373,Z1373⟩,⟨Z2260,(R (R Z7172 u52 52) u116 116),Z2260,Z2260⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z871,(R (R (R Z4969 u42 42) u93 93) u106 106),Z871,Z871⟩,⟨(R u65 Z1698 65),Z6202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7568 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z324 71),(R Z4026 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1075 u93 93),Z5294,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1866,(R (R Z6804 u52 52) u116 116),Z1866,Z1866⟩,⟨(R u127 Z2869 127),(R Z7800 u111 111),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4399 u93 93),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u84 Z1219 84),Z5497,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2070 102),Z7039,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R Z700 u110 110),Z4702,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5754 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2304 46),Z7231,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R u84 Z905 84),(R (R Z5016 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1757 102),Z6450,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2660 u116 116),(R Z7624 u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4195,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1113,Z5340,Z1113,Z1113⟩,⟨(R u102 Z1951 102),Z6858,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2939 57),(R (R Z7832 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,Z4460,Z545,Z545⟩,⟨(R u57 Z1254 57),(R (R (R Z5547 u42 42) u93 93) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),(R (R Z7080 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3335⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4789 u42 42) u76 76) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1547 u93 93),(R (R Z5772 u42 42) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2423,(R Z7275 u111 111),Z2423,Z2423⟩,Z3564⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3837,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z5195,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1799,(R (R Z6682 u52 52) u116 116),Z1799,Z1799⟩,⟨(R Z2769 u125 125),Z7701,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,(R (R Z4275 u42 42) u106 106),Z387,Z387⟩,⟨(R u7 Z1141 7),Z5394,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R Z6899 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z609,(R (R Z4562 u42 42) u106 106),Z609,Z609⟩,⟨Z1328,(R (R Z5610 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2224,(R Z7133 u28 28),Z2224,Z2224⟩,Z3384⟩,⟨⟨Z779,(R (R (R Z4861 u42 42) u76 76) u106 106),Z779,Z779⟩,⟨(R Z1600 u93 93),Z5824,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R (R (R Z4866 u42 42) u76 76) u106 106),Z798,Z798⟩,⟨(R (R Z1630 u30 30) u64 64),Z5835,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2507,Z7398,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z5215,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,Z6724,Z1814,Z1814⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7716 u52 52) u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4302,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1149 7),(R Z5429 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6920,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z632,(R (R Z4568 u42 42) u106 106),Z632,Z632⟩,⟨Z1340,(R (R Z5615 u42 42) u106 106),Z1340,Z1340⟩,⟨Z2239,(R Z7149 u111 111),Z2239,Z2239⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4937,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨Z2556,(R (R Z7484 u52 52) u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u102 Z293 102),(R Z3990 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1032,(R (R Z5269 u42 42) u106 106),Z1032,Z1032⟩,⟨Z1845,Z6760,Z1845,Z1845⟩,⟨(R u127 Z2853 127),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z454,Z4358,Z454,Z454⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨(R Z2052 u38 38),(R Z6996 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3071⟩,⟨⟨(R u46 Z670 46),Z4606,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1389,Z5648,Z1389,Z1389⟩,⟨Z2276,Z7189,Z2276,Z2276⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,Z4982,Z884,Z884⟩,⟨Z1706,Z6266,Z1706,Z1706⟩,⟨Z2633,(R Z7593 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),Z4062,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5314,Z1088,Z1088⟩,⟨Z1871,(R (R Z6827 u52 52) u116 116),Z1871,Z1871⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7813 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4411 u93 93),Z503,Z503⟩,⟨(R u84 Z1225 84),(R Z5512 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2076,Z7049,Z2076,Z2076⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z705,(R Z4746 u76 76),Z705,Z705⟩,⟨Z1461,(R (R Z5759 u42 42) u106 106),Z1461,Z1461⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7248 u28 28),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5027,Z915,Z915⟩,⟨Z1773,(R Z6554 u28 28),Z1773,Z1773⟩,⟨Z2665,(R Z7643 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4216 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,(R (R Z5373 u42 42) u106 106),Z1123,Z1123⟩,⟨(R u102 Z1960 102),(R Z6866 u111 111),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7851 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z553,Z4486,Z553,Z553⟩,⟨(R u121 Z1277 121),(R Z5563 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,(R (R Z7105 u52 52) u116 116),Z2194,Z2194⟩,Z3352⟩,⟨⟨(R u71 Z748 71),(R (R Z4821 u76 76) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,(R (R Z5779 u42 42) u106 106),Z1558,Z1558⟩,⟨Z2454,(R (R (R Z7290 u52 52) u111 111) u116 116),Z2454,Z2454⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u76 76),(R Z4884 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1635,Z5958,Z1635,Z1635⟩,⟨(R u57 Z2518 57),(R (R Z7421 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1004 84),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R Z7737 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4315 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5440,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),Z6939,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z649 u93 93),(R (R Z4575 u42 42) u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1363 u28 28),Z5620,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R Z7155 u111 111),Z2247,Z2247⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4950,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z6134,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7510 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4009 u42 42) u76 76) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,(R (R Z5273 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1851,(R (R Z6777 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u127 Z2860 127),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4382 u42 42) u93 93) u106 106),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1204 u20 20),Z5483,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u102 Z2058 102),Z7011,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z683,Z4630,Z683,Z683⟩,⟨Z1393,(R (R Z5666 u42 42) u106 106),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u106 106),Z7198,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4988,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6334,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2651,(R (R Z7610 u52 52) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4083 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5321,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1899 102),(R Z6841 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2914,(R (R Z7821 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨Z519,(R (R Z4430 u42 42) u106 106),Z519,Z519⟩,⟨Z1232,(R Z5518 u93 93),Z1232,Z1232⟩,⟨(R u57 Z2097 57),(R (R Z7066 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3320⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4774 u42 42) u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5764 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7254 u28 28) u111 111),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z938 u20 20),Z5038,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,Z6614,Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),Z7672,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4244,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,(R (R Z5377 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u102 Z1969 102),(R (R Z6876 u52 52) u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u121 Z2953 121)⟩,⟨⟨Z561,Z4502,Z561,Z561⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5569 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R (R Z7116 u52 52) u116 116),Z2204,Z2204⟩,Z3359⟩,⟨⟨Z770,(R Z4832 u76 76),Z770,Z770⟩,⟨(R Z1578 u63 63),(R (R Z5784 u42 42) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,(R (R Z7305 u52 52) u116 116),Z2463,Z2463⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4901 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1643,(R Z5990 u28 28),Z1643,Z1643⟩,⟨(R u121 Z2538 121),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1013 84),(R Z5232 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,Z6741,Z1823,Z1823⟩,⟨Z2825,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4331 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R Z5466 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6966,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z654,(R (R Z4580 u42 42) u106 106),Z654,Z654⟩,⟨Z1369,Z5634,Z1369,Z1369⟩,⟨Z2251,(R (R Z7165 u52 52) u116 116),Z2251,Z2251⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z4960,Z859,Z859⟩,⟨(R u65 Z1692 65),Z6182,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z7548,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4014 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,Z5281,Z1072,Z1072⟩,⟨Z1859,Z6789,Z1859,Z1859⟩,⟨(R u127 Z2865 127),(R (R Z7792 u52 52) u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4391 u93 93),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u84 Z1213 84),Z5494,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2067 102),(R (R Z7020 u52 52) u116 116),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u126 Z3204 126)⟩,⟨⟨Z690,Z4682,Z690,Z690⟩,⟨(R u84 Z1425 84),(R (R Z5670 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,(R Z7217 u28 28),Z2295,Z2295⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R (R Z5013 u42 42) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1750 102),Z6358,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2657,(R Z7615 u111 111),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1107,(R (R (R Z5330 u42 42) u93 93) u106 106),Z1107,Z1107⟩,⟨(R u102 Z1905 102),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2928 u128 128),(R Z7827 u111 111),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z541 u76 76),Z4437,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1244 57),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2105 u42 42),(R Z7072 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3326⟩,⟨⟨(R u7 Z722 7),(R Z4782 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),(R (R Z5769 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2406,(R (R Z7270 u52 52) u116 116),Z2406,Z2406⟩,Z3547⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3832,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z944 84),Z5051,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1794,(R (R Z6646 u52 52) u116 116),Z1794,Z1794⟩,⟨Z2761,(R Z7692 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z369 71),Z4255,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5384,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z6881 u52 52) u111 111) u116 116),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z571 u28 28),(R (R Z4558 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1322,(R (R Z5588 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2212,(R Z7129 u28 28),Z2212,Z2212⟩,Z3376⟩,⟨⟨Z776,(R Z4840 u76 76),Z776,Z776⟩,⟨(R u127 Z1589 127),Z5807,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2472,Z7336,Z2472,Z2472⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4928,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1654 u128 128),Z6014,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2547 121),Z7470,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u102 Z288 102),Z3955,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5243,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1831,Z6749,Z1831,Z1831⟩,⟨Z2832,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z440,Z4340,Z440,Z440⟩,⟨Z1184,(R (R Z5470 u42 42) u106 106),Z1184,Z1184⟩,⟨Z2036,(R Z6982 u28 28),Z2036,Z2036⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u46 Z661 46),Z4590,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1375,Z5640,Z1375,Z1375⟩,⟨Z2261,(R Z7178 u28 28),Z2261,Z2261⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z4975 u93 93),Z873,Z873⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z7571,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4030 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,Z5295,Z1076,Z1076⟩,⟨(R Z1867 u116 116),Z6811,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2874,(R (R Z7801 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z496,(R Z4402 u93 93),Z496,Z496⟩,⟨(R u84 Z1220 84),Z5500,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2071 102),Z7042,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z701 u110 110),Z4716,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1433,(R (R Z5755 u42 42) u106 106),Z1433,Z1433⟩,⟨Z2310,(R (R Z7236 u52 52) u116 116),Z2310,Z2310⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5017 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u106 106),(R (R Z6486 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2661 u116 116),(R Z7627 u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4198 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R (R Z5342 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u102 Z1953 102),Z6859,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z2941 57),(R (R Z7838 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z547,Z4462,Z547,Z547⟩,⟨(R u121 Z1265 121),(R (R (R Z5548 u42 42) u93 93) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z7083,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4803 u42 42) u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,(R (R Z5774 u42 42) u106 106),Z1553,Z1553⟩,⟨(R Z2424 u63 63),(R (R Z7276 u52 52) u116 116),(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3566⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3841,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z950 84),(R (R Z5198 u42 42) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1802,(R (R Z6694 u52 52) u116 116),Z1802,Z1802⟩,⟨(R Z2770 u125 125),(R (R Z7703 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4276 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z5398,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z6903,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z615,(R (R Z4563 u42 42) u106 106),Z615,Z615⟩,⟨Z1336,(R (R Z5611 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2230,(R (R Z7134 u28 28) u111 111),Z2230,Z2230⟩,Z3385⟩,⟨⟨Z780,(R (R (R Z4862 u42 42) u76 76) u106 106),Z780,Z780⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R (R Z2502 u110 110) u111 111),Z7370,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30665 ok30665)
