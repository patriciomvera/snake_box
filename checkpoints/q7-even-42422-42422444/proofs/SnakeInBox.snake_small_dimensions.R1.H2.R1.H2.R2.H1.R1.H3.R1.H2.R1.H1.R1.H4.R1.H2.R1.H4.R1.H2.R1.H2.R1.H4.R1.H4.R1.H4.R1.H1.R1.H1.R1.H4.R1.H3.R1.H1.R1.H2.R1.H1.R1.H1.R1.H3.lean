import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 1297054836638023696) (lf 8486511163792654336024) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14295802051) (lf 8265105231896812109908) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365787996386) (lf 6051198665889813790732) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 15503581351) (lf 981879285223211052) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1026940570264436826) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 720657310145576980) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 9150593965840568942644) (lf 7449485359) (lf 7449485359)) (node (lf 135254830145746) (lf 1103473178103300116) (lf 135254830145746) (lf 135254830145746)) (node (lf 1693419988264484952) (lf 101166076330020) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88520954929289) (lf 131949851967499) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091763) (lf 14227947604) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245099679) (lf 16443179078) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 104459510874174) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3178841) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 1116976278928293912) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 9150593983432754987092) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145191) (lf 7453160222693544607756) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758734477) (lf 136348502523915) (lf 13758734477) (lf 13758734477)) (node (lf 15637815461) (lf 8043600170231632674868) (lf 15637815461) (lf 15637815461)) (node (lf 101553901350691461298487312) (lf 1035953265735155812) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419363505) (lf 738672808166719510) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 1032199) (lf 10268876947) (lf 10268876947)) (node (lf 16040583343) (lf 112162400469046) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987498068) (lf 1103478676064174106) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1941725) (lf 1071957877524906022) (lf 1941725) (lf 1941725))) (node (node (lf 1270064574753816586) (lf 8412526029114077249560) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653869361651826838) (lf 131956025983066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025212065) (lf 134706147213382) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359011) (lf 8781650089261079969866) (lf 3359011) (lf 3359011)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1117009264277127252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 828755799320117260) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695889) (lf 94565113888779) (lf 1695889) (lf 1695889)) (node (lf 58826892337187) (lf 8265060178308352278580) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698569875) (lf 136347898544234) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1044917583901933590) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 1080980466318344203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 8412679167994082541622) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 134702523777060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 101166881570864) (lf 3318163) (lf 3318163))) (node (node (lf 10805747853) (lf 10201415704) (lf 10805747853) (lf 10805747853)) (node (lf 12013887643) (lf 136354877866086) (lf 12013887643) (lf 12013887643)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363)) (lf 3211569))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 954857686116761644) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104460) (lf 9150611998930776129622) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574827) (lf 999900281742016524) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 12214255627) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 8265105214304626065460) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653250196) (lf 134699301863432) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 101165807894560) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 119855828156506) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 1116992771602710582) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701911) (lf 1103503965637296166) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 111063023091786) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 954846691000483864) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 720650713075810312) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)))) (node (node (node (node (lf 548869) (lf 3260753) (lf 548869) (lf 548869)) (node (lf 10805829785) (lf 1008889887871205400) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182403) (lf 8855401042256591503444) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365787996326) (lf 828743704692031500) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 1035922479409578028) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 9150666044325327929434) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 101165002588180) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 8855464075059188760628) (lf 4228243495) (lf 4228243495)) (node (lf 135254830145686) (lf 134700107087892) (lf 135254830145686) (lf 135254830145686)) (node (lf 141303956299961) (lf 1044925280483475492) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101715631349909) (lf 7822194189957278826520) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091735) (lf 119861129461846) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708908190) (lf 134705074077790) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522841) (lf 999906875724726340) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8855464092651374805076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908967) (lf 7010456379322219577356) (lf 1908967) (lf 1908967))) (node (node (lf 647185) (lf 963853892201398296) (lf 647185) (lf 647185)) (node (lf 12416589961) (lf 112162266251316) (lf 12416589961) (lf 12416589961)) (node (lf 6107603027) (lf 1080989262411546724) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587504) (lf 792716003695263766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283283) (lf 981896874993221643) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 123157516910646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909905995) (lf 1103473178908606496) (lf 52232909905995) (lf 52232909905995)) (node (lf 1720444884563640382) (lf 999890383050162214) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 136901614297269) (lf 126458870415456) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 134705073340496) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162407) (lf 1071978764487606360) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 125355869110316) (lf 11611185315) (lf 11611185315)) (node (lf 120410416439491) (lf 8855419057754612645974) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545428901930) (lf 765688907835981836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 9150503893848021368884) (lf 11745468587) (lf 11745468587)) (node (lf 48933972369429) (lf 1103464381204840456) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 8781695096670051434518) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 981902375571374166) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 963870384271835190) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 134701180911652) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 104465953325118) (lf 3514795) (lf 3514795))) (node (node (lf 120957017735316) (lf 7822338305145354944536) (lf 120957017735316) (lf 120957017735316)) (node (lf 11946770586) (lf 1032298) (lf 11946770586) (lf 11946770586)) (node (lf 57731139264549) (lf 8559955857719852957704) (lf 57731139264549) (lf 57731139264549)) (lf 3309875))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 8043744281021662281772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 1035945570495938646) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 999876089399001100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10805715085) (lf 13690830855) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 963869284760207412) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 1103512759717183496) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 855771895499833376) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768329) (lf 123154362876000) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451359) (lf 134702523826218) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 122058139484240) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 8043744270026546003992) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 8855464088253328293964) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 1026904286380720152) (lf 15100813457) (lf 15100813457)) (node (lf 15369674949) (lf 8412697198885266473044) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416589991) (lf 1080958476085968940) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 8855464099248444571744) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 8191264177221939052564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 15435874315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 9150620987438333214772) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 1103512760522489876) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284664) (lf 855785095410728998) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 774702705905336344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 14362165334) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018385) (lf 134702925742142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 122052099637318) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 810742499382820908) (lf 11476983971) (lf 11476983971)) (node (lf 15570862216) (lf 8855473099850629562452) (lf 15570862216) (lf 15570862216)) (node (lf 16712016101) (lf 8781343810401557757964) (lf 16712016101) (lf 16712016101))) (node (node (lf 385031) (lf 1116976279532273688) (lf 385031) (lf 385031)) (node (lf 828759099600830600) (lf 123157382692916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14430150867) (lf 1117018060370149476) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 101165136740374) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 112157300195339) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 131953610063926) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275482) (lf 1103492970118201376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17249018081) (lf 8560289140584953397286) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698143899) (lf 819738703521300504) (lf 14698143899) (lf 14698143899)) (node (lf 12416622745) (lf 15033417824) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 134706147213400) (lf 6913040483) (lf 6913040483)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 136350985551916) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459299010) (lf 8486511197877514797142) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175177933) (lf 8781415867995595816972) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 1008905281637974068) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 8265096207105371308084) (lf 1417261) (lf 1417261)) (node (lf 12544182333624451366932) (lf 1103473177297993736) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1108019663920054450) (lf 882806692369694746) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118209782161559) (lf 117656804900950) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499315) (lf 8855464076158700388406) (lf 1499315) (lf 1499315)) (node (lf 1843421) (lf 1103478676869480486) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 909834889216999492) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 8486421091800106762264) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7896161338824648720460) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727339044) (lf 7010438362724686807048) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359031))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 8855401020266358947884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 1117010363788755030) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324271) (lf 8781559983183671934988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879587985) (lf 14228185172) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907620) (lf 981883681927544884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 47834326425623) (lf 1103475376589717516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 999887084515426336) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233365) (lf 123154363039840) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098979476296204436) (lf 131955086458956) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 105785658228184424664121374) (lf 1103489672657010736) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195157) (lf 127555697705048) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 963853890255241240) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 999900281473581064) (lf 56631493189671) (lf 56631493189671)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1116976278525526040) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 981901275455766612) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404901) (lf 8559955859918876213260) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3408255) (lf 13758505101) (lf 13758505101)) (node (lf 15637880999) (lf 1080958477025542188) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192781) (lf 123153758896224) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 7010483406417541988374) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801155093) (lf 16107044875) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 98964503085108) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103478675795738646) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 101166210482214) (lf 2105581) (lf 2105581))) (node (node (lf 828750302635262088) (lf 98966247473176) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7010591510958326464662) (lf 123159932829786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315920) (lf 16442327110) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211553) (lf 1071978764487606342) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 8043600165833586163756) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1117009263874359380) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 8560027917512914272268) (lf 16712081641) (lf 16712081641))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044936280432230536) (lf 131953475846196) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698602707) (lf 9150666050922397696102) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 855766397270605846) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 963886877550231636) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 8412670160794827784246) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 1103509462792863776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 101166478917674) (lf 3195139) (lf 3195139))) (node (node (lf 14832378011) (lf 119856968712216) (lf 14832378011) (lf 14832378011)) (node (lf 1116994424628740248) (lf 136354743648356) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7181459491) (lf 6051162634893771505672) (lf 7181459491) (lf 7181459491)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 8855355984270085161004) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 1008923972731666518) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 882806691430170636) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 5435957261) (lf 5435957261)) (node (lf 3020251173) (lf 8855392017465150701620) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269653364932) (lf 1103486371437723656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007221) (lf 828753601639006240) (lf 2007221) (lf 2007221))) (node (node (lf 7895918115861830975622) (lf 119855827992666) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 1116992771199942710) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 134701315047462) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 12348686406) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 7896161310237346398232) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 8043744298613848326220) (lf 12819292335) (lf 12819292335)) (node (lf 125909316706469) (lf 5903651732698609958920) (lf 125909316706469) (lf 125909316706469)) (lf 3277117))) (node (node (node (lf 10268778629) (lf 3391859) (lf 10268778629) (lf 10268778629)) (node (lf 88859811120685952352403462) (lf 8486484153190006341676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 9150593986731289870426) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058063) (lf 675621313871790100) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812111379) (lf 14362001419) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 8412724202890844700724) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 1103509461450686476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 8560054952304818077732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 125352782102539) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 30239992635415) (lf 119860995244116) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195679) (lf 1103503966308384816) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 104459510792254) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 8265123213309972791320) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 9150666036628746534988) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 999873890375893000) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 1008889886529028120) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 8412679184486756958292) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 6124985642184786214924) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1253513) (lf 3375481) (lf 1253513) (lf 1253513)) (node (lf 15503646887) (lf 8486511174787770613804) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 8855473103149164445786) (lf 7449747535) (lf 7449747535)) (node (lf 131957436039342) (lf 8560009907512451268628) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 1008905281033994292) (lf 3154468903) (lf 3154468903)) (node (lf 122060220809366) (lf 1103478675661520916) (lf 122060220809366) (lf 122060220809366)) (node (lf 206716307161192) (lf 909817290588504100) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715631349911) (lf 136348502573176) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957927) (lf 131955623329876) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008928926708973774) (lf 134703731900490) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326231) (lf 999903577189777470) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 6715425585324827770924) (lf 6644097059) (lf 6644097059)) (node (lf 12027664488512300269574) (lf 1008922873220038740) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 6125012663782550487052) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828891648401540) (lf 10200743943) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416491657) (lf 8486322028001467220020) (lf 12416491657) (lf 12416491657)) (node (lf 12396716473473078771728) (lf 8855473108646722584676) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419314353) (lf 828753600967917590) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117108257235091) (lf 1106046) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565912) (lf 134702523695130) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140753864851676) (lf 855775193363628070) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10404368998033136959498) (lf 8486313005409049673752) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 136354072559706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490593) (lf 134703731048522) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195173) (lf 127550328864848) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 117659287601196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455107) (lf 8265123247394833252438) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7010528436916257636364) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1080958476085461003) (lf 1302663) (lf 1302663)) (node (lf 10994466657705893576714) (lf 8486421107193269551156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043744303020015894674) (lf 1117024657439916144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 999881586957287446) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 1117009264881107028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 1103486373316771876) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326211) (lf 101166881636400) (lf 3326211) (lf 3326211))) (node (node (lf 14832378005) (lf 131951596797976) (lf 14832378005) (lf 14832378005)) (node (lf 12752142506) (lf 15436071014) (lf 12752142506) (lf 12752142506)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331)) (lf 3244337))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 8855392013067104190508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495237412451287052) (lf 1026938371241181270) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929839) (lf 7453340366678639755276) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436088337) (lf 963870384875814966) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 963869283418030132) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 134699301928968) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 999900283084193824) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 119855223881739) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 116561923440716) (lf 3557072917) (lf 3557072917)) (node (lf 53332690001951) (lf 1103509463195516966) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 111063023157322) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 8855392002071987912728) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 981896877409255500) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 8560009900915381501960) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 8486529178191163850776) (lf 15100813471) (lf 15100813471)) (node (lf 14295867589) (lf 9150548947436481200212) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 7010429357724455305228) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 8855473077860397006892) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 1080983765792981082) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 1044936278552674324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 9150611980239078457396) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 134700107169812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 8781650068370359042084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094446217) (lf 7895981166252251250712) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505339063) (lf 123159664394326) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926440472734) (lf 134705745166440) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162395) (lf 8781650085962545086532) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8043591158634331406380) (lf 11476967587) (lf 11476967587)) (node (lf 15637979273) (lf 9150611997831264501844) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803301) (lf 693631313126834188) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 253963) (lf 981868290710913048) (lf 253963) (lf 253963)) (node (lf 15637881009) (lf 116560312827956) (lf 15637881009) (lf 15637881009)) (node (lf 6107619411) (lf 1117018059967381604) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731837104) (lf 8560081966206000955414) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268876933) (lf 1008918475777507404) (lf 10268876933) (lf 10268876933)) (node (lf 11216124826914795126800) (lf 125356540198966) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 1103478676466827296) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563509310) (lf 999890383050309670) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698111123) (lf 8412535036313332006936) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 15033253984) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668512) (lf 134705744511056) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211559) (lf 1071984262045827160) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 126455380754476) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300482) (lf 9150566962934502342742) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630361895557480490) (lf 765688908372852748) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695903) (lf 12080021515) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 918833288486420532) (lf 11611234467) (lf 11611234467)) (node (lf 48933972254741) (lf 1103466580228128776) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 738675007189975066) (lf 1859795) (lf 1859795))) (node (node (lf 118207768879251) (lf 1008923973335646294) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482931) (lf 9150593966940080570422) (lf 1482931) (lf 1482931)) (node (lf 1810651) (lf 1103503965503078436) (lf 1810651) (lf 1810651)) (node (lf 3383707) (lf 104465953390654) (lf 3383707) (lf 3383707))) (node (node (lf 120957017735308) (lf 7896125281440327368728) (lf 120957017735308) (lf 120957017735308)) (node (lf 434221) (lf 136355548954736) (lf 434221) (lf 434221)) (node (lf 55531981545509) (lf 5682272789415183171592) (lf 55531981545509) (lf 55531981545509)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 8265105209906579554348) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 1117010363385987158) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324327) (lf 909804095912099852) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 13691314252) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8265123228703135580212) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 855771896036704288) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233367) (lf 123152416636939) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296319140) (lf 125358016593996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364418639) (lf 1103509463463952426) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 127555697705040) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 8265105198911463276568) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 9150611993433217990732) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 6494019600652427411464) (lf 61029942616135) (lf 61029942616135)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 8855473066865280729112) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295801989) (lf 981901274113589332) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642343) (lf 666609716033650700) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 1116987273641803820) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 9150612004428334268512) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662138960) (lf 999880487445659668) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1220629) (lf 868359) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 1035926878798266420) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 1103469879702585366) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 882806693175001126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302635278484) (lf 8855211858086892765208) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018337) (lf 1103509464806129726) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 127550328864838) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 15570862216) (lf 9150621005030519259220) (lf 15570862216) (lf 15570862216)) (node (lf 16712016101) (lf 6272613637970259607564) (lf 16712016101) (lf 16712016101))) (node (node (lf 385055) (lf 83571944439832) (lf 385055) (lf 385055)) (node (lf 1044936280432230564) (lf 125356405981236) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14698586323) (lf 1080990361923174502) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 101165136805910) (lf 974931) (lf 974931))) (node (node (lf 12147925125) (lf 1117004866834595916) (lf 12147925125) (lf 12147925125)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224209946) (lf 134700912476192) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17248952545) (lf 8781650069469870669862) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111123) (lf 112160387203096) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 126459138850916) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 1103509466953613406) (lf 7181475939) (lf 7181475939)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 11543756844) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860593516738) (lf 1008923971389489238) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175177901) (lf 828759097855049740) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 8412670159695316156468) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 1103475376321282056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040053) (lf 101165405175834) (lf 2040053) (lf 2040053))) (node (node (lf 118209782145171) (lf 117656200593419) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 9150611981338590085174) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 134702523793446) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 107764488208452) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 8855355973274968883224) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 8265096220299510841420) (lf 69823216672799) (lf 69823216672799)) (node (lf 13134550210374361710628) (lf 675614716802023432) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408183))) (node (node (node (lf 1188959098322862084) (lf 3457393) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 9150548925446248644652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062962225558880396) (lf 8412724223781565628506) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438291535) (lf 8781650055176219508748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 792721505079361672) (lf 14227767307) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062946280693907596) (lf 8855419039062914973748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 1103478675124649996) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 1044923081460219936) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 123153758814219) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424395685918) (lf 1103492971191943216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227925) (lf 130854232637528) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 8855401009271242670104) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1035940072937799756) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 855758701897170952) (lf 65428391780423) (lf 65428391780423)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 83571340296216) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8412724220483030745172) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257893) (lf 8781316788803793485836) (lf 15638257893) (lf 15638257893))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 15637733513) (lf 100067638165556) (lf 15637733513) (lf 15637733513)) (node (lf 62127843418129) (lf 9150666047623862812768) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107185) (lf 720658409657204758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182836929063844724740) (lf 16643981319) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452267) (lf 9150666023434607001652) (lf 16040452267) (lf 16040452267)) (node (lf 53332287332377) (lf 134702523662358) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105565) (lf 101166210547750) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 7822230218754297856024) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 125358956118106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315872) (lf 16442392646) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 999910174259544138) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 8855256905078282829868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 116556689129556) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974505) (lf 828753600296828940) (lf 1974505) (lf 1974505))) (node (node (lf 1187975) (lf 954857684640038923) (lf 1187975) (lf 1187975)) (node (lf 1044936280432214152) (lf 136351522422836) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14430134467) (lf 1080990362862747750) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 855766398478565398) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230218758660702340) (lf 981901273039798283) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 8855392018564662329398) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253867210) (lf 1103473179177041956) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 101166478983210) (lf 3227907) (lf 3227907))) (node (node (lf 10403094669) (lf 123155503644696) (lf 10403094669) (lf 10403094669)) (node (lf 12819259563) (lf 15301853284) (lf 12819259563) (lf 12819259563)) (node (lf 15504023779) (lf 6272523563778688778248) (lf 15504023779) (lf 15504023779)) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 9150503889449974857772) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 8486529212276024311894) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994217999302828) (lf 909828289194442764) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2214731785) (lf 98965107228724) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 9150539922645040398388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364884) (lf 1103489669972656136) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 747685504442744864) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 119853881704459) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 100064014712886) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 1103492970520854566) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 12348751942) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 8265096191712208519192) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 8265105227498765598796) (lf 12819292319) (lf 12819292319)) (node (lf 128108474179749) (lf 828750301493461000) (lf 128108474179749) (lf 128108474179749)) (lf 3277119))) (node (node (node (lf 1122437) (lf 3424627) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 981879283881033772) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 1026940568922259546) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 8191029990041315360788) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 8486511179185817124916) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038389123694614) (lf 1103464382010146836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 8560081973902582349860) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929301) (lf 126452897923174) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162959) (lf 1103509463866605616) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 999903577189695550) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 8412697165899917639704) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1080976069211586636) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 1297089471455674384) (lf 8855446045267516456984) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 117111747289283) (lf 8486466160781729382484) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166999206) (lf 6272559594774731063308) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1080983764853407834) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 828753600833699860) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161191059) (lf 15033171979) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 8486529193584326639668) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553951382) (lf 134702523645972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 206716307161176) (lf 90165859713060) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094462601) (lf 6641602569237720039448) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 136353669906516) (lf 101717107957911) (lf 101717107957911)) (node (lf 8265145767599913156766) (lf 16443179088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408153) (lf 999903577189843006) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 98967589650476) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 8486529211176512684116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 6272586616372495335436) (lf 16712016103) (lf 16712016103))) (node (node (lf 139275) (lf 10201653272) (lf 139275) (lf 139275)) (node (lf 15637880997) (lf 8855256909476329340980) (lf 15637880997) (lf 15637880997)) (node (lf 1728595) (lf 9150621013826612281444) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 747680007421476886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925139) (lf 1032203) (lf 12147925139) (lf 12147925139)) (node (lf 1369121227842879504) (lf 117659958689846) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691900407449987498008) (lf 1103509462390210586) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 69826438225983) (lf 8560145025396877279270) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302683) (lf 8855247886883911794712) (lf 1302683) (lf 1302683)) (node (lf 12416639157) (lf 14630764634) (lf 12416639157) (lf 12416639157)) (node (lf 140752589668572) (lf 1103509465611436106) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227941) (lf 1044957166320730192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 119858310889516) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 120410416455883) (lf 8412697199984778100822) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 765688907164893196) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433735) (lf 1116987274648551468) (lf 1433735) (lf 1433735)) (node (lf 90068884478223274941366282) (lf 918833287144243252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1103458883646619656) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 1044917583902081046) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 116557293273172) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 8855401025763917086774) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 1103489671851704356) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 1071957878195994672) (lf 3449251) (lf 3449251))) (node (node (lf 14832377997) (lf 136349643374616) (lf 14832377997) (lf 14832377997)) (node (lf 12752142490) (lf 16107044970) (lf 12752142490) (lf 12752142490)) (node (lf 1035953273856082082) (lf 828743704423596040) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309873))) (node (node (node (lf 581639) (lf 3506539) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920055308) (lf 8855473100950141190230) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 7453367388276404027404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577771) (lf 8855401024664405458996) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106587207) (lf 1103503963624030216) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800679) (lf 1044936279357980704) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 1026943867054456839) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 117661435084876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 1103512761730449446) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 999910180299456586) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 9150539907251877609496) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 6272631650169745866760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 8855464059666025971736) (lf 10805780625) (lf 10805780625)) (node (lf 15369609413) (lf 963886876946251860) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 9150620983040286703660) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 1117012562812010586) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 855765298966937620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 15435874311) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 1026919679543509044) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 134700107235348) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284712) (lf 828755801064947750) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715631349897) (lf 8043555118842196099096) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107859607) (lf 125358687682646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1004422578034032798) (lf 134706147819630) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195163) (lf 111056043720774) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8855247897879028072492) (lf 12013838499) (lf 12013838499)) (node (lf 1900740) (lf 1026937271729553492) (lf 1900740) (lf 1900740)) (node (lf 16175145189) (lf 7453178237092054122508) (lf 16175145189) (lf 16175145189))) (node (node (lf 385035) (lf 1008889888475185176) (lf 385035) (lf 385035)) (node (lf 15637815433) (lf 117659824472116) (lf 15637815433) (lf 15637815433)) (node (lf 5839151171) (lf 125352782151780) (lf 5839151171) (lf 5839151171)) (node (lf 1153054011731804336) (lf 855785094336987158) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147957909) (lf 1008918473160097803) (lf 12147957909) (lf 12147957909)) (node (lf 1369155862660497424) (lf 126456051843126) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 50033349713947) (lf 134702523744288) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884026638398) (lf 1044926379995103270) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1794203) (lf 8855256894083166552088) (lf 1794203) (lf 1794203)) (node (lf 16711622839) (lf 131956428636256) (lf 16711622839) (lf 16711622839)) (node (lf 140752589652128) (lf 134705073340504) (lf 140752589652128) (lf 140752589652128)) (node (lf 3227943) (lf 8781695136252470034526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 11543593004) (lf 15369281699) (lf 15369281699)) (node (lf 113263389532354) (lf 981902374967394390) (lf 113263389532354) (lf 113263389532354)) (node (lf 13355938164155175485482) (lf 8191120057635816423436) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 918833289090400308) (lf 1695919) (lf 1695919)) (node (lf 11745452195) (lf 7896161325630509187124) (lf 11745452195) (lf 11745452195)) (node (lf 1531272257522516036) (lf 1103469878763061256) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 828753601236353050) (lf 1859763) (lf 1859763))) (node (node (lf 100615985504407) (lf 117654858416139) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 15101305045) (lf 1103509463061299236) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 1044939579503476798) (lf 3178761) (lf 3178761))) (node (node (lf 120956615032972) (lf 8265060162915189489688) (lf 120956615032972) (lf 120956615032972)) (node (lf 21206827052) (lf 16107159664) (lf 21206827052) (lf 21206827052)) (node (lf 57731139018789) (lf 5903633718300100444168) (lf 57731139018789) (lf 57731139018789)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 8486466138791496826924) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886822541) (lf 9150666042126304673878) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833839) (lf 909804096448970764) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715081) (lf 13690830859) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 8412697181293080428596) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 1103472078054785036) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 8191210140623480274976) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 1080987063388209163) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319124) (lf 126457528238156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105785658228184424664186958) (lf 134702523875376) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3293455) (lf 130854232637520) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 8412679151501408124952) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1035940071595622476) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 101164197216264) (lf 61029942616103) (lf 61029942616103)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 9150620972045170425880) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543813) (lf 8855419056655101018196) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642341) (lf 666609716570521612) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121270329483274) (lf 3359103) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15637815463) (lf 94566456573996) (lf 15637815463) (lf 15637815463)) (node (lf 130856783569098) (lf 1026943868799320160) (lf 130856783569098) (lf 130856783569098)) (node (lf 1657386792662138928) (lf 1071938082557329428) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46730922074131) (lf 868363) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 1080962874132480052) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348761) (lf 1103472078725873686) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410180968632) (lf 101166210400294) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828746454143238280) (lf 9150359763266782461976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322647) (lf 136353804124246) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 134703328460868) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 130849266401350) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 7822239236948668891180) (lf 15235080355) (lf 15235080355)) (node (lf 1900680) (lf 1035944470984310868) (lf 1900680) (lf 1900680)) (node (lf 1908965) (lf 7453205258689818394636) (lf 1908965) (lf 1908965))) (node (node (lf 647199) (lf 11543085063) (lf 647199) (lf 647199)) (node (lf 1044931881714614408) (lf 126455917625396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295916739) (lf 1117019159479009382) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 1044936278686892054) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 112159246762060) (lf 14295408773) (lf 14295408773)) (node (lf 16174686383) (lf 12214845494) (lf 16174686383) (lf 16174686383)) (node (lf 1558295504352788506) (lf 134700912541728) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 141303889133792) (lf 7453277332776530870314) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10805797013) (lf 116558433779736) (lf 10805797013) (lf 10805797013)) (node (lf 136901614280857) (lf 15301689444) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181492323) (lf 1103512766159634536) (lf 7181492323) (lf 7181492323)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 7896125292435443646508) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 8855446079352376918102) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 7453277316283856453644) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 98965107064884) (lf 2214731789) (lf 2214731789)) (node (lf 3288703019) (lf 8486457135990288580660) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522401300) (lf 1103478674856214536) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007269) (lf 101165405241370) (lf 2007269) (lf 2007269))) (node (node (lf 118209782210711) (lf 1008926172358901850) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8855473083357955145782) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 1103486373450989606) (lf 1810645) (lf 1810645)) (node (lf 3293449) (lf 107764488273988) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 9150503878454858579992) (lf 2214846487) (lf 2214846487)) (node (lf 1432179319744348190) (lf 8412670172889455689804) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1603336999258325028) (lf 8191029983444245594120) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 963864886713696300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097464460) (lf 1008926170412744794) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291503) (lf 5903633724897170210836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 9150566944242804670516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 134702523580428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 8560289137286418513952) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233353) (lf 1080989262411497483) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307680295) (lf 13691240524) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195735) (lf 134701986218032) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 1071978769453793374) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 9150548914451132366872) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064244931) (lf 1080976068272013388) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 999873890375745544) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 9150666008041444212760) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 8486511196778003169364) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 5682272791614206427148) (lf 15638257893) (lf 15638257893))) (node (node (lf 13758472325) (lf 3473791) (lf 13758472325) (lf 13758472325)) (node (lf 12416589989) (lf 7822239241346715402292) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502292496) (lf 1080987064327864416) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303419363561) (lf 8560009908611962896406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981044251920580612) (lf 16644104312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819226791) (lf 1080962875072053300) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 134700241453078) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007277) (lf 999900283486847014) (lf 2007277) (lf 2007277))) (node (node (lf 1270031589404983306) (lf 7896017195049270280216) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925142) (lf 126458467762266) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 134705073340486) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 999910174259609674) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 819749698637578284) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 9150666041026793046100) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040041) (lf 7453232280287582666764) (lf 2040041) (lf 2040041))) (node (node (lf 1302673) (lf 981879282806915083) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 12080627764) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1117019159881777254) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8191210135125922136086) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 1008922873824018516) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 999920078253867162) (lf 1103475378200330276) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3252619) (lf 909820589123387434) (lf 3252619) (lf 3252619))) (node (node (lf 14832328853) (lf 125354526933016) (lf 14832328853) (lf 14832328853)) (node (lf 12819259547) (lf 15435907174) (lf 12819259547) (lf 12819259547)) (node (lf 15369789635) (lf 6493884492663606050824) (lf 15369789635) (lf 15369789635)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 7896161321232462676012) (lf 15369412773) (lf 15369412773)) (node (lf 44535388872717) (lf 1026938369899003990) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 101164465651724) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 12214255623) (lf 3288473609) (lf 3288473609)) (node (lf 3288703013) (lf 954862085505450036) (lf 3288703013) (lf 3288703013)) (node (lf 1098995421161226388) (lf 134699301781512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523817079) (lf 855785095008075808) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551489900678) (lf 1080983764853276683) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187621) (lf 9150666024534118629430) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701915) (lf 134701315129382) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 127555697705030) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 8412670144302153367576) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 8412679180088710447180) (lf 105015575691422) (lf 105015575691422)) (node (lf 130307497435301) (lf 7010483398720960593928) (lf 130307497435301) (lf 130307497435301)) (lf 3309887))) (node (node (node (lf 10268844169) (lf 3473779) (lf 10268844169) (lf 10268844169)) (node (lf 12282290339) (lf 8855419034664868462636) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 8855464095949909688410) (lf 5436465227) (lf 5436465227)) (node (lf 131957436235982) (lf 8559964871516177481748) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3422773267) (lf 14630838362) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 1008905279691817012) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631447) (lf 1103469879568367636) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028512710705334) (lf 855785095276511268) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84122774184073) (lf 131948912394251) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 125358553464916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162911) (lf 134702926594110) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 1044939574134489150) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 981868290106933272) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953940565910645915652) (lf 1117004866230616140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 9150593950447406153752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 963886875604074580) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963174) (lf 6493920523659648335884) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 9150611975841031946284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 119855224012890) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 101165002522644) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 15301640199) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 1026919678201331764) (lf 7449468971) (lf 7449468971)) (node (lf 135254360342678) (lf 1103489670777962516) (lf 135254360342678) (lf 135254360342678)) (node (lf 206716307046488) (lf 999889283538681892) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 88520954912905) (lf 94568200896536) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091751) (lf 14228111444) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708973726) (lf 16443179096) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3490073) (lf 8781695118660283990078) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3293529) (lf 1597575) (lf 1597575)) (node (lf 87650737709102135901454371) (lf 7822230229749414133804) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736550504854511622) (lf 1026937270387376212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712016103) (lf 828747003226963980) (lf 16712016103) (lf 16712016103))) (node (node (lf 253969) (lf 10200743947) (lf 253969) (lf 253969)) (node (lf 15637717129) (lf 819754096684089396) (lf 15637717129) (lf 15637717129)) (node (lf 5839167571) (lf 1035953267077333092) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 8560036930209727168534) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14295408787) (lf 954875280248963148) (lf 14295408787) (lf 14295408787)) (node (lf 1369155862660497452) (lf 119858981978166) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1794139) (lf 1103472079396962336) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640414) (lf 8781505954281794551846) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698143899) (lf 9150395792063801491480) (lf 14698143899) (lf 14698143899)) (node (lf 101717107974297) (lf 125359358771296) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095008) (lf 16442392656) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260709) (lf 1044957166320730200) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 123156845821996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 981902373625217110) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 7453250294686092181516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 12080021511) (lf 1695879) (lf 1695879)) (node (lf 10994736874783047434250) (lf 8855355988668131672116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369477) (lf 1103463281693196296) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 1071939182068957206) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 116556688949259) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11289650596080848748562) (lf 9150548930943806783542) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14832853205) (lf 134701180829732) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 1044931877553242160) (lf 3482023) (lf 3482023))) (node (node (lf 87971266199692) (lf 10201579544) (lf 87971266199692) (lf 87971266199692)) (node (lf 12752076954) (lf 16643981418) (lf 12752076954) (lf 12752076954)) (node (lf 1876069) (lf 666607517547266056) (lf 1876069) (lf 1876069)) (lf 3326257))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 954857687458938924) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886871749) (lf 9150621006130030886998) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 909804095509413900) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 9150548929844295155764) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106587159) (lf 1103509461182251016) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 1071957877122252832) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346069) (lf 1035951068658057312) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973740197) (lf 119860458373196) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451407) (lf 1103478677137915946) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 12348751952) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 954846692342661144) (lf 10805829787) (lf 10805829787)) (node (lf 5570617411) (lf 8486529206778466173004) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041038983332) (lf 6493992579054663139336) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 15100813465) (lf 9150611964845915668504) (lf 15100813465) (lf 15100813465)) (node (lf 13758931077) (lf 8265123246295321624660) (lf 13758931077) (lf 13758931077)) (node (lf 62129454243941) (lf 666609715362562060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637733541) (lf 1035922480751755308) (lf 15637733541) (lf 15637733541)) (node (lf 14966972619) (lf 8486529217773582450784) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 999880487445512212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 8855473082258443518004) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 1103509461987557396) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 828759099599880230) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6789122479188201341064) (lf 8264916047727113371672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 126458199326806) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 134702925660222) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 999910174259494982) (lf 3244315) (lf 3244315)))) (node (node (node (lf 873787397950718084) (lf 3440987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 9150395803058917769260) (lf 15235063971) (lf 15235063971)) (node (lf 1605768) (lf 1035944469642133588) (lf 1605768) (lf 1605768)) (node (lf 16175145189) (lf 8191048000041778364428) (lf 16175145189) (lf 16175145189))) (node (node (lf 647179) (lf 1008889885857349643) (lf 647179) (lf 647179)) (node (lf 15637880969) (lf 119858847760436) (lf 15637880969) (lf 15637880969)) (node (lf 5839151123) (lf 1080989263351119972) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011597586608) (lf 882806692101259286) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295441557) (lf 1026932871938015243) (lf 14295441557) (lf 14295441557)) (node (lf 1369155862660481040) (lf 12214681654) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1558297154224275530) (lf 134700912394272) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17249018097) (lf 1071947978161979430) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579283) (lf 9150404799263056248856) (lf 10671579283) (lf 10671579283)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 134705744511064) (lf 1859683) (lf 1859683)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 131952938975276) (lf 99517413499043) (lf 99517413499043)) (node (lf 119860593524939) (lf 8412724221582542372950) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175177957) (lf 8560054939110678544396) (lf 16175177957) (lf 16175177957))) (node (node (lf 927837191354318982) (lf 981883683873701940) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95669055742114) (lf 8043735278220454035508) (lf 95669055742114) (lf 95669055742114)) (node (lf 1531272257522515988) (lf 1103472077786349576) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 7453250302382673575962) (lf 1728691) (lf 1728691))) (node (node (lf 118208171548823) (lf 1117010364392734806) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 1026920777712959542) (lf 12148170899) (lf 12148170899)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 1071961177267748926) (lf 3211529) (lf 3211529))) (node (node (lf 120957017686156) (lf 8412634115505134338072) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564735) (lf 16644030584) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339076) (lf 828744803935240200) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506485))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 963864885371519020) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464516) (lf 1080981566769725526) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324303) (lf 8191264172823892541452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456905) (lf 14227767303) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 8486484157588052852788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470487) (lf 1103473177566429196) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986667575) (lf 1044923081460154400) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 1117015861950873696) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098977826827436180) (lf 13691076684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105784551419033653416149022) (lf 1103486374122078256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 122058139484248) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 8486466127796380549144) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8855473095452583051340) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 101164197281800) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1035911485635477528) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 9150566961834990714964) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621357445551800420) (lf 8191020978444014092300) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 12416508041) (lf 9150666019036560490540) (lf 12416508041) (lf 12416508041)) (node (lf 62128917192783) (lf 1035951068054077536) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792259289136) (lf 828750302432985110) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46730922074117) (lf 16107233392) (lf 46730922074117) (lf 46730922074117)) (node (lf 11745452199) (lf 1116991671688314932) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882073) (lf 1103473178237517846) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 909828290939273254) (lf 2105589) (lf 2105589))) (node (node (lf 828750302635278472) (lf 774702707247513624) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135801968320663) (lf 14362329174) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287299617) (lf 134703730999366) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 1044957166320730182) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 7896026213243641315372) (lf 12013887651) (lf 12013887651)) (node (lf 15570862216) (lf 1080980466318524500) (lf 15570862216) (lf 15570862216)) (node (lf 16712081641) (lf 738667310608580620) (lf 16712081641) (lf 16712081641))) (node (node (lf 647215) (lf 11543830572) (lf 647215) (lf 647215)) (node (lf 1044936279761125512) (lf 12080463924) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295916691) (lf 126452293779558) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 1071957876451164182) (lf 811059) (lf 811059))) (node (node (lf 14295670933) (lf 112158642372619) (lf 14295670933) (lf 14295670933)) (node (lf 11879686289) (lf 9150503894947532996662) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 1103503965234642976) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 8560081977201117233194) (lf 3187075) (lf 3187075))) (node (node (lf 10805797005) (lf 117657945423896) (lf 10805797005) (lf 10805797005)) (node (lf 16711622809) (lf 131956697071716) (lf 16711622809) (lf 16711622809)) (node (lf 7181459523) (lf 5460866824533992112136) (lf 7181459523) (lf 7181459523)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 8043699245025388494892) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 9150593984532266614870) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 8560081960708442816524) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 1080962875676033076) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 954862084163272756) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 134702523547656) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 999883785980543002) (lf 2007253) (lf 2007253))) (node (node (lf 6715326495144419672198) (lf 1008926169741606923) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466531) (lf 1035927978309894198) (lf 1466531) (lf 1466531)) (node (lf 1810637) (lf 1103489671985922086) (lf 1810637) (lf 1810637)) (node (lf 3326217) (lf 999906881764573252) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 918817895323631640) (lf 4228128799) (lf 4228128799)) (node (lf 1432213954964602910) (lf 9150539935839179931724) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1603338648727093284) (lf 8559964864919107715080) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178813))) (node (node (node (lf 1188963496839159814) (lf 3359091) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 8265123224305089069100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854107422429315212) (lf 8855446081551400173658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 828744804740546580) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 981883683269722164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 134699570298892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 828753601907441700) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573015638421454868) (lf 1117018060974129252) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638307680279) (lf 117661971955796) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025195727) (lf 134701986283568) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326229) (lf 1071984267011932264) (lf 3326229) (lf 3326229))) (node (node (lf 14966579351) (lf 963853891597418520) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 112158642618444) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 1044909887320539144) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1080947481909264408) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 8855446078252865290324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803303) (lf 6272568601973985820684) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 7896026217641687826484) (lf 11879620745) (lf 11879620745)) (node (lf 12396716465226540220432) (lf 1117015861346893920) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192074417) (lf 828752501456273430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981059645083369476) (lf 16643981323) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16040452263) (lf 1116991672091082804) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 1103509462121775126) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007261) (lf 1044936279760633894) (lf 2007261) (lf 2007261))) (node (node (lf 10404368998033136959498) (lf 8264952076524132401176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 14630600794) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401054597152) (lf 134705744511046) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326241) (lf 1071967769371279434) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 112161729380396) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1080980467258097748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 8191102043237306908684) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 58827026571307) (lf 8043699249423435006004) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569923) (lf 1117024657037197418) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 82469278236694) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 116555346771979) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328720) (lf 954863185017077814) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253801626) (lf 1103478676735262756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260675) (lf 8191264189316566958122) (lf 3260675) (lf 3260675))) (node (node (lf 14832328845) (lf 126454038577176) (lf 14832328845) (lf 14832328845)) (node (lf 12819194011) (lf 131956831289446) (lf 12819194011) (lf 12819194011)) (node (lf 15369789603) (lf 7453115184498247565320) (lf 15369789603) (lf 15369789603)) (lf 3178801))) (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 8265096202707324796972) (lf 15369281669) (lf 15369281669)) (node (lf 1495239061920104516) (lf 8855464093750886432854) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929895) (lf 101164465717260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 12214919222) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 8043744285419708792884) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 1103492968507588616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 101165807829024) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 1117012563415990362) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187605) (lf 1080963974583681078) (lf 3557187605) (lf 3557187605)) (node (lf 53332690001999) (lf 134701315194918) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 130854232637510) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 8486457120597125791768) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 963882477557563468) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 720650712538939400) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935))) (node (node (node (lf 10268844169) (lf 3506547) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 9150566939844758159404) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (node (lf 131957436235950) (lf 828750302298767380) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 14630469643) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8855446060660679245876) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068439) (lf 1103472078591655956) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 101166076264484) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 1117024658043895920) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 126458065109076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099727) (lf 134703329247300) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 1071961172301365310) (lf 3277079) (lf 3277079))) (node (node (lf 53328528744465) (lf 8412724187497681911832) (lf 53328528744465) (lf 53328528744465)) (node (lf 13758931139) (lf 8043744303011894837332) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941351) (lf 5903624713299868942348) (lf 135805726941351) (lf 135805726941351)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p41597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c13940b98ed602e2888c8030939443e07c819ca21b0cd4067510b81de033a3bac8690ee94426347849ea20f18ec3575105866e033a881c7eb0e9944063c687eca1ff0eac1cd50fd8c52181a623cc8718ea1584623507fa0fe02e282dc30320b543ee0ba82028ff322443fc5081861e033a3f7c33b019d1da605c908102851d9605c87650ed2223c440874d0fde01c40048422a1b702e43b28769111e22043a687ef21b6108a87cc06b0622033a87bc0772147428c10350f583ba021c87a478186f61e0287ac0fb06f64272879c0a108f143c60198092a1df0374242873ca11b11f402f908ca1db017c21250eb81721d944478803093d418e83180b8a1d3017c00480708edf1dbc05c50dd80be4372873c6210c01439602f81690285438e2ca8fd8a1c34284403473d80be1cf285cc1692171437e3b280b88ea31d4444087c30659437605c8765111e1d34039505da0ba09ca86dc00900e521e644988790d75434602f90d0a1b342843e1487390e601da86bc16921ab036c869c05f00ed434601b806ea10f05a406d82fd0f0141ae02f803900e11ec62ca84a28f03017c3c0883d0f6209c4009800720d51e0602f87550f02421a83fd07f04ed1f6e43487daa0db02e48368206a19f1df43c747bd907a1ef2866c3150d0d1f9e44087e6a19708ac17950c981fe42923fac7df0fe91d9e3b380b8a0e702e4839819c9fb302e42518fd90ec9431e18a86a4a18b100c7ea50c3a1460802860c05f01a6023c03890bfa1421d7285ec0fb028142ee255855b0a610b0e04482c2a173017c06d81d50402050485bc77d0f3542d640587df0ec542ce3de883d0ec14136254851d20991d263a48814908b21142cd50b18dba1c0a857c899105b224c41648879112221a3b6c76d017142b640f8849113d203e449880ea1571b9c2b0872aa15318447e64895912e225482250a789261622852c06903ea0e240ab47b5911e1ed23d6c8810f59428e3cd90a191021d4284fc1690401427603080b92102051a3adc8910eb5426e7dd884aa1331744832c6bb20ca212a84bc7ab211f22443db507fa0fe1eb283dc063211d2a2e3308a8a8f53014c0514741808e01240e647378f521ec439b87410e9a1fcc83d50958ed202e239ec0b90eca1da439b873d0e9a1fbc83dd07b00e5424e44087eea1231ec441e87f2a11f087c139508d87ca1092845c3e509e610a2545ca8b152219ac54c508981f641f2843c06f000a0502195c32b017142163ad908391221f0283ed07d01711df6440877ca1031df483fc8810ed141f63b58ff502810cae3b6832b0f8b1d043e2507b801210923bcc88f0ef141e60378873817221cc3a6479190d21e4283bcffd0649419e83387a8a0eb223c3d4478d91221e323f5c88f0fd5067e0cf80b920e71e344488766a0e303848375063a0c61db2837c201017241b643987968f5f03fc0ab477f8efe21a43d7506b828201bc834c77920cf223c3a6477191221dc2832c89710ed418e13890618e821ec282fc89910bf224c42f505d8f6202e43a0876ca0b7087c1385059864a02e43df8873911e1d923a3c74710e5415e36e87291f7b3ef43804fc18dba3f0282ac6270c05414e36b840b0aa61362828c6d70e21413e36986250e194136267904b902a1c143a4c74911191d2e3a58894a09305441cf5047813211e2822c6dd0e551f3644987cca0871b64821474b8e96220c382504386920db2820c0cd0b15406e369872f203540fe36e8704a07b1b4c1d7863d0e2540ee7f7802ea073204426750358da612c481a50378dd21caa1dac12d076940d609b84da8fa3225c3e843b58da60d2c1da836ca06718dc35250318b3240be4078893108540b61069028a05707ec814c12f0391409e2558530a04b1b5c2588555025e136a811c0830869408609f837c90f721ec35d4811911220423c3c7490f0d407e406882b912e20aa80ec82b112e220a80dc61f0e191f5636986370e191d163a287d506f940664068819912e206280bc3c5078e0d5c16750158d321c8a809c02900561712808c557013208440e5500f84720c6c167500d8dde1454805c13f09ed402618b82cea00f154c32a841708dd40162cc8845910e222442250038daa177c39084d8a003129c266422d845a08ac1e44fff878a0f241158fdb86320b3a5f4c47f0d223f6a5f3cbe717d2183c30a8bf097d32fe43088bee97cf2fac5f4861317cd1c5639887148003001c00082fd04e60ca47fec7a9111e1efa7fdc0bd018216227fcc009000a000423f84ed0846050c7fbc7f11feb21a43bf4ff386960daa7f8c0c7005d3fbe116822f0da13fb624784529fd71bcc2c14fe98d4a1abc18a8fe78926033a749c54f08e93a3e36286cb0a0939ee7498e7b09da3a3a7edc0090002108c7ed849e9fcb1bc438944a188fa128241ac88f10693f8e2a784789fc31b4c38a4fdf81e20cfa7eec49d1fb71fac7ecc88f10053f5e18a86848a13142436385028b0f1b6412e85e68b07161c06585829fab099c129802e9fa71b8c28f87049fa3155c3914fcf887619227e6c7030ba23f2e442884d912621327e4c54f0e453f1e141839e9f8b10ec29a4fc3820a043c0e44fc18e063efe3948fbd91063eee44b88949f731b8428b87049f6f1b1c3608731075e1c427dac6e30e093ece25a84b7005d3ec61188317050d3ebe2ad84ab0a5d) (q (ReplayFast.packedGroup 6 0x47fe8ff8648a42f104427052158a3a1c12909c0f10b4a07b47f452118e661c8a907c0830331483639985aca4172044266520990b2192a903c4b109b548162ac9044a407105c2f246498cc21922900c54b23ed47fe41f87faa3fb203c2b091fb908616628fcc6fb02a214128fbc1ad0a79400e2089002a3eb155426c51f38aba14ca8f8c083086d40e681c882ea3df1f5c40251ed910a1c128f5c25506dd47a609a84dea3cf16fc2de802ea3cb146426683f708f11fbe19987eea3c7084410580cea3c304dc1b751df825e136a8eec25d06d5476e3ff8830a3b30d2c1e151d78636475611582cea3a7022c04291cca3a3022c04491c4a39f221c43051cd893211828e5d0bb239320bc8e3c8870e0947162d9864aa38704dc26d51c1895214d28dfc0630fe6424c8309095001e09ca8dec0e9019d46ee2a48540a373113c22983eb1fc546de3ad87eca36b0f948d9c4252363440c03951af81ba01ca8d6c7dd07a946ae2a881cea35300e42128e71a20601c2733ce710bea399a894c1072251469e2bf84b90a75469632c84768b57030405f86828b4f16ac38d85a6a2cb023c8b28202a34707bc0bf8156a343075c037519f83c20dec0a0519d8332055a8cdc0d9007e11740495063810e018c18481dd20c53e6e0f482149f1f07ac10a4f8d9f1e12042448f8c9f1f3e6c23f8f8ea333155439151978fea108a839c089060a41ca8cad06704e5464e25884d8a323216c417852ea31f0864868918da0ce09c28c5c34906d546262408848a30f01a40fa80cea30b00cc22e8071230742fc04851818eae45fe40584a2a2fb07dc0ab511980d244628bdc0d3006601c28bcc307212945de3288722a2eb07740ce517386e60f728b8c3dd06a20f228b7c1f91fcd45b62589052a2d7165c24e516987c2108a8b3c0ff02bd45963ad8798a2c709cc00b8424a2c3124c89f4fe786423f9a3b0c2db0ec1457e22e8090a2bb046c1e5808e8eff165c10142798efe09e28adc14322b33fd439f5157817e02f41ee50b78b2613ac10190b702854536071914ca2ab13cc0a35153805209a28a8c125049600ba8a7c4cb023945362cb906ca29707e487651498066023a8a3cfef04d1451601b8072a287176c15c51418db21b4c1dc513f86421a1289ec3e1084944ee0fa913981fe055a893c5b11f99446e10a8551039944263d68806a1ef207c35d50f58e9a434a3b0c03d04360b143de8761011d43c61f783ed0da143be0ef8848a1db0c841ee50e581ba0bec01b82d304360b1482e87b8a1bf1cbc7f050c1908e1662848c3a102b1422e047905d0eb9421e830875500e541fe0b090d287431bec1cd439987321b241d047dba12210923ddc7bb0fb60f5282ed0a100e501de02f807697d3017c87b489780c64172449c06320fd22460729108911f022c877473780ca1cda444c0df09391ec624087b091030bfc196487f861243d243ec487211521ee04290c090ef03945f4487583aa4392435c1d5210d21a623f90ec90cf0214878407380be01ca03ac05f00e901c602f8070833b021c0ce427180c609c2049c08501250b1604482c48347021c0d1442580ca1092047c085011d1106045844088470194211442980ca10a2213c065084d09d6031827484f3018c13c427780c609da0a3c061028d050e0308142828b01840a2414180c2050221fc08b087d02460428090812b021404a42c781120b1a0d0c0870341218e369912690bb060c88d485b911221ea40ec8891039213e444884e8ffb224c3fe473b91021cea411c88110451e9644087a48ee722043b94849911e437a3fbc88f10cd1f8644787f68f131f843c448479092211a419c8491065207e424881e902b212440a48019092200242cc87510c5215643a88588fff21d43ff485190ea21423d0c8970f41089e44b8226907f225c42e483d912e21523efc7df10b520ee3ef883e90531f7c414480b8fbe202a3f4c7df0fd10d1e41e8346904b20f4435474390d21d0a3f2c86910751f6643488248f3b21a43ce473991221ce23ebc8910fc91e8e44887a28d7721fc35d47c990fa1aea3d0c8770d750f363eb83cc8e871f641e643478f920d1a113c7a1044d00663a180188e7f1cfc00c473b8e76006239cc739003101be06d805f00dd416e031905aa05b1554816513783a6443a89ac6f1209d40d62aa9034a0a31bcc82851338e5e1f5238ac6d30e293f963698fe48bc31b542f0436f8db20dba143c06b050d1c36369870c89b71b5c26d415780d2055a0aec06902b9057e034815e82b701a40ad415980d205622efc6d50bbd179e36a85e68bc71b542f145e58daa1792270c6d709c1137636b84dc89b31b5c26c44df8dae137a1b6c6d906d90dc636c837086d71b641b5470f8da61c3a389c6d30e251c463698710a19305fc864501b8de2406a7f9c6d91fe53ec60358fb0a26318a4301512f80d207a40c1815680df430c03747af83d201a40bd87aea21f021c88750f78b2e43da896c7350e4544ae3cd8200a25301a40f4818102ad449e379870ca1070bfc07083248f6f420c3db50bd83ba018c1bd90bc80ef037403b51258b12162c25c85408fbb20f43ee51238ac229a2890c7590f17223c3c5511f810a035c16f803d011d4476015841ea23701ac0f4838d02ad44660f480cea22f00b420f511582920442889c31b0d0d1dae34884a284e7) (ReplayFast.packedGroup 6 0x5a48518070a7b30b7c04953d791161c1a9eac56f10761e0a9e9c21904e14f4633285f6a79f01a474753cd8d9e4f2e364850aa7931b8438253c7843e225a83dc30320f54f1644a90b0a7871e8c3e053c18ca61c8a9dfc1ad270d088e85190d08443088c11087a0a77b1c049ddc7a111054ee63f890931fea42540068142a76f16ec2f053b58d961b1428353b38db23f42304c3090f01181630486c50c094ec636e8726a75f196487953ad84324e2a977c8450e0d25de0ed92ee918b231446c824112ed4eae423859a9b8b030c05d8161042a37128d9c017000e46ca0c7c1fb031d4ea632785dea74f16c42e74dc580d2019c6e253a58e9a1fac21151b7a36e02429d1c6570e454e8608c84d4a73f019c8d4c63d08693e661f091a89f2f43641944e7f818e030c034858b1cfe16226fcc3cf074537d603484b10a0d375603480671bf237542768df49e6718f43894f31818e030c034858b0b121bcc73fc4b90a0d373e6f7816b1b9d371673f8f311b8a01a403381631b9d3cc60348e7f00ce376a73fce7f02d205bc73b4e7f9cfe059474b4f299f2e3cc479485eb1e653e5e9cf8f970bda3e629cfc5ef0bea3eb293ed27d10814306860889ea73b152c0d681c8a737152c391539989ee4e5e80c84cca72b01ac9c9c5bb0c0d4e46253938f203240329c7c11924e54e363a987f121d343a4211538b85fa225a39bc73704e54e2636586cf04754e1e1a883c4a70b08649c1c30b04e54e068fa813aa0bb127482e8806a6ff030405f8686a6fb11a4859c3eb0895067616b937d033a001400990b2a6fb1e4c3c887bd0ebe0b0c003808ea6f714ac0d150b385f642ca9bcc1db01f6051a9bbc4bb26eb0fcc368537381760fac02b802e8d5b05ec0ac46a98d521c6435651a78a9211148d3537189220fcc226536fa3c6499a9b6c85910614dae0ac83a2a6d301a40675367910a21342e753658dbe1c029b1c4b126c31bec368535f8dea4d761d687108d6f1adc1b2535b8b66173a1d3c3a720854d660f592aaa6af15749ab86b50d66191482f8726a6af15749459346a6ab1b7438053538e42072c0e4804f01454cde2dd9336a6a32004429534f8df614029a6c661269716cc91e8644a6930d3c094836ea68f157429753458cbe16d432253438cb20284179534188061054017511d803a447299fcf0d1e2e190c790533d909e21c28cad19500e54cee04182baa673206427b53378c36177a99ac113099d4cce31c870ea4170fdc90553318106065a997c3f9265b1aec995c81509994ca621d8faea64f155c23a532581064c8e3148432a643044c0e6531f8dee141a98ec54d240d209633b88250ed94c6e2d985d0a6331b341b753178dc6413298ac43b0c894c4e21d852ea623146c987c4a9099d40863779020a61b129c28884cea61710ec325530989661502983c89f108e16728dac48523691d163a2889aa60b15742985303806601c485f8866a6031bcc38852ff90b6226a97ed06b25f741a40a052f98e2e4bde11b82390da14bd638b835725e71b4411c83c8a5e3022417d876ca5df03ec3b452ed8116121c42452eb8612079484a52e98432090a973c0eb05c6028a972c6e50e514a7e078929e88cf153c2338722a5c703c4970c1ed019d225644a8882a5bf12a429852d58c2a175c961cfcb0e054a6696a92c307720d2c0f5821507ba0c641e481b5253210d296ec0690a114b6e25c91f6a387154425891c2a5b316cc2ea52d788b2115c70652d5a5860ee41a581eb054a0dbc0da924707914b4e8e78646a5a31a54967c74711154b36442880f099d4b2e4088860969f16c42da8b4ea58707ac96152c99ce2108a963ce1502da37ea94cc2a306de4a62962d0af0a614b0e10a92c18e624aea95fc0e91c254af623f91b1084d4aee37992aea57300cc22c8090a56f17d421352b58a5610fa859c2d721654ace02a813aa167023c85982c2a5631cc4957c63d0e194ab60ed80fb0339453e021914ea5570c6406752a9806a4a9e06f8070a54b03dc07d8dfca547460403852a18e721d3a94fc1eb019d4a7601a80708ed301843b4529b80b200ba94cc3b90de61cc4157870ca52f170437c86d08f6f0bec19287b705854a5624585eb084942168428328865b1a3c196529383de041c0af52918dea0ea4388528f8c8e4a361e782bd07854a2e419889f1062216433086450d621c9a944c3bd22e14a1e07580a2a50b159c3378726a507155c05081cea503124c7eb527fa4e61584406927d9f761c9a93dc73124f3154493bc20f0b5949d62d885d0a4e7129c28684cea4d3129c93450998b624262938c50d24df1584855926d8b3649ae423889ea4d3143485584cf1022226a933c5510b5149961d9836ca4c704b41b6526184aa0daa92fc12d07620db292ec54d0e45496e2aa84daa4b3153426c52578dba413292ac4b90a79494e3308728a4a310342ef524f879e42aa926c40b09c1492e26c86cb0bbd49262599052a48f0c641ee52458aee1132921c4b309b149062498684a47f183491ec5cf2477213c430523981420bda91bc72f0e4548d638686c50bc148ce41887ff08c548c62ae859aa45f151c25984daa45b203c42685cf0d6a1332915c4a7101e1332914c4b309bd489e131836ea44b18b42ef522386960dba910c5490142487e0d681cca43b1974393521b8df6142a90cc6fb0739))) (q (ReplayFast.packedGroup 6 0x12a49a3549389524d1c36e9492a93b00bc1ac949b897a1b4280fc4a9203e4702a4ccaf115fa2c5c58c84a90a324d1c80fd01f0999525e25e949582a6486a91bc6d3246d524e80e8702a92320ac8e052098b664824418548fa0961352a46c51909a9459e8b38196a91702842a48445088e0b240d682cb2442219c0e5853d020a1ab436386cf078a07aca45801b00d6521c09d548b805e3cd402a82f6a913032410a548787ba06241cf54858cbe30d2a41c8950e0919362da866b0c99520633086151f7951fe2b0859aa8fb444c34e8606a8f708ac2f25479a6aa1c043708ae8a8ef20544469354a8eb10342f254738c3a1782a38c66120ad51be2078478a8db1d2c855546b90b251a644e8728a8cf221c858546586c63f32a31c66525c951860f380cea8bf18bc2f0545d8bde3ef2a2dc88526a951668e79364a8af09642f3523ba4761742a2ac6dd1f99514e4428700a8a318a4302544f8c5e179aa21c31b0d4d50e60418190a7fb144c4ec4d37a7fa16442cb8d36a86b0c6c34154338636188434354118a3214345734aa7a6aa3ed455353fd9a6a16546d653e795762adc5598abd26aa16cc8e7864aa7b3146428d89a6a0bb037c82e419d85fe06728b2c0d522c946760fb919ca2a3096c8a850b783b242da839c1dd20e52fa606f8be8a7a3037ca0353678c224d9a9d7c6e527a14e3606f938c865b039419652eb80c64baa87dc0db21f549fe373927ea57b037c95e537b890622429b1c6e128214d5e0788f9aa5b700f49ec52b78cc24d5a94fc1df26f5468e36b9362a30b122c95b515f81b2457a79ac313253d395639986ae9c8b19443574e2381b246123d8c0e30f612206070888090fb019443e49758a963cd24a0c547287110fe23e843e91f307cc9fe48c180764f9a45ec557275d1ab60f486ac9177183c93a48678a964b6a400c107234511860698866874f1cc498042ed825a0e9a172c8c32896028a057c8f91196022c04288bb11820bb445e8e6f128250d404280890116391ca1980a5015e02b4168865705ca25d472a91d1065221943e388011016118425185911cd925064658653288522f646588f9128250d446588f911762504176943308aa1c840428089117a388c2488e45010a0224728944f014a00440018085011201cc3a6863b0fd64a547274e2385da1c84465943308aa22ec47c8941117a512422748bd810e021480491f7019a1244167802d047211440d6853d1c4638c471586c7117947de227844d07e247daa27cdbb1c82513615482af0d51512e00f80211e7f0b3c066844c9e7b17d439b42ed919623e445d944b11820bb4a214f35835a14fa176d433014a02bc056808b010a022416886570ca60bb417489751e7e3cd48e88865065220043e384611016128c2c88f3ca897232c47c88bb28661154a2580c1089e025c4619448a89750cc22a89410146007c0108451089a033416794498e42511e0d6897d8a7a1b3c1e4495d8c7610c24a0c653123123061e588c0918702fc06082cf005a113245dc8f91196156445d48bf89260c6c06748bd8bea182c48848bb87962304a198721010e022c04289411186193c45f91d110ca200441984630a660fdc1fc88bd248622ea4a0d4330e42021c04580850cae194c4ba91d110ca200441984630a660fdc1fc895d24862502460c97d0ca62302a22c4990b3123e647c88caa8870f2c45c48f991f224524a6c08b129a3ebc4ad54418d920f0aa1fd42d28771d247dc49798dc2412ca1648f9a8660f2c45c865712f2219440091d3287650cc1e588b90cae25e4432880123a6216444e8833010e022c2ac89250a661984393890511fe1b9c2ba88f892f3022c04491d10c9225e2a1ec8870e0550eea1b8904a87306b4a0254378e421c642d254358796230aa19c3cb11721964476543186a20e6aa17c3b71fc150b608c930c8a07140c9a787aea85747247d7542989b21b1c38647658eca000c00892c8a84f473c3825425a36609d2a11c6cd0c0d508606e8736a83f05bc01a91a0a83b0d2c1e2516782ba459c0cc541b85a6420aa0cc491282f0c6c3404737a3661cdaa0ac49303f21622a09c3f925b1504628784a709f1503e2a684daa81b1bac37086e71979274e50689d307f2278aa05c82f1066213c44f85d10d621caaa04c3c905c23ffa43dc03310f53f9e03380e71fcd501e2cb84a2a80b12cc29e54038da243c4a00c5c3005d3ef636e8fbd0e4d10fe1f18457087d4ffe10791e30af60562804c23120114ff624785390b11429608390a4a7f715449fcc73327810e5e3028601072e1bdc0af467f83ea0f7233ec67d019a19fa7ecc2ff01ca1a447ec51ef88ba00fc06c847f07c247bc8b487ed21261f5c40383fb0a3612728f7c45d007e0364288851507f647bc24e53f78a22145428b8c20a6cf1b7c2d893670e05252e4a5893d0a2624e24a5c5190a1e252a9fac5b10c223cc69dd8702915b22b4034850d0a3222a44588f310a114e0e2fa9382a7e71cc439153f18d821af428553ef89521332978c74b0e4d1ef616187bd25e14fb60f193eb89e6050a974c2df04320bf49f5875d0f4a1eb4974827106b60dcc1dc53eb85be023a9f4c54908e9428e0ea80db21454f9e06a8090a7cb1bec1d153e38aaa481a9f0c11d0ee61e3a9efc6cb09bd00664058018a7bb01ac9edc6f70c0d21ae1bd886aa147) (q (ReplayFast.packedGroup 6 0x8e4115945e92fb54144be552d86720bc2a95c61126c954a61418606a8834d3c9e5d3cb0a020f74a2055038672540aa93c66b156954962e78fcb26a9548e40a84d4aa431b845cb551fa8260ce411e82f0a8b748b4a2d45c587e61712a8ec02b0c5a4d042ef85e707e60994017551b8b7618642f0551987e60fac912551789221aaaa8ad3410bbd544e26081b30a79544630887028c3f187ca55550f86721abaa86c3f92001542e1a89296aa131b3c1e25507885a013421a497d8a9606b429e897d0d8213041f882cb0e46113439980c101963fc404d81cd039604ac10a55058a92053ca23550384b20bc29e5d50303e207d49e583c8aa070f0c1e386c903de142aa7fc4a9173553f65d28faf172d53ee1f8810f1fe2114aa7bc6f70c1553ce31e842ca9df3ecc26c84db07d6049c01754e78aca14baa57c2cb24924d1ca6194aea9c3183419c86a8a987154c20c809f08f152fe06583dca95f3ecc829501da03a14d2a45c561188951a61f584d8a7e7154c20c91e8a42b1b748e351fb819a114a648c82d23f5323e015802102752b4e25480a1154314648f28706829f522c15e8439029e323c5698aa119222e0c5c3864910c2221c8588613298a2dfa648cb8316fa52fc5c34aa195a6323c55082bd087232449f994c9242a53eca3486490c961ac4a8089c6a8d32f3436e94692a0253145095215974252bc4308887174a26e436e9214a95f19245d24c91814210e4a5794fb238a32443248bba992310e48e28bcd19221b74a8094c9141952be5d08ba5297e2e6a648cc9129ce32ba569cc8f0aae10e45698b83170a2de45c38c99256e2dea569cc8f057a10e4a578ad3174653ec5e78649179552be6478aa105920af421c94c3295e53eca708649238a2edaa57cba317422e6c5d285b30c922184a7b860d0c1e2e74a5586050d960a0ca578b2717120d0c37484a710b553b61a18364991f2e045508c8f014210e45cf94ed17562f2436e950129922702a76d4e71791537e36e9500a993083c2d353f385960284a774ad38aae0b2c050934719322b4a9a3c02729d9323e5cf8b810592530c2ab8439191e2eac5e38c998da64fca647c4a917921574a4f882f106620b4408889f108653f45e28bc729662ef4378850d17221894a578a038d9618021cbc4bb005d053ea458aa105960af421c94f129be280c64c94c929fe053c5be80a10aae0af42d9864b10c2219442c884f106622741cb8b7b0e6622f435283f70c1a173a1cbc55d268e47cc7d793b1208a12940cd8b770cd60f3c0e681cb16fe4e1c37b87af0a15053e36e94df014210e4a7d946929ce4714a808557072e495c647814f13fd0e5e25494f2829f143c62786f70a02142431086cb097a053c1cb550182324132a7fcb87087253eca70c64b0b662eeaa64c557246e2e1421c94fb238a155c91b8bb89933537c16594f119322e945bc86dd29c20af421c8b9917361464879c5b3284e192a64cc557246e2e8a501d48b05962e7c5c094df0aae495c2548557014210e4a7f8c990dba539ca7989690a1e14746298a03117a14241f5840f299132660508c990a3247947da8b5b0e0a1c1c36f860d21e632daa7fc557246e2f1aa7ec59b099e07ec0899282a9d30ce417b4aa1954252c620688bc95a753a445e4aa1857a10e45508ab7296253f4a7f94fb15a62b6456e94bf15b553fe32585b3161a192458454fd95da2bd45798af7297f1854a7b54b18aae10e436987230e6252c455794fb0c9616cc57c94bf161153ee25480a10aae10e44308865102220cc8e0819b039a044ca7cd4e509a553de9a694e587ee22f256bc209019d2a8616482bd15ae537c55585571542495e39985a49543155c91b80a108722a84254920929ca1b74a738af90b66192c430886510b620cc1a091c10a5e066c2b281cd03960f14570811303d6495c1ee94cd133d53962ab8b0d160616cc32594e510c148265858b1f24122c02550c557246e10e45768af515d62bdc2d985190c96218444393551f6a18343088aa115de43ce141860495af2b5ca6f90f2a9eb083409d54f38e0a2214407882d099e4704089819b039953c62ab86d50e46028439994ef917a101ca7494ed818e114aa75c3f308a547962ab91e4a9d3155c203841b08a600bc06080cb035207340e5812104294796442880f23c9539e2548557293e20bca72c81123c9538e419889f0e4d43ce2ab8439246e43cca70c733294143ce2ab949907ee43caa6fc49108a60fac45e54dd8dee1402798c5b50dbe3cc2a6dc4d329b3205442954b1959e52c456b54d78dbe509c9a254d58dba14648e4d1c9293d534e30994d1a966519ea33889aa99f12f401754cd82a21422a65c61326c953260a5802ea98f1b2c3628500a8d31b94335864d296e21641e79468a96f12a42da86e50c9a2184432885b10660d04a5b91c0a98b103499b46b98d72133aa61c4910d0553064428702a96352c456e543da87a2182a5fcaed256e2c32a5ecaf5256e2c7a904d209293d52ee4428706a5974b2c26754b9879e52de0cd83c4a96b066c1e7885b06820f12a59c6e50cca1c9aa58cad9256e2b42617cc2f186d52be3798500a95b0ae417082b6a9571bc430054a9978a19945de4c2f8cca30baa53c6610cd630c2a52c55d0ac22ffaa51c6610cd62c3aa50c3390d55524e5d58bc717022f24a498b9ea93f) (ReplayFast.packedGroup 6 0x16ec30c85deab071834ac1558789be0fdc96c55858dee1b42ac1c27f0c0952e64a0814ea85712443544acf9f7640da4bec55d105e226c8f9861fa97241120a7c14f1702187c328942b0da61cbc7e8467f8cd6521c82f92e48c3f25f422780cd2856032c22883f107e655f41ee84910c3e00b40a784390cfe0b3c1e186c9158a55045678add15aa2b342b294928cff1cbc33f557d8da60d4437a86d0a8f751ec167551b8aba524aa4cc64f0b761864a8d85df0922101c229542ba8561ccc4be814f293255ac399844f079619fc52054f587ba0f0aa1ec6dd0c2250f4a43542b829e52644be94f5285555ee322905f276153d60a78651079655ec52054e18d5218141498434a9434b0c9ad542b8872113c228849107e62de45c38b8516f61b742ae949316fe439c37b8b770a2650aaa2cd4870c225162a4cc14f1555524ea43905f29e14cae1a1932ea08f4d6c583d32b10a52bb62538c4a958b0fc42804a838aae411a33fc6530cfd053e0a787190e4216944be814f0ca2114454183eb0c6e10b2541c97d029e1944327865308722a0c54a8af129c22c1ca4c83f915892a0e4be814f0ca61944227849108a2033457c80cb0e3a00b416783f307e22a0ca8583dd07861b24873414f92fa2bb40a7949312fa2f24a508af12afa53d2ac0c119099d55f636e8ab72a021ccc933820f13815286a509493829e25f4a49957ca8f716fca3d557d887255f2aa5d54b0e4d2bc653d83cb15e12a5658c83cb152955f65e4957d173e53865d594d507962a4aa49c97d029e55ec21c844f09225384a49557d95e22c5ca6a8afc829f053c4be8aed8e5e18e435286af218e124434384530de20fcc38782910c0d193625485b50cd61b94a43864d10c2226442d8aed0e51053e0a7951d8e66545e2a885a4a9431ccc4be95172942124405091b8aa2f1ccc227867f8672545a0a7c97d0cfe053ca8c84530922546c57c8a8388722a0c5d1951d175d2a0e21c95792afa2e641e586dd2a022a0c4c7864d110a42c4ab4c60d204519362da84a9105a217c43c91c12ad21932abfc19b057a0f22abed4d5239155e65578ab1293e1574a6a88331622227ca78551da93e1574419889f178253c633586e50e4d053e33f897d268e053c228802d2a39053e4be94f1029e028412882f4aaeb0d0c8f6c87923d954de1fc922caa3f0a0ca9b53cb895216cc36e949f0aba20bc418883310b6216444f8341238a4a3482252098b664d54442884d10be174416c91c48cff19fc4be843915f248249e554b787962942a20c3cb148d4f2e5578abb29aa2ac2904d1c90796291ca6a8a50a3930f2c5224af9957a2afe1e58a528cff25f4abc8abf2af619fa576c3cf06820f0a33fc439089e1144066849107e20fac33f8baf17722e8ca4f882f1062213c42c91c5057a547c5b9467f8dba2bb45cc84a92a022e9c5b489bb2aea143c5c58509085a47e4a20867f0c420af4a5b8ba895db1b7428c91c9173616ccabe8b66957f55e44be957b0872113c22880cd09220fc41f58abf16162b2457a8b0109524824aba82bd2882504255fcabf15f22b0457584a92aea143c5708509085a4d3c9e5867f0c420af4a5b8afa957f1b7428c8aed0b66472455f957d87f25384a924aed8a321b748e48aecaaf325f4abc957b829e55daabcc439179e2ec45dd8519174a2dd42549574aaef0ce49a1557587f2133440988510ffe2164a098463238a08f404682bd05e955ce415949eaad30af4ab455718de61b42ab7c6bd0d7e1802ab6c4910d4955ae2a785a4aad3066cab3c3410791559632e86a8a8932184427927492fb25f432986512891554e15e91c4aa47548c42955058ac21c9aa24c7211e7e512241ec83d110542a62d886df2151509e1a186ed0f414f9e19e86ae92fb54144be95612a0a1524aa995050a9248dc21c93e71702219ca2382bd16fa2dec5c28b8716ee471436e8513284d431e86386aeaac718bc35750cda19a1aba9f3c97d2a0a4f9cab0c5492a2611140d694470a7a1b2c3678fff078a179418c846908360b3c0e58099004a4d62aafc6cd1ffd55761a8955b8df20e7aaacc4b9269d555e2dd95558df254a2aa9c7332a754f9e9f3950512fa152491b953d94a20f2c55d54f595260f2c58b53e792fa4f9ca9a93e72a0a1524a89844512fa10e4a3e81ad10ce511c29e82bd094a1b3c8e283c510c20c6440882cf003e009404c93590392044c1e584cf0a1e290aa3ec3cb14914f9ea82897d27ce1ccca9e53e79566152422284392a761bfc55881ad288e146429e82bd20124f9c36386cb0c1a1844a3e86031569026604c81cb29ea0732aa8c72f2a99553e18d83c2a21b0cf48865527aa4e2af2aa6c6f50c720eb4387535188c64d442ea554b8cba1a92aa4c46326a24d6aa88c6df2a21551e31086a90c0a0a4c2185505aa0a511e2a59446a6eb0fc49ba551b8c32546c30282890d5155162878519189d521e2da866b0c891e963d282429e7f3cfca2582e5201247dc0d688670396033406584491fe214f40e69017046e1b1c09d86ad290d550e3608722aa830f2c520550592fa3cfca82944b05ca152c8fb81ad039611240e6841f027654fe0c3842eaa7b152ca9dc1ad2a731c8c360853caa6f1be4a18553587962932a99c20f027554c625284ceaa5f1cbc24890329e7f00a40158f3eaa0b512ca8c844d1fe2)))) (q (q (ReplayFast.packedGroup 6 0x56b42ab865504a6160c39a9499829e11ba5abc6dd0dc61b7c5ab547b83523ffa129c41104a550f62aa812f205a1ea40e653cf8b6a197c3234aff8dc61b8454f42538aaa490c1294afd8c0e1804140868284a7094c2aa84d90d9618c4a1487190bbd2b065608af70ab62ba2560c5610aba2b7a129c5552326094a294c5291e61295e2c493ce91b710ecad34253919e04d409382530d9e1b341ab863511b6019c21848db805e50f41fa42538c6a094c8fa48d7818a0b3a129c6cb04a6178c46ac19b1ffd234e46a899f0a2e2b82468cae521562c72129c8cf094a295c1298137025e234446b88db11a6235628f85131339234e52b88d1119e04dc12984a511ae236c80388850d961b1c46988d50bc5235e5758ae115822bf45818aff11ae10ec2b2928a91af2bac5608fc515f9235646a9395049a235a46ac8d529962ad27ded5c9078a3e860f581c891b72c6c58b8af5159210eca5e48d784be3eca46ac25f11ae51ea469c60d200e52ea468c5550caa233c31a85df0bce1b347ff81bb08f1233e2aa84e0919b19847de42538b06295c2aa864f0c32094c31685df0d9616fc2de84df08a2049c09a8137005e3fc406288cf11b6233446a88d111a61a1c2ae866b08763e82803c82d156e2aa47e28aae84a7193c2aa900729325124901834b04a6099c09b8fff29f6137aaedd5d5078957664ca851514e5575eaea802f1f0706a47ed4eed834a0562774cee91f06165c7764ee98b2616447744f819dd63e042ca8f84abab0d5c1ac802eaba708340e780e7032157465988b2f268a2cb2ae7c6e30dc22c92ae6d017078e02fc17295cb842a072aae4c1c9039a03a410a55c7825e15540e68fdb205a007c05155c5861e0b3a52bc55514ae12cc4a081ad0a82123cae284d8a44b193c91255c5882e570e1f5844cab7f19849d855bd8daa0d5c2df86d0ab7312c48fa55ab88764adaa14c6312851295e52b8abeab47156c6488fae96b72d6c382508980c2422252bc41114ad56562da866b251e4b9252bd1c914ae5104aca95a3079654d4ad585550caa11dc26c84e10d961b3c0dd8fff2405568e2aa95a3296d295eaca94412b721554ade95bf079629ec53e8a570cc21264ae0919314d157062b0851321824ec2adfc3cb2a6a56ae51f843b2b5554be2aa952eab7b565480355b9a00e1864a9a95b9239156ee2b08b88ab7315741e58a3f149610eca4955a38c9e48da7e7c66108763f3cad18645057a0f3c35a83c703363f12aafc5df2abe179aadbc4a509b156d696890b0ab670f3c92b55b18cca184c3495595ab2a123c47c85892b5f03240fc9016a98b1954a6255ad8daa19547e855958aaa25049a3959508a200b401094eeab574adc52755958aaa195420b84d909c211e40dd9594ab5315842898fbcab4f12ac2b2928b0a5d56962b28726a9331b2ca4c4535833614d2a73c4ab29cd495e37a835107860f1480481a50352495aad1c6610c8a1ac439440998132033a990c08d264156863138fe4ab3f044cacec1fb0391566e3198712ab33152ca238f3f0caa5582acac6cb0d9e0fc47ff84510caa1792ac8c82f103a4032ac7c3eb08a155ee1e58a90a97320744174b5b8dba1b8c5ad54998aa6105c26f8655268e1b342df8fdb02025262a3dc24d1f655126a2494b928f5551e0ab850aa893291c55b9449148e54d2a97c12f09c151a67dd924ea2ef194491b4a47948e1cbc0a791772a5e113c24894690e4240caa34d177029e291ca97946908a1522e2ae948aaa5f19442a9952f08a651a61f89468a2ef053c2598547148e45dca34844d09221cbc31b8fe12a3710d415486a8a2ef053c2a38a470e5e1b5c8bb5257874650c41d78158948f053c523923f8a9a495a523d4b9148e48fc22883eb089e124421c8ba3179e551c5d7951b178154660dd83c6a9870a4c302523f948e2aec91f94498ca2053ca5c94c30aa64d1ca8c523f948e52da91ec6f90b861b428fdc5650aba315a523d4b928f655eca2494b92af600b42298491019603341ab801f029e291c32893470dae10e48fd8abd2b1e0fdc91e923f1569563e1ab8abd0dae3f4401684530922032c066855308f25644ac786c70d96565455a5597a0120f0aac7c4df0376405c97a83dd0df22ad28fdd1fb156548feac785b3057a40248e2923f0c0948f62d994870c2248f2acac60b2b064024a7a5591887219fc1e784e10376405aac1c6cb0d8e56428fdc3570aa6194420b91fb08f20f240dd84e0aaf7053ca5c85530ca24d1ca7794af8aa6027420c8478a933154c9f9802f07d611e40dd84de9fb70f247ed83c4948f52e4523947b88a200840169347029e50f62aa94ee948f52640a794b90ca251eca578553268e55ec52383f708320faca77845309224d9ca5095832aed291e21c943d148d55ee36e8abea87b16cc21c8abf287a47242ae957b0cba551cabbc3cb14955466a779449859655da523c5b31762291c5cc824128922ea4205862322da10c45c585652af6197430282930d5152660a79499295f154c32886d7242152660a78651297251eca3e843929322afc8e494410aba0f2ca498a4aa8f752bcabb51fbaa3247eca3d559386a2468aac7c5c32b1e0f0c36383dd2b230a14305558f80520d5ca0183c30df20f72422c8450e0956361fb94a0ab173f2c38054498c225124a4355898b7e09342f046198c9e) (q (ReplayFast.packedGroup 6 0x2e527e7c6ff24a23f3c0134fbf9f7e1c127e7c1ad06963ffc1b781131fb62554a0e83cf1f9e2f349348b9310ce1604ade92469f9f579c1a58fff06de044c28c86350bc60fdca468815111a532c38286e10dba57f258cc65528e9295e21c934492d31b848e5496787ee11ba4aac64f0c5a57c249acb29262e26ea495c4930b09249e318886291af042c0ad464d879e0af48ec46198c6a591a20dd4b91f5d009e20d86ff1632009c2ab840d0caa4d1c49380278c32106c37f8b190696099c12989350c5a193c86295f1004a009c49e8971125625544b4819b11ae1b7421d95f50c9a20bc4b391c70b764f744a549358c322e6430c8bb10c322eac30c825316f6186420d86ff16320d2c5d6925f0dba24d48e3897b8a3a26ea49ac82f10c2226c7e78b688c33106c37f8b190c32155c2068655268e1864493d5ad08361bfc39a461988361bfc58c82530c322f245cf963b17011866129841b0dfe2c641a5826714ae18b432790c52be20094013819b11ae47641e788fd124e24d44a2843b0a3257d480f882f07ee471c30c86df12f5249e2ae963b208a249c44c843b105a47ca52bc25308361bfc58c8a5717422e943308b790a320d2c1338b670daa1264b0a95c1171223f45ce86f72bd6186cab94a5784a6106c37f8b1923ba2e1c5e68b750a3210ec24c94d72b46295cb08861b178558d61a5925eac231464a6b95fd8696099c36a892317862e5c37b95738da2181c25d95fca3bb58ec5c19635256d106e20d8bc723ba101c55b441b883655cc5d155f982260dbaab9c40723ba2abaaa5c8992a95106e20d8baf080e47745584c91992214ba20dd5730aae1034ad6841b0caa57e458c8735268f18b42379347218957e631885df273e57aaab9d573179e101c8ee8abc94af0d2c13395e714ae2544af55573aae62c64afc8bcb0c5a247486255f9aae64adc21d8b72aae7101c12991dd155655cc364957922662ae2ab9c6312ae61434abc8ab90e5e218c55655738aba55ccafc83f7113253c4abc8ab50c322ae28eec34b23b943161a582672bd6193cb089225218a1782b24c48f089d47761d991dca18b06a4862564784ba178ab22c4bb0da1590e33095b4ac8310e4237563f83760dbab1ec19b260958ee2ae86dd0a32471c417889b260a4114b1cc19b079e5072b1bc19b2be958d621d8b62ac671dc43f655f98952203c41684cd099e4c141fb8113033657e2b18c02f11ae03141ee91d884cf04cc133836eac5f0ecc387440786b6101ab16c13b2bed58ae81893eeac5320bc40893eeaa971b9c2b0954aac4f1584a5954fb835a152ca7d5625abee588e02981ccac1f12acaf1c55b2019101e92882532896101c0d695992b5e4e7c94792470d92583c38c870ca51f06b4928854b04a6566494795e706a21bd4abe8fdb2be2130400f87192c36578cafb81890e1d101ea25944124a20f2c55f9535148a15742038a3f08764adca498a4f2c43406c5254407916e195420d8406ac3f0eb43894407abd6101ab0ec43b2689586692380bd03d64d4a923c3c9248e0f12ae6c01f0052578aaafc4150bc553ee36784c11fb6007caf1544b8c664942983c633251f1954206955e880f177c2f0840729f521b6437886d10be3eec393872d0d624a3a928d44b157658641298b19035a4944ae6944b0a961b54acc85590e6a1c8cb0d81fb157a2adc5548ab909324c1cadf561bab5e072c9a980bf0182405c8b882e522495866a258ab0ac2f19843748726a897512ca5b55ef87ba405aadec4b90df656f2ae6c1ad0a9657baa9fc48f0899512e58c81ad0a96494412986d52b321564af787350e465104a2583cf2a82146455f90450796227c51f8a4f108e5112a25c54b035a56bc1e383c50d9e0d5c1ac90170a82031405f95cd28964d049a9953f2bed57beaf3864f0c5a4894af8841508061b3c1ab83591fe211342a05599835a152cacc853e963357bc58c8aaeac2b56c496794ca963357bc58c8abaab3b066cace4b19a4a257bc1298ab1156e2aac28c8b190d9a2af4ab983f7244a5852ab9d3ef1552203421d95729633094c92895ef15562c64b0acab92af32af4ad58aa89633193c31695f103362c64417881127de2af455483f708761864abc561382324c42b08c62d0c9e583eaf8955f06ae0d649a055efabde52dab06c27f0c0d582e1d59048ac1318d42f156078e32179aaffc22b2b8957be92895ef2bfd58162dd85e2aacf0af4ab356038df2181ab00c64f0bcd57fe1299540abfb09fcaeb55fb8dc6412e82593eea00b401438255f9abce3ffc7ed85e5003e1c84afb4b19a60a4704565843b163157de0e481cd01d2028aafac4a91f8957ce3308692abe3579c7ff85e0abdf2afc1e594412a6a28fc52294d588765352982c4a9260957b612f85e6abd716fc2de95d6a5a74b4c38153bb8dbe16d49dd94caa97b550455552518caa52f4af39250a97b1954a5e841b14ae494631a92508837155c32a809d083611e2af4cc230a3e279a52bc1a9034a06b42df85bd1fe2295caeb55e78d9a16fc7ed55e58da239fcaea55e382763ef2ab0c6df162552f6a5e81ad04a65584ad785570caa162c206844508dd558632a956112e95786247858aa97b1034a5e4fa38b063dba779cfa31de616547d355dfabaa0f0aaeec02504760b3406755a78ac24e4246bc8d72bad53ee12695d6a97b) (ReplayFast.packedGroup 6 0x13142ae86e92c2e22644168879260a0d040cd95ccab670f2c55b5587a2da52f291dc5b30d2a0b5416e923b151553ce261948b8de60ecc79952cba5962a2aa35c3b71e6540b6529902d076a4e061e58abca3bb0edc389502d85ca2e945e484c315f20d2c81a8b8711a2271c1d985b306da044c988881310a222ec2e88bc30c1a3f92468c23d23b9130e2ab9177004e23445db88d1004e0b94261819b177640b41da948b149251ac5cd502d9776522c5c6849717352346261819b0aae45dc17288d1076a40b49c094e3ac9a2ae29c0d05529c6290c52293811499538e82a92af28d70f2c5568ab727031b9c85d866129c54abe1e58aaea05b4abc468c4c30336155c8bb82e511a240b49c0527d8dce198493e859aa703448c5218a4f092e2912816c8d10986066c172902ca5e715742b08c48a05b155c8bb92f320aa0f2c15f902d092e2ab2979d05517262e844e184ab217620bc419881d113e403485595b3166140b61a590550aae0afc24b8b91205a0ea4af3836d026e2dda816c66120aa2c94b0b8899109a20b442f93050a622a2cacd84a505b204dcac344978dce12ac85d882f1066207444f90ab0e4e0f3c3309257165e40344e042bfa0aa23ec5c48b9f137223fc37385150b6619843938899113e213442f8847151619142cd859905b20afc0fe81ff092e4b643b387f9087d2346261819b05ca2be41a58ba5138e2e5c85d855b095620bc408881d201a2cd4b0d83a9170e0db4089930c8987234426183b52b95234626182e50aae45dc369902d05ca130c97988d10aae45dc9c083cf078a0d0482a83cb1466290c5278a45149a1ba4a35538185ca130c97988d10aae45dc9c051238aba448a9c0d64d2a6a41542d986610e5a226444d885f15160af41e48341079628cc5218a450dd212ac42d48d1876a155c8bb86d315824e041a886f5075e495ca6b83cf2a5e2adc1fb87130c1a4d6c4258fbb11a219843965381876a2b042ab917727020f3c1e28341153e2abc55b8a9b15722ab4a35c5b32c2e12ac97f5381876a2b042ab917727022ada54fc6e70dd22a7a9c0c5b3155e2a6c55c8aad0dd240dc33084ab1132217c43c956715154bce26192af876a2be2816c3510dea0ebc92b83c91ffe535c1ec9009025e40b419f839f03920604158501786965702261c4c30d9e1b241a58359202d4a3e2ae856113d141562ae95baa02f155c7d6855720a604ec04e840f08f21c649574fad8392572406481eb202d130e2ab84c31ffe477482995cc9f1751ac5454f0b8cd6292a545c5b30c8d130e7ed80290d8e0f2480484c30196491c0ac83ad073d130e2ab8fbd05ca3f6c016802909861b1c89984d7026e0f141e783c90472402415e8fff004e50d482a95c12b5a44cc2d9863d1e162afc1e58f8b1132217c54586469f1742ac538946314d93c2e2c18ac1157a528c7c58f0b0b9a3eb28ddc17b0a0d39fe9798fda85cb152c0d686d31cfe0b943798867097215fc2a0844d0a0e00ac010937707d657dc1a591bb27010b962a581ad004e40f436386cf096612fc7ed83c905ca007c80483b52bee107c79f95af248e0ebc1cf91bb82fa10ba79fc54b035a3cfc29f503d8a9606b490085412b5e5782172c54b035a0f247ff95cd05ca3fccad783a9248d39fe9478e7f0dea40f273fc1ad0a964a3ca7d94f30de6219c25c85811cfe46ec92384472ba953ee095809d039953ce947854b035a594c3679247041256bc0e5853f08d253caa37c54b035a491c10495af2c9d4a3e0d686d3251e0d4437a8fdb07923ffc97b94fb07523fca947c54b035a1b4cb2a8719251e53ec82991bb2402594cae684472b5e1bcc36695c92bca013ca3756558a961b4c39196512576594ca7dc4b329f5594e0d691bb24021114ad7858aaca3152c0d6834b283a491cad781eb2c9f14fc23581caac9b0f2c527564b8696499609b9264ac5b1704aeb559bab362de2b0dc557026e4932947c34b035a4a3ab0ac17f03060722b08c40b2a5d5736ae68fdaabfb007c014813aabe34704af5d36d0c89579e2548531105e20449a384a9099e578e0899264ab97009cae053098aaa06b4984445f8876117aae0d47d156556f68e48aaeab5b54d455b5553835a3ef280fc43b07f24fbc80f881303362164aa983c8a8eb0904a3a55a3947e0f2c554559b964626d45bb959189565642a6bcfdb079200a4a6b559996422d94ac8c55b2b2242eaab9c82b1095535e01684c325ed51d61fc941310a62054266944b894e2e2298bc3f9208d4c1e5c695e316554a3e7ff91dd87663fca7e7c01f005258b258cc1c912ab072c203c04f0275094e37584a72659009e4aa840704a6009c55549559f9e009c2038ab0804f009c0d695e706963ffc58c8027069606b44aa8fff06de04b41e48fdb0a961b548ee87350e460b94ad7961b248e0854ade92518182162a172c54b0a7e47dc17288c30196572a8e5cbc509322dba7e7c027035a3f3c92893071f9e009c92881ad0a96094cacc95af2396491c36786c906b21504247844d0b160084afb813b0a0e05fcacd51cba8964a3a7e7d1cb004e3f3c98b53478a3614344db5317869606b47ff836f022650741e48319079e3f6c8ee8bcf24d22e5443395bd2b5e0f728eed41d06960f2418c8fff1fe60ea41ee8631017a07ac9a995f0a397009c0d6834b1ffe579c58c50c5a4d2))) (q (ReplayFast.packedGroup 6 0x44c096904d138d579628c8fff06de044c5d284a9099e579496588150c1a197444687050db6579c5ab4b5b95f207f45c3851916b656ce0d6966096b706b41e482bd078a152c0fe92472b5e07ac900853f0392129421c8113099e204c40a8859111a47145ad41fd804e0afc0fe8bb8a4e30d0c374885aa377152c0d686cf0d920d441ac903d240215042bf85812bde031405f9271260e113401095f7014646ec0e541fd857e07f4a9e50c58df6582a0fec2bf03fa2eba567c4bb0b825612337c3f92a46504a0fed5b3159e0afc8628bcf03fa2f1a24bc4bb252d07f6176834b057e247c48d8ba3138a157428d84970cde50748ec819b057a4c14418882d10b2210c0fe8a8a8cdf0d2c15f8ba305da271424b851b0aba246c48f83cf2cc6066c9828833105a227c421872d03fb166c2cc86610ce219bc0fe966583fe43aab31c34b2cc33ffc988c3a51fe54316176834b0db20afc0d6854b283a3ffc7d683cf1fe6044c1c58e7f09724312567c2bf2b662ccc5e3966106962b3ca0e91d903360af45e785b317461574982965f105e20c45e5884f102221648e2843908762dcc2ab865126220dbc11e896725b14c46089812d26222712567d66106960f3c5678fff03362f3c5d1855d260a42bc81b4acf86960dbc089812d179e27145d193110aba2b3c4065661869606b4a0e8fff248e0f3c1b795af0226219c862d0c5179d597e330961720be191ab2ec5592cb7129490056598c461812b2bc027174d595601382bf1771594e85a849cac9f497c4fc493586960dbc089812d1269592e54586930d2a03943db563d949a291451985b3095255d2b1cc615247558be1e58af4ac430fdc238561b87f2504ca6c93eea7af21449eb55e786961b6473f83c90d96402430152cb86963ffc1e4836f057a044c96555e58a320d2c1b78113259a1c1aaf1c34b0db239fc1e486cb2012181a91dd23b10de213442f931b05b22a2a513d541144d565eacb8706ab9b3f4cadd47bd85f61ef2ae5c0e50d1e0c0419555bba4be26d2ad9c2bf170955d63719574ab3f49b4417559b8dc23f32accc7012b2f3f2c98d55878a3a143c4f5557b8c2a1c04442886d909a203c98d886d099d55e628f93fcaae719447e854fd8a321c14442880f24e6133c2548b88a9f755cc96c46bb8dde0d0c35d42e5960e504a15fc2bf004e0b945d354f3879e4992172c2e5057e2eaaa3ec43b2be11f9605c87e50add0b9617282bf266551a61a8959728610b96a4582e4a4cb1b9c2558565258a1caa172c2bf05ca4cca7c1c0291f050b961a5926528fa0d2c1da82e5057e51a45bd547d869649942ab9177076a0b9415f8bb117322e2c5bd89bb175a12a437385650cc21c9c44c880f105a4c34298811303363eb2a34cb8b272e14444dd53979732407c5b4534786964ccea208ab0a60f152c0d6844729f65752938c215163149b61a186ef10b5493e936872aa2a74a4c0ad802906b23f6a816c05522a53246286950c90a7155c8bb481fa4e2567c93444c39516417c39642bf804e0b9426182bf103e2e6c5da8bbb16d656ac4688bb6903f0afc013947d1566009c17282bf17360ed44298bbb171a2edc4de84ab103e1cbc98386f507524cca429c3b5057e130c172802719222ed45b595ab17350afe26182bf10a640b4927934707962344527534791a22ae2927caf90aba568c81a8a4f149a10eca499620a06b0f2c55b8aad0b6610ec37384ab1f5e20bc418883310b6216444f83410c964a34855502d90a60b94ade4fc789aa504c436c113047a0dba429c3b5057e130c429886d206a3f1c4688bc49f8f1bcc1a58fc7205a407c28d9133138540b64688b829f8f1bcc5b8872f0c7258ba468c6f3226521b642983b5057e130c172886d0aba23445e28b9113821cbc255881f201a5534597481f8dce157440d881f105a227c85d96390e55234642982e5098621b42ae83b506960afc2d988d10876524c927902d268e1bd492b83a907b60db4092813702b23f1c5bf53479662406c596502d8aba524c1a583b505ca0dcc374902d0aaa04dc7d6819b23e620c44198859113e192c326872aa49f4d1c80f502d8da6566c5bf819b0de2535a468c3b513662dc439788d12a9a2c82468cb65095615741b9900d2b32207c0cd889f249e5072436c3b506962dd45cb8bc9138e21b421d84ab0ab604dca7e836d105e0ea440e900d1669214e17284c3076a0afc5b38ba1173e5544593902d206a2de41fc885311a24b62429c9b90a360fe41a58853102a578c26a502d974a41541da89b917121454b258b79094e0fe49cb900c857f130c17282bf2059472e3598530a05b2be4ade902d2b660f2cabc42bf89860b94a4582bea05b28fcad58a4c90db2dd45d28bc9138e2e1c24bc51b203d0afe1da8c9120aa0afc43683b50d122e444e091cb092e14542cc819b108251a4a0e486d876a0d2c95b843b16ca125c1d9886c857f0afc5224c9196ea2e5c5d28bc9138e1264255843b0ab6145464844c3804e130ca7995c0962b55ec58a44c38aae45dc26194f329c521b646a836a8987130c379946b205a155c26182e529e621b44c38a45149a28942d9916d14820464add9311146620341a8882b2c7a5732436d4f32b660b942ab84c3205a53cc957855d2b0e1bcc2d986612b760f2c54d835110da48ec306871307960eb454d55bb8952) (q (ReplayFast.packedGroup 6 0x159430f4935874a24d45bd481f8dba06b42a583c507920f3c15e881e947f0fdcadb48b78a2e282216cc0fd1761053e07e82bf029e2c020fed0ad09ed053e07e82bf03fa04dc1b7855512de3e0caf240fd94fe03f445b85130a3e14640a783cb14de26448128a60829f29fc45b85190a3e03f40a782d9079628fc46a4a558c2a519cadf4a3f930e4094aa048d58aba147c28985272c5a160c4c5952f025e58441fb943d08022954228819b087659041b18e90916f22dca9a80fc916f03f40a78a7f05b223542ae94810a4e22dc81283cb148212a4b1e861f0df60eaca9590490506292a45bc6dd1f060f2c45b8987149e540452087050dae155425888851106221c42f8fbb12fa565421c843b14962d6c51f52158dba187c38248d58b66157490a83cb21d6290c25583ab0c3e54ac9aa8a4b0c1a1be4141946901060f3c15b88d524c948562ae83cb1486261c255861f1f710b6616c8af8a1d7290c2559575146540ae3309638a01b12a430fc885110620b47dd861f0a613ed615e885f1515207607190ea8ce3203caa540fd94fe03f428f82d90ce21e4c81289988f27144c556467194fe03f428c82d9155503f616c8ab701fa19c425885550dae053c53f82d91f06207436e855d29022ae44648fb50df639fc0cd87930e4e549c91e950b2bae04d49034793913220b43c991f29f6b40944cc88c90962155436b8a9b1fa62214441888710be3eec4be9595087210ec55a8aa916b71bdc32893f3280611ba40ec2d915791e4e21d916d155119c60a78a7f05b219c45ad474b8dba520a338c55d29021b7455588c711962ae49e5901f087a2aa42ab8347108622642cc859b208a1c9c0eb80e30ce243aa1a3caab0952203c4169597099903f60a78a7f05b21d2c1b985b30a4e2b0457c86dd155a3ed425592652156066c44c889b1fb621e440e821701fa13dc1a3879325591d2e0a78a7f05b22bfc55e8aad0e9642ac7dac3cf078a066c4ac49858aaa28a4511855b09563ed44ac8883111a066c40c8847201a166c8158984a25b4f5c2e8512385fe039482c4a7ba156485444d4a798a265044566481f8e0a2214441885f1f76471482284390ab214fa0a7c2d9029e207c37d8a790dae12c473f81ad239212c437d86d71cfe06b45574a79903e053c16c95bd01333e0c0d684b910ce152c1e28fdb0a8216042bf83d9003e009401680990899207e0a78a7f1f064ce436e881f119a44b48918a7b14d2144c38288851106217c7dd9595208a29e41e786f905060f141d190ff1dd9207e99c881f239229fc0d683c5079e0f2ca36962d8a26146452e546d8dba51b4521533996b62334540912d8796207e16c962d103d238e99c8882903f58bc16c8aaf05b206b41e283cf0a962ab440f8aaa829f0b640a7846b2b79053e16c963105b2053cade446b835a238c433414f857e06b42a5903d078a0f2492386c12b5e07ac29f8f3f0396053c235912cac632334ade562f96b60b64b16c8cd155d29fe15f82d9296e27a615f8aba92d358bc53f48e38b02491a466c4b320790b6647181fd16b60b6446648e58496096c1d2963091c7497c09b836d06de3ffc0cd962d11ca15547c183a511c52566289896891c7481c12d824b13d225644b488e32bc927a6289851f09b622a47d949598dc61c14442882d217623dcaf248e5a4be58b409b836f1ffe06b41b6855513d20e9409b836f1ffe06b42aa8f830496096c47286e32cba2564af2565d826e1c14442884d06de3ffc0d2823d0aaa3e0c96c83f709be12d4b1849e9a40e27a2472c8e52bc927a6289851f13d1590696c843b109620ac299562d826e0dbc15f85551f062474af2c25b049655e47d9840109bd57361fb952eaaf3092c12d802e85b31464942963b173e146436e82d92af20b6430686112b99578eadd836b22a20db2ae6c519250a58ec1d2836b06da23f48a88b9d2b771be414194fd8b82181a16cc519250a58ec36e95bb2b321c04442888310be3eecaca8a450a324a14b1d82d9173a2a2c314866129f956ee30686110c2a53f628c92852c761b74593925f13722e745d08fd3110a213440794fd06da0dbc11e82a325b20fdc4ae54fd822653f4a4686f707ee0fe4af18b67037606f43288478a50b1b740d683c51ffe0f3c1b781130e0a2214441880f1f76133cb2e9044a1e73ffc0da836c919b2e0487981fd16b6233417692850a3e26d2942c6dd250a55e6acc823d26214a16308896785da1b647c188f116fe1be41d2828306d60db4a34839f22a20f6c24b8158919b233428f95ba919b16cc36e8b790aba29049428701241223345c18885087210ec4268b630b9e155c3288966a50b497c5bc8b230aba185436e95cd11e623bc4da8883111a221c7dd884712fa4114942859b0b3210ec1e883d32cc943ce0fe8b5b170206b47ff836f025a3fcc1e482bd0dba43ccad783a5248d43ce2a581ad10ce14fcabc843921e5565e1fb9498947b28c4aba8a3c96b707f45ad959715f15266328949908de156421c852eab2f2e1cacb95e4abcf1944b2091c0ab2f2f245c38ba50a324c4411e8fff033625a45cb95970df6248c306861117860a0c125825b2c5a181aaf2cbc92bca06940cd8ba50a32407c7c18b3516ea1b8c2ab91c7105e470421c95e7047a566430a8bcd0ca2092c12d846f07fe58c2b05c3dd06420c7430255e786de) (ReplayFast.packedGroup 6 0x2a565e381ad079229a49239009057a3f6c11c802d078a0f3c5c280270aa22b7c79f85590aee11342a084a50d8e2f3c54a84c295bf0f248048fdb04720f147ff86d906d60e2c73f84a5179e4b2c54ac65d0cd6198465c8bf90c06183498b4a69804e1544065857923ee25d231bc3a52c310b967db819b035a0b9431b8af117022a545c884a90aca14c4417881127de0fe45b742e59f6e06b401385511932196c31b82e514d22ddc80f8b6494d316cc7db819b095629a42b28adf203e14c44179551164249b45544adf95be53cc92b4adf8956405c5554a69970e407c5ba42e585ca2ffc5348bd928ea2b7a172c5b3004e154464c865b0e620b945bc954d094e1b9c5b38b2726562aba172cbe31502306457b83f9094e09041724637804e154464c865b0c6e0ecc38a4fb7804e154464c8fff078a3f6c1e49619047255f47db8fcf07520daa388c711202144c60d295aea1d71b9c0fe8726a0232f1c0139011209f1ccc32893b32a793eae32880270e6606b47d580251fb540465e7901117462f2c3308b950dce4d1a808cbcf004e06b41e28fdb07920f3c15e9009063208e485680cb0af20f6c341920112ea1b1c21c867f238a216444e8b470e5219848988cb8968f1b9c3748b469f5715440d6953b078a0f2480885770af24aaa571c63d1f5529be378904e8e2343ac8bb802717024ce45c085270da6535c0cd80270aa22f2425487310b4a482c38687110ab2495c1d4860d0a620f3c932940b14de09045715177804e43ac8bb933526731bd4905c4a90a4e1cc42a885a523da15640f692470b1a066c0db848f0a6211c4905882ea66b009c87591770952149c36994d7034a1cc42a885a523da1c342c681b70c1a123cb109046a09f1cc48275177804e15448bb8b83266a1b6c37893390cc24d1c52e8a2b18094d1e2b292c50e4e066c44c8fb507914ce65338a2b18694cd629380270e621b4ca6b819b170e19849628a5d2476183438652c58dce159425592c50e4d47b639885aca37703042c650eb804e15448bb91bb0dea495c1ec83db215a43aa8ddc0270aa245dc64c903d23761bc45d08b9f148a28ac5ce51bb804e15448bb8c99207a43ae3988ba1173e2914515904f173942b601381ad1fb6404401280cf088a15dc4ba503d9f06009c2a881ad2ca251bc923820b163140d683288baa02f2d8c5c08b2316ee3f142d9959e90e328cc5258a4324da183c32f886110e2592a7d6cab714562ad26fac4a90956302a53ccbc7178228ae307865f247526164ff8517189d23569b68fc4804f03f401396568f27144c4c242bf8db23ffc73f836f094a4cd2013c0fd004e405c07e80272b820afc09b93e30f250afe3c982bf01fa009c04c88d4919b147c4ee4099835a12e423580991fb60f2437d86d925ed1e4e07e80272b821e4c46649858a3e27b2466c2bf01fa009c46688d5930a5702466c02701fa2354ae04793919a0afc07e8027026e0dbc7ff819b0f2527a6aa28513180526165be8bbb2c762e6a46ac2bf01fa009c5c6851316fa4a145dd4793973625645c642d9826e4f8a15fd65501fb0afc9a380fc857f0afca9a80fd057e0d2c55b42bf857e03f416c835906ae1b2436785551bea136c26c8135080200ba16cc0fd057e1e4c4f4835105b223544c285192a812616b1e8a4091ab0f2c16cc0fd0696289407e82bf0f260d2c4f48341255e0b6428c8aaa85b316cc57c86dd0aba520455c8aab09524f2c42d932d087620bc1fb82d915511e4e1a58fad23750afe15f903d13d216cc07e8351069656f41e590eb0a26235453a42bf81fa0d2c1a889e9207a0afc4c28aff0b660d049578793155a12ac8f64985945628a42898984857f0afc81e89e90b6603f41a8834b2b7a0f2cb1690ea857f40f44f485b301fa0d441a58341057e29e45608aab15f2520455c8a25255e40d4554855715fe4abc254885b265a20bcacb503d81fa1b3c81e4fada04a15541a8835906ae1b3c4a081ad0a8216047d695ef026a031405f802f042a111c05181ca93d30afca5b80fd069627a26fcc6f70da22b3e2e0940092f71944205846e927b3e0c1e183c5201206949b5414f8b86583207ec14f01fa51020a7c14f01fa4cca49ac8191f7612ac2b284f70e5604f46fc48cd8dae12cc0d688cd1cfe1bec235414f829e239609b836d06de3ffc0d285551f06136c25a88e4829f03f40a78baa915b06b41e2414f81fa053c9994099813211aa16cc5572931053e856814f05b203f47c1893506d6498c11e9339115a4c6c4258fbb107e56544bd893c915b4ce436c8611127a14744568acf140124f636c893d183a2b3e5679578926b497c0a782d90b661b7407e90ad272e24d41b7823d1f9a18443068f83267225ec9eb5397a15a053c07e939706d6498c7ff81ad28054e5e85686d9029e03f49cb8161025a0dbc7ff81ad2c9d4e5e99c93972807303c28e89f8a72f06b425c846b078a3f6c1e4838b25ed4ce6ac38c010a2e276a856c14f05b2207c07e90ad0aae4e5c5bd50ada15a053c16c881f0dba03f4a01836b047a3ffc0cd95990c2a1c14442884d105a4ce496c5403a15a053c16c881f0dba03f43828885109a20b449a836f047a3ffcacc92d90336185499cc3f726714f5e49e8c1d0dee55e414594fca6732dec5d695e7272d24d61b48934a15b053c16c881f01fa2e625adc4a914ff))))) (q (q (q (ReplayFast.packedGroup 6 0x25a42d98b5f0e0a22144268a59281e138425283f72aea4b641208a3a94b3185458a86ff025e0ee452c4b5f8dba1b8c5af4a598b6618544268e3707ee100496c845104823d8c53e843b14b138de30a84d9094a55d45984b17804e02642338a930cb623942a88a37946e56b251ed293039128de2d98707225a2214120884d26b60fdc26c84a5096255d451e8a39146e28ec2b2948094a7184430a8b0e92d31544205905309c212d44b4871908f211bc0e08a5295272394ad6846711ca2af47da8ab894a73fb42d349698aa216b42d281c11fda11c2462c4a5200d1f5615e8fb688cf239404c86d7004e154423387332ae638dc36786c906ae0d4426d812f026a1f5413483b91e02231452994ef1ec63a844b48a9304822c5a4b4c43b12d13a860d685409833306473f4e3791ca482ca9e44a1804e1a242c781c1036a3ffc7ed8ecb1c6e3a8401692ad08a21e547828f031016036422c84a0a417009c23380990e66482ca0786c70fa9491616f887aa417009c39992092a9a407a785caf907963c2c2615209804e1ccc825c5510b59119e47284672a793f1e01384b3035a3f6c0168fc6a03f082c0da924695bf009c2a8812f2b8e13840e792932ba61ea232dc1ad128244c4923446781321b5c013855119321cc432d8adf0d9e1b241ab835906a2136c26c93f3080a119c7f885a50b5a44c43d781b50a0e15042c64adf804e1cc49af8adea023009c398935e95bf009c04c87310aa2326432d8f3f15be16b2805d4fb1f893f1e2a88941248a15027dbc4390c953cfe01392472b5e082c9334c19836a483256fc1b52499296e1fa95d494a7296c1208ac8944b115c82e4967926a2a2c21c82bd2a3211c249ac5b30c8923f6373893491cb0d1c04c481f88762f821a3c34b11c90b962b28c18857f2d5c3804099857e0d2cad682e50b660afc1a8834b0d860d0404c8027068e1cccab9881f11fa0f2cb1e48fd955e2a6c55484a90dc64cba40fc0270aa21b0c39987232ae63cfa31bc13f1d650d1e17282bf06a20d2c361834101321bfc0138551068e2ffc7db865b20221c8a1a3d00b255e12a41e585b315722a6c30a86e327790b9617282bf81320afc1a38b812b5a009c39986d92ae62f245b786dd07f24a148258b9e868f0afc04c881f0c6e2b7c01387330aa20d1c5128a53148a1b74a809277130d0d1e04c82bf103e18dc56f92af203e568c013855115f21b7438283cb068e2212475c621085918de01387330db255cc2a887231f0618dc7e388fd203e2dd447586dd238e218444d83a52b2a0dac5b689672af123f62d988fd174a2d9c1fc95250c1a18441d295e317393f1e39986d92ae63f1c80f8b750dba471c430889b24be56544d98b6d0c461c1482688850226203c1b6836f27de0a8c1fb84329f8f2c9c5b386e307f21c14442884d101e3f1a40fc2bf0132207ca5e4adf804e1ccc7d58ade92cf1884add4637835a3ffc1e2863706d5207e01387330db255cc2d98b8714822d8c36e881f16f210ec90494590c1a259c382888510be471432282bd0cba0f0c1e486a9034a411e18983dca01758f451242bf857e538c8058099057e411a8fbd28d1515411e82394bd095256b430a9177144a294c36e93552b320d8c9665177a0564e02805c2bf013206b41e283cf2016538a890c6f90c05402ead6861517b351c457c42bf81320afc5ec900b208e44845e2901f16e1448630a912116de2f241fc945aa24312a480f957b0dba2dd25eccbd92015415eabc836aa08f2e945cf8ba11f6b198430a905726aa0f3c4428fb507852f667c18bd9179a2f145d086dd238e218444d925f2b2a270c5df84a90dba245c36c8705209a221430f8113101e15941b793ef172655e41fb86f70b8212ec9bb83f497b3009c30a904717922e7c9aa84a9110a203c416922d099e0fdc089836f17b23ffa823d04714a6291436e84a92af5411e30a902b14562e945e184a9208e0fdc5f1504f8952512a805d00b1701405e33092d126a9402e5208fcf970640ac5c34c198956402a534c3f726cd0afe04c81ad1ffe0f141e4836b06320afc53483a52bdd0afe0d683c507920c640138bff215a15e41ed92010d8e30647e78885101e0afa7e7c7050e0e1b843718615168930665c0881f170d026604c8c191f9d404601383510d9e15440d692010a8215e42bb85a3089a072caf78021017e028a7e7c34b2a793ede1a8834b06b21b0c36780270aa206b490085410af2111c0af95ef018a4c1caea83b9163200c404e85a31cbe119c7b38eb31daa3d548af912125593cfe1a8834b06b21b3c0138551035a48042a085790aee57bc22680bf00424d4ca9995f69833009c54ac6c925610b961a594bc81330b9404c8a95178e0b9404c8a951832009c5ff8ba3203e2dca60cc2e501322a545c24bff8aea219a54ac0270aa2326439886f30faa196a04cc2e5152a02645e34bd9895215440cd85312382156421c85a7036e11c204cc027209e2e1404c8bd92a792f8e314842c97b329445ec86fb179e24745e58a790cc248ec578c60d15e12f667c18027179e2e8c5e584a914f2198491d92cb0dee18340d2925f02ae14249da857b15f92bc6add9507029e575a54ad2c1004d1c4601383b3074d0b9638882e5170a2a545d18b73203e2f1a54ac1ad14d2491c0138a950e6656cc56fc0270aa206b47ed92771f9d) (q (ReplayFast.packedGroup 6 0x15944f549fd93fa2b7e2ad89f68ecb01943b24ad782aa486a54ac55119312a0608181050da129f636e8b4694f30304065821494e707b42c54a71841a2b5a531c1ed039129862ab91a494bb1c6c0e44a398a9614ea51bc097039528c636f8c6893e31c0c85895609327519c9d848e5a1e60daa3cac9930a1e264c28e89b68e2348044ba84bf08990d1e0138551068e0d447c188e50e221ccc32895730b5a169435e821104161e540db83c91fb60f1480482cd004a45bc9ff8fe90d560aac1cf4711804e25a438849918aca2952438d1f724a51c4600c83470e222644ad68b810a3a0bb44e04711868e21c400c8027132227c438880270a3a261c513c20f12cf05441d593308e23298c53387110c2a289c36e85b306a215448588fcd29423f04442823d07ee0f3c42f896706dd27c67e789f122ee23224f8c51d05da270c28e8a36932300641a3899110e21bec013953d0e624d72438c019068e21c4ad68019068e21c401389f11462278410785a70ab228e42878a7514aa29c251cca6314aa299a518ca310a1e0f2c574902b15c928c651885b314722b6451d82412ad23f3251cc5b30c2a40ac56e8c0d0482566a4f8c019068e21c4808953c90e30bb44c889e1146221c4287851d13e123961a888e4946328c4287851d13ee40ac4f94a31946240ac6048a358a2e278a518c9e70a2e30324c9cb770a2e26d2472c1ad07923f6c47282cd21592646013899113262942516c4391d25264e013899113262f1a221c4431d25264e0138993132228b45e580271322198437d891d24762bc453c4a2d804e264417689ac936330f450e851118d926b65c28b950a2227124c9c027179e26463989290868f009c2a883470e661944ab985ad0b4a1b0c1058fab248e06dc3cac475088746e42218fec868f009c4b483470032009c3ca89912b5a264c1078af9149e29542ac85a69327290428e898693231e541a395ad15f240ac464c3cb15711e561a5925f0f2a0d1c00c88c914c214744c848c98f2a0d2c1a38019004e154446485a70b5a44c438c9247135a14744cb8a35132526b65338a3514c51e560138019068e1e541a58f830aa223242d385ad226215ec38c924724be055c4d68b810a3a27024d6ca310a3a28b44d8902b135928b64e186e30c2a28b251bd02b138d28c65188b3b167e28d630a86dd145928c63718a2d0c1a184430a8c310dee4ed457e4a2d8b663f34a50823d07ee0dbc0dd8fe293c32784287851d1315278652e8517131121c6603851713c10d1e1a388712a79288e367920091cb009cad7820b0b4d21c6013896911ca0d1cad68027258228dc2d980270e62154495891ed0b4a1b24378820b0ab23e0c79f858d036e0334247847107ba103c1ff83c31fe20af410b8a35144616cc51684a910e2293a516ca7d1502597c51c4a23945a288cb2f8a30946b299c531965f146928de013855119322a5481e4969a49225a2472c347004e4ac437883cb1f5a2ae2388ca670cc2298a1a3c3470696009c3ca88c90e22169c5c285592262491c5e3819b17fe2e8c25485311066227c5e58b332c2e2f3a464c0270696407c1b6836f0546231615284348f2b0d2c0138551118a16b42d387192262491c0d6858d019a123c3ca963f1d2523161a580270aa2082c80f924706de06b40db8795019a16342d28719237211d23cac3dd094347548ec446794ca29cc288899481331bbc255843b0aca0b94a5c852e803302642338019004e154436784d909b604bc25086ff11ca0d441dc8357026a102c1ac84011fe211347508f63118a1a249068f67036a07043d7847d1daa397c75992ad01b211643ca880b093d23162a8964d0c2a28da250c8e50032128404c465b8a0e45f428044a1804e154436784d909b604d420088c92ba9006646280990cb6119c4728019162a12843838885109a2bfc49ec63b0859128601386d70e6655cc7e3920904161544391820f286e163424985591f0605643068611086a1aa4a83842d05520a7c149840107320e7caae8ff1079e1b1c36284db0476128415e82411e162a2200cc099004e196c23388e50aa22b7c01386d70e6655cc7e385510e461a247c186ff0b1e482449e820b203e0ee48a99247281e138474494371d6606dc25a841301ee16347b380611cbe11447f88f5b08f6021406c803b1ec6085c1f2801909452a9eb248a4695272cbc4e0813f1721231604c86d7004e196c39995731f8e119c4728a93162a48245539479110a220c7dd8b17033606d4462940e962f009c3998551078a0f3c2d28559208a2be2553c60d0c222a9a58ac6d7004e154498e84b10df63062553c6d7004e1cccab98fc70aa21c8c904820b286e163424986a9086a0a4c3028ab495272a4c5538885109a009c2a89209203e138457fd5ad07ee4d6a549c0270aa22a4c56fd31d203e4832549c6110c1a1b5c01387332ae61bfc7e385510e46482457f893d286e082c80f83b922a6163424986a9281e3acc38295ad086a0a4c25286c70d9622142d9860b1e3621e41bc8aa294b318ec7b8493d804e083c56f465b88ce239404c80270aa22a4c32d8a59127a138438383f7110a21349ad95ac927b56b4b26812f004e15443838885109a4d6c1fb84d90d8e12c449e83cf17b129662338a930c2a593251dc6dd0dc231ba32dca9308ce239404c80270aa2196c58b8615162a) (ReplayFast.packedGroup 6 0x134a4a1c2c9004d24ce0e2872291c70394194849f10161f1a459c1e309d647da455c48922d1228623f84ed22d1210624283e508451ff62c981d921f51d160f191548b3b0f8426583fa88cb151ca02427985a2023a0cac06b28a1017637387452155006e06380c30b16240c0348067003601740ca827908ca16749cf88b08b3b1454a00446580d2019c0ca8dc5115109e60348067032a09e4454851f280109e60348067032a144ca0094791edd017600d80c70186162c481806b00d222ac02e86dd08ca40fc4418fbb11ee15848558dd51f223cac7618e7b29020c24278896101ee07840b28141044209e2232c05d1206144c47b405d920622ac00d80c70186162c034806700ba21042b085150a1a4e7c6ea88b1128623640c881fb114254bc2ce88430ffa0fdc205893308ca0f2c43d48a18a1a250c033842f081625fc4994841a73e253a02ec8ab0036031c061858b00d2019c02e894f076e22a4a338dc680bb240c035806900ce01742b086e7273e37547c88f2b1d8639ec450803509e2059407b88b1032207ec4598943245e257c2cd8843108220b47dd82211f5e42ec85583e522b242f2459c4f10dce15842cd88431082203c7dd8221200242ac1f09159233d22ae00d806900ce22ac0c881fb11660edc4c148b392a2240c033851327922214446880f108e166c4a4922f293e2512455c9511206030c05d806900ce22cc28a82151b8d006e00d895111c6252c09788b31156254406380c30b16240c03493c9111a250442389491baa5174761494b9206144c45548e38036254408989031d2625149398815111a25449e488aba73e260a422c1ad2a11006e08980c70186162c481806b00d2008c00d88450276058447b85611baa4e7c4a58f2b1d863dbc0c48ef101b6075430485610e9649a44a1484591ee52dc4a480c70186162c42280c70186162c6ea939f120602ec034812f116214547618169042a3bc2422c6e71206144c0358f2b00d23b0c7c884f111c63754097884502d2036c0ea88ab0a261b9c3a583092111211648185130dce2112a5bc4b3018e030c2c59200a94b4e7c48e549fa8da4002844c705111a211c4418819110a20b425589591f5e166427b808708fa4222a4dc0f7095e13da137c26f0bf152662a59552a907122c10c87daa90301ac0348f2b06f63b0aa2ec1690b3525862fa945c91c71d2c1bd88e32791252648189610ac215744a4547991661584454497f80ce126421a863b12fd51d628c8844a59f4b3c3814de382ca058c6f1546f8d9a1b141cf546d87ee10baa34c3410f41519e06180bb04294b369668700a8bf213442f927528b72a2c11e93df857a0bc24b7c65727be17924a5c4e31296250c286896ea71b11fc9c6432d86020cb27c6c5591f194ece31193b294c302845304ea18a963a828efc55523bd4ffe31495ba92f7154c4bd52038caa480a7f3c1f91fcd4b6e06b92daa4ab151492a53b98a96544a9b0c65726c1490e2a392428d5b03fc35652e981a64ba2964c06927fd41f6030907c8447036c111447380c24ee2238c4730e4211c23edc5f50fb64e0a43ac169271a3fd443a8015000a4b224bbc08712ed512e025903aa883303c013543d8bbe56249a0540d85920f1aa05c23d0bad500e18a92e2a19b433435254019d1237bc0b28eb2912b22549aa53f38aba40da9f2c0c901961a0a9ebc15327694f2e0a9839e9f6f3e0c7db53bd82920e7a9d9c3350cf61aa29cbc6c70d920442998d5d5005e04840d484bd26614e5607380a2833b035c0ce5381978616d45e4439987320a242f086cd0d8a0e729bbc27d04754db62ff86d0a6d712a426953618b7e09442f0535f820a07329aec0bf29114d4e0e781cb02024aca781c057027531e68fd8f0318f14d1e0d5802ea67316fc9425335805e06a4aed533182960442997c351168d4cae37d9644a22b048488a4a31a81a28c298bc1eb248d4bc6b14949ea597147c5e952558aea4952958d5d915094abe097922ea523102425a84dea51f1bdca4d52858c9e517a933c12b00b5495e2c488f9249b07e41e2523b835204940e652119f06482e25c9360a41301642ef515f807e457a635c34b06d9312e0f7810702ad207e625881f18d53a6e41591f29d030fac0174e7988a216f41f585e49b8f3a6c7408dc702d239e28fbc0f702853a6e6f08dd302de3a6a6f0c16302ca37827c6c4871f1946ee32182c4a3730fc42255177873e0e6c8a9c1f502b1296e36786cd14b544c605e91baa25b57842a050f386421a1a856c4f312ed42461a49360947342441cc41ab8a9613040d58a39182f54fc2a04a398a9628e429e844d03563fc2576cdf515da305a829c1a70a79411636493952ba940f60c18110a0231be47c186d0a00f12cc51c4fcf873e3efe08586d09f6f1beca4d4fb58bc21b342de85bf06de3eb6092802e9f570d341a7802e9f070d4c1aa802e9bef375c2798df69e7f1b747df4f0b8dba4bc2531ca632b912fa60ba8be89e0b3d242cb8edc9e0715846254af1a94a2bc2765d34906de0d3401749719eda1c947a4496192e225842ad89509d27251428689509c6f17bc79549ad8f2a26b2634c6fb097a0d543684c198aaa3ecc017812709b5303e2a8921097b350542c4858303ee4f925a3c6fb20912cfe0509326962f04b41b84b158d9e0e6a578cc010aca303a572d28f13f2))) (q (ReplayFast.packedGroup 6 0x42c4b2690b111063eec36b86bd0d8214042ac94f1186d59364418fbb0d7a1b049fad4b30ab214022e9c63b24250d862d886df0e064fd44428361109a174a832d0650b9d4bfe31492fe9bbf1c7c38b964d019d269e36c86d3134e59a43148ddeacd31b6436989a725fe377e9b389a29a630864697c2fd04e528f667388f9854a335a020c113010623e40cc9023054a28f401a8041199d28f6041816111f2044c0cc8a3d20460aac21786d50dae014c698841f1a5e377c2cb8d9919c259bc88180749bbf020c47c90230c5251b4369871f0e2e16b45d786d5174e4d9c5d44da99a6e36a46994da38fd61f8a698cd2f08aa11a46988cd519c2337c66e8ddf0b2e11fc6cbcfdd108134c601a80750e9a1fac69888411b32165c23e905c9a63365c6d1859708fe4172697c0530daa1b5c6978ccd006a01d43a687eb108259bcb278d309b53164c2cb8da8ac9f11a420f4a3d91f2044c51e48f98106058435e86c1041e593cb3485070306360466b803500ea1d343f588411b06123c47c842ea36f03644208459236d59be42083df07d6108c23f8da291f31d343f58841022623e46c1966d8e3e1b5436b83eb2166107c29c962291f31c7cb36846911f20732b36c7eb1082360ab35c1e123ed59a6b1e964f8dae593c5bb565581e20bdab27c20f0da62e2c28c8b94a0d7037c835563988b241720c9c191055e064a99ec083218f18ec21a4fe98e2e1c7457286bd0d8258e2454c0cb0e2e1c747f4433591522b9430686d50da61b64ab492ff119a0cd499e964f218d4cf636a86d30dae30ca19ad33d0c1a1b0c38b871d066a1a9c18d8321078558f635e86c10a014cf6572860d25fe2334b32965527ce58f457286bd0d82032c99e56678d7a1b040f681e90a0958f6572963d019d599657296638e3e1c5cb2291e32c9b15ec2d256458e3e1c5c2d648cd8c1a1b54466851d2c8a484cb268a0b2cc3184c50656458a3a1464b2b861113fd233630686d50dae5914909965d0c22233460d565d983a147c4ef564fac9e2c2c3078b1aacaf146428e8a00acab1b5436986d718661b4c36c964f27b22c02b26d6450c2a1844b2656518a3214745024c33985630f43078c32ac9f1b5436990c7023228743078a0eac9b147450952ff95ca1afc35e86c10c02181c2838501063e07dc24992feac9718545df56458daa1b5cb228c258c26185461256458daa1b5c614cc290c2230c29f3c7170e3a4f9a627c60d08692b9635e86c100d2141a51ec71f039d22a63698b950226591428e871f0daa22a45728083189e06640c883ab1479313e36a96450a3a2b9428c8c4f0c2a083caa24c4f841e3152572c9ed0c2a27ca454d6450a3a1464306964b15ca27ac454921295cb083c30686d5189e240c3088ae518a1592e28c81130e3e4834ac380832ae606640c883ab2525591636b8b76a4271c7c38b871d24255906a0186a4a4273954909920cac7f14744f6563d8d7a1c5c38e86c1018258e67f48500a18f1b4c36c8a1502322c42572c7170e3a431c352867914e11676021859c93fb2b944fe8a08ac631be41d152d38b6a197c30992d2ac5f025c17b562d864625828ccc6d7233114de1f8853708a558a6540802eac4348b4a29561985960f22b06c72109b157ee31482b6933f04dc1e5899eabdf195c13193b6abcf0964af2c6570bc1578e2a9841709b13ede7db802ea807124ca0155d985660ad404183b8a49b07cc92651b9897246e2aebc6d5126611b432b87a89bbf037407080e51bbd574e0ed81d31b99571e2ca8204ab77017c06e82fb017156ce1ac813a804b00b4012801f2bbd436686c90d0ab5f1bec0a88506a72b15749d841fd8dce07f439550ab894e1b9c85585610a1a07f2749c5551d25011e0239394ab471464afd531389564c4aacfc6610c8d566e249953aab2f1a7ca0c557b8caa179aab9c71f0391319e6338a150a2230ca58ac6c71629558637b814f29fa00ba79ec48b1e7955760698072aaa7075c071876ea39715747dd882b23961c9aaa6c55309c11f6e10f848b0fb54b3e9678696aa770c843414dcf9b9e05d40b48eb2aa6703ec0a1552b891e14e4859552783aa05a403750d9a1b20c92a92c3e5090a1092a8cc10b02bd542e0fb815caa13086c16987b6a9f71fa43b14f338dea0eb47994f8181da3e6a3bfc0e30efd3ba67748f80a9df5724a6bc1e903913bb60838eeca973012409d47df81da085230bc5ed270a1ecc3ef8616a37f46fc2128011296f005c44b549f87d654faa3cc48d09061662a39c5bb28e551de38c82f0a8cf194c178545d82fe516e07f815aa84307d40ae5405901e50b2893c6df224d3e5e06e8f9700e5445e02c911704d1500623e849ea67b140428381f725ff033c8acc0810869455602c8268a2471cc443150bd8de61c4a53dc51314f54226253850f28ee133a7d7c13720853d76365853d0a820fcca9f4a85a5fe1caa4f0c54b246d112e247844a931327844c785191311297e5328a850a3626524f0c51f0a3a297a233c9e108cd20de2b781a30f1a20da778c693267a173a749cfb309b139ee24081e52245375642a889c9b8b07941e8897e930712f428347bb844a1eec161497f81ca120482c49618b66214442c945b0ba1257e02c8e8092a3210c44c85990d161c9a4a7c7310e19252e2fa85ed1eb9252617e9420928b213440785d706c6) (q (ReplayFast.packedGroup 6 0x108c00880091c1201c41c683892142380c9758e0aad4b075c17f8848a0cf419c13b56a39c2611fc707529ba1e24a6a9c5ce09071a37ea96bc1f702b1418e10c82fd08fe019407284930922385c708808b20c637fc0ec8595271621242f788031c3211fc24e842b25ad418e045847f00ca418c3f9909320c2425413881e303be0dcc6fd91291bf9418e1f290632d4310942f78e18ad3f381c072803700e61d343f596791c36124c2488e171c225a4c420569d81da4afc6db969b806e5a42b4cc03723695a5e0af8dfa8027004c138506387ca1214420842520c6386c2fa829b1c05418e271969726d237ec0f49062a6d313b470a506381da0604776815d26d237f41b9831506420c6c18f8e071c1638147018e1301ca087c83156978926385cb49c4e91c295a4606f80729fb303b4033847f00ca5a4c008801707ca3844b4b969109225a642f78e03063e033c0e881ed03d6385c70585911fb25a52b4cc0ed00ce11fc21384e309da13a46fd8e1703d206047769369280645bc6fe831f1c0e382c0ee8e0301ca4e2ab49d6932d2f386c33b9694ad2703b423f9691084a108c2f784ed09d2380c6fd8e17063e07a42499368ad2303b4033847f0fe6424c83088072d2e5a4c70396910ed55a5e849880708fe124c70b85910ed65a567039693855238223b5c0e50ed55a462c88e1703da033c17c831b063e3814701821f0bde09ca874c6771c324de48748db6ad1f0e347044537891e14dab46c3871c114f1e04493c6ad173814b44c3bf1bf959feb41967ead0f17d424590930f5a1094b42c01727055a0e072830b1e795a0623f8e12acff36dcb3ec2a31c114656001800f232922468698db68f0337ec96387808fef1ee47044677865a17ac180868f01ca11fc3e187bf0f8e424c3fb880b252a109c33b889109460f7c1f2856108aa3844a9f8e16acf3381c18080e51e7a380cb3c967b85163822b3cce0706021a3c0728e01006e59de3a88072a1d30c040728f3d1c061f6e14c8e088f7307443dc8dff225e060c083815d1bfa0774705915725311ee60e981d903ae37f470b8e0b18964a4c0b0818509c636dc70787b92126428487447b9877e38143dc87db1c060a2c1488e011c0e086c738c2d305851f6e94983bf1c0a383c62581851b6e138c0b087db2296386a3edc7db230a00247385675a706383a9bcc2af1c11433e9bc90cf255959ce04b81ceace301ec21b566f8a3a147c60d49ed8ca60ce44f65667974e14645be5663970e271c28d851d193d376e7708ddb02da3a5a84fc58120a539d60b6817302ea39d26a2cd491a8a11746764a5f81b6427a4c4c98914bd593e2ab8478a0a7152c829564d89564402b1ecb7916c64c4c5bb561f81b2116423e90b5011d05160ea84ed0289501e23f9406abd736d46cf85f51ac5562e02c841ea607034c981555380a61b5436b83eb2c9d500622b9400a547037c95154d1a9a217b42f78da0a9a335942f58d58a8cb010466350b5a16a127a3b4c76908e6508e00a8422a0730f240f883c28a5f12a481c852ea7eb0a0c15c53e78932167a9ecc4a70a1e133a9a6c3a520854bfe2089192a46f0394a845101887657ac2974de786721a9a6dec6c90d9a18026ddc6f52c3d36e66dd8de71b720b4c6de4de785ae0b6c6f350f9852e181a7e5c6c9284537ae2a285409bcb1fd4aa9487d90fa440494f4dbb9b76379416f8dea983b19542ef4b0984aa2c5a582c653246d2b96ac5935a94a711e423a83f708724d3250ac40b08f127b612a82f093b30fe49ad49399f9622ea46cc6bf0d7a54a2458c7170e3a441a413c6111425174e5298b050c262c22264c0df01ba35d21b0d0f90c0509d610c8274866b21342eb4041866a1b5435e86c1008224e426588d902320d84264850113d913261b08939066a010426588d902321324b1e89f6899324e419a80410996132446c811913b2209a1b0c939066a010426584c911b2046441386d50ab222c41b089d913d90d8628c81190992132c1b085d313b31b744a294c08ba71b5497f8a0a86c31b541b089ff0daa2b94a6885d3141922c649c83350082132c26488d90232209c36a89f714224bfcb378a16904f1b543698a0f13ea209c97f8a150b6222c450e85cf10963eecb1e855929662882458c58f0c7622c469c85971b55269e8818840916318ec9f396670429209e36988b1140e174c36986d5141e236450e894510de1b4c4fa88b1140e288497f96630a4a285417c88270cca1f14349869513430f2c4cec0e50649236636a86bd0da61b6436093d9133a23645738b0b1602174c97f8b1b16222c7c2d885cf10963eec9fa499d8db21b5428e899d134e268249cc041066a1b4c36b86d9127227644cd8acd15b6147c56885d325fe2b7456c964d15a927664ec86d30dae307428f8b84983b010436b89b493b324e44ec86d718024bfc60e83350dae1b5460d85b10da6308436f9464acd318ec19c8e4492731b5c572893893b3010419a86d30dae174cb3489d913ca278c97f89df13ce5936b2690b0acd3010419a86bf0da61b5c36c81732cd259c460286291b16339c14b9603077159c636a86d718061b4c60583352cdf0d8c89356698ba60cd436a86d30dae4bfcb348c3f185a30d4b318c41224e0f2c11e8a670dbe1b5c38e833105e20af49698c3aacd31b5c3698b85066a1b5c2e992ff16fe) (ReplayFast.packedGroup 6 0x1c214813f20f142760588dfb0e7a380c7048e0f0916076c056808700c21db483085f5053a4e1470048939c1e122c0588dfb03b602b4043873d1c0617d4449473d8e8a066c9b6941b016237ec0ed80871c1e02b484e8e1b1c120a6414b8e191b6e17ac39e509d810e02c46fd81db015a066c9b6941b1c1e03d4014831f050e0dcc84e541b9c1e02c4011802900ee11ec24584891c36385c18f8287019e0d5408884c1281312f489853adad8a452c70b53699c1e02c46fd808703b603d4056909da6d242729b6ce0f2d021d142f480b11bf6076c0438e0f015a382414b873d1b6d4656b598e02a2130dec8a58e0aa0e70efc70246438c8637ea43ec87d00e521fe8d7887d800e09c2321c64328351e468ca88928c873f6443f8dfe862f5afc70142c78f1e1eb410f810b86f609c2058ce0f01620b1c70d831f1c06042c18d8e05043e02b418a8e0704e617bc70c8e09254a0a94a848e00821702c41638e1b063e380c03181071bfa0c5470392a50216033404380ad01ea00ac3d587ad0f1a502484a42c7858e1eac05883171c0e0c44701830f0f210b1e0838dfd01620c5c703830f1c0a0c44701821f0216033405680f50056423c3c682c70346190c9b6431790fa380c8848db700be041c6fe80b1063a382c18b8e05254a03d4b649072a21302c443e8e03062e38149529509051a380279ed2a50bea4eb4b3e487dad924a940858063020e37f404380ad212a5a1c70747919c0a087cb3a410b816202fc0838dfd015a008c05381df03a6077470b8dff1c1645bc7ec831d1c3636dc7018f3d1c1d02c6707810b1c36008c03b8791019e03440588e03020e37f405685f5091621f46ff81d3237d21f60688fd91e7a36da085c02300ee1e4406780d110fa382c0588e030216041c056802b21e61a0c2f486891c1e52dc708873b089a11548a58e1306e611fc24f910904ed52de01180770f22033c06880b11c06041c6fe80ad090a46fc0e98dff1fb21cdc6db529f871238223c8c74508f621f470580ad0f2238241c487b88f2311ec0588e0300c6041c6fe8087015a02e43b690950f224184849929f1c36383c2fa968508f6109294fc0f50926124470b929f1c2150260d1848526db149c2298e1090fb041c08483cf07891cee229844d0a9214f2343d4b7085102c6b4780b0828f00dc86e40b19c1e33ac085810900520a1c39d8e1b020e37f405681472d6636dc3a2868703be385c2478e111c2602c4b3c4745828a384a343cceb0e765acc6db8e1b091617a4043873c828f33ac085810900520a1c39d8e1b028e36dcb5a8e12828f008c03b80cf01a233ac085810900520a1c39d8e1b091617a40838dfd010e02b439e802300ee033c0ef81d31c2e37fc95f92e32cf102c67078287051217a48dd8e012d3236da056c0ad0162386c180967a821f21f40a340b1815a0be407a80290162124c2488e0f1c2e3844087828706e61a1c6fd84f30e8a21f67fb88408d0f00a405682f9021e0a1c0838393270d043e0588e0f092238441f284931c2e02b405b80f5005600740118ceb0bd210943f6878d2baa4a7c39d810f1bf902c617c8023015a00ac00e8ceb2baa02c4343873b8bfa4db2058c02b05f203d403b810b0982043c25e8dfb08a637f470886870bd2383c43e858d1c2d02b617c8023005201dc701830b05fa0c0c70d8e071c0a02b416787ef0d0502b6701830b1c3612447088e0f07ca124c70b80230606381417e8e070612382c05b80b1015a03d4015801d2baa0efc6fe929f0f1e424ca048e0104321cec01b8db7055a5a82871c1d921c5560e1a9958324795b262458e0ead8f120c1869094ad830c5488554c381b605d403853eb8f6641d43fa874d084a002403a51bb855a530a86cc307237511ce239842290ff05ac70a414581be038c86c40779c1e384c23f81451bf607bc6fe808703a201dc701806303d237fc07181f51c160c2484a909303ee385c06580c921c61a2470a84e9084e46142f486851c35051670a8e1308fe01dc70184ed028a37fc7ec81e703d636dc6fe8e0b01be21fa0a2ce1303a205ac0a2877d0f361dfa0a2c16b00ee380c0a293eb2d815b0e9bc8db6ad830dec705541ba58e36da03bd6c32d8e01dcb3d52a581c2037486ccdff1fb236da03bc0c91c120a5c1458db71c0201dc3aa87c52d9e382c86c8dfb03d237fca0d90831c0a0b44b6050d99c120a5cb6796c91c2e5b343bc90d91bfe079c95293ed1c1d5b3eb6687791c1e4fae0e881f503e207e46fd92a527d6385ab66c74d2d8601de03b967aad97037c24090dc8f071e0c3fa8426ad9307e40f690d91bfd5b1e70a92c702ea07a46ff56c589e6109ab61d6b31b6d59eeb5f8e06a1b35afc0648e071b6e382c17f80db2cf6380486c82d105a63814b60c231059d5afe1488e08ad7b037c86e56bb83ea057aa12c5ef28495ae624c8202ad6f11f41f18440ad6b0a4c14d8e070cee3862b59c2971c113f6670a93791c32384c7ec8e0ead630aac70456af9bf60e4c7054fbf82123efab56c16102d2055c6fd4e7185f639c2b4bc4e309e65a5a894c1e303be07646fd8dfd1bfe44a4b4fd69f1b6d5a363f5968d1f62383c2f48426a1c7120487156ab9b6e38540ba90d2ad5338241458e00acfb59f4700469fa84a17a42f786850d3e3862885c06722155a9e70b96931c2e1facb51816101a2)))) (q (q (ReplayFast.packedGroup 6 0xc2c70d869f1c1d003e1c28e03016241d418b837320b63814003801702be1becb5180f11bfe034443e8db700be463c1388e01001e0a74424943103a65a222b9c5950ae50e16b478317802e0c5c70780b10fd6001c00b80f11bfe384c0af84e301a221f46db80ad08fe461442084271c3638442f485ef1c32565c70283030eca07643dc90ac81631d34003801701e237fc068887d2d55005e707815f09c602c43a687eb1c0e0e1470182fd10fa001c83a80ad1c2603cc23f8423002e09c41b9912f1c1102c643e8db7000e03440568077016241fc0ab40b190fa36dc70383851c06057c271800701a202ec0568ceb06e61bec33b8e1709fa427403990d31c0200e40588fef2536383233bc2fd10fa36dc00384890cee07646ff92bf2d2221fc00491970f6519de00380d110fa36dc02f8e1321b6000cb484385800e21f40568e0910ba03ca0afc3851c1e02b403b815f02b2058400380d1018221f46db80f30426434c3a6858b2d4d0e16056807702be0e1494f8e0a870b001c70780ad00ee057c0ac96a302c20dcc068887d1b6e0e147018309231e380434c85ef0ced1a6600380d110fa36dc18480f11bfe075c3c84677854238621c2c0ad00ee5a3c0af41458a2614645bb4007800e383a087c0392d2102c6056807702c2055c1c28e08800f384c0a2810f1c060bf443e8db7254a01dcb4180b108fe386c39b85e90bde386433b8e050636033c0348dfb0d32001c0458e110c765062003c05f1092425486e90db0e9a1eb400390d3027e09c234cc1e10d32382a33bc10f1c0621f46db814505fa11fc95287370bde38642f496831c3602c433b8e0b06421dbc34c91871bf51a6667581db03c607546fe8e171bfe458434e869903721c8a3b7c10f1c06087c044847f10fa36dc0a282fd254a017c05680771092425486d874d0f5a138c869827102c204fc3b74677821e380c10f808908fe21f46db814505fa4a9402f80ad00ee19dc424909521b61d343d684e321a609c40b0837b0edf05646fd467788fe21f46db8145021e380c17e92a5015a01dc0f08dfb0cee09c43d990750e9a46bc869800902c2056427191968cef07846fd8145021e380c17e92a506e61fda087c10f063e386c0a28e1321d2383a087ce1300d6051443e8db700ee1f6c70c80cf0ede383c33b8e1b0f7a124c24882871c2e38441b99109271613cc0878841000a1fd43ab96908edf386470785e908f621f46db81450d224a9403b86771c36124c2488e171c22423484987f5100e1d5c3b587b121a6163c6ff816104291d9e1688328828b381c0a2876e8e8b5ab46ff4275a3025a420a2c317028a17bc707414590fa36dc0a2806900d637ec3a28e031c1e1d9c13a88e706f6382c704829d1c02086401b80730e9a1fac83a8f3d04e6386c05b93ac84eb051443e8db700d6380c3a2837304ea380414e8e088ecf21f46db814500d6380c03487450c1a3f2c3b383730df20e7c14e8e0104eb09d47ecc037210d1d9e0a28767018a01dc1ee476790fa36dc0358e0300d21d1470583090f01051618b81451c3621f46db807706163f6406787671c1e122c39b4fd9861621f46db847b0e8a1cdc707414590fa36dc03b83151c26033c0a2847b0922124c7078e111c2e423404587f3212641848da80371c020a24701887d1b6e01dc975942522e6382a43ed6951c2646549bc8e1910fa383c17e847f0bde1dac40390930f5a458a449c4912d8121f67ec8dff0b2e3852163c47f227902c67078e03016238048318e1b2d0619dc16340b185fa01940a2847b015a01dcb3f8e1b0922124c7088e1701160f9444991bf0eda212484a85ef20c21d348498e1908465a5c1b9887d0161224e056807703b2078c6ff8dfb1fb25a4c6db88410fe61fd4830875721a621f40b08892a0c70c8c831969e8f7b0c8c70d84931c2e085c032814508f608a41188e011c0a0b4c3de91292213078c0f296aea15b467470b509d806e41ee0688072872702b403b84e309da37ec1c9815e9e7b41d43f59383002e4a52449c37302ad1e066fd81e10f01081e0eb82068edf5ac470c47679b6e4a9470380a9015a01dc18a8311061e386c7018e050bda41ec3d987f51c1e46149f584e302c20564963473d83b24bb2343c6091c0510a63cd90a129850b1eb618e1881630a9c6db40ad815a06a46fe40ad9c1e02c46fd8061015a021c0ed873d1c0610a47038893254a17a41638e1709e612243b787f50d0d0b1e70796810852381c163802300ee4a9479e80cf016237ec0ed80870336018405680f5005600743b3878d2baa068c0888527281110a62148e1b0e7a380c0588dfb03b6021c70780ad01ea008c03b83150e8a3cf4067910b01e236dc6ff8e1302d211fc856907d1c2e0dcc8844f3d8852386c0588dfb03b6021c7078061015a11ec24884930ede384470b87f52139224e2148e1b016237ec0ed80871c1e01840568e07254a3cf43b787f5112612442498e111c2e42761f284f30845224e03b84291c36381c163802311253cf670382c70852386c011807708f6224e9bf80ce858f4a942148e1b0e7a380c058819b272e37ec0ed8e0f015a03d403b80cd06420c6c7058e0506f60b1c9b481a30912149c70b89830b1910a63a28e0f09161cf470185f5016237ec0ed808700c202b43b6876f20c21fd4449909d1c0e3cf49c18db7002e) (q (ReplayFast.packedGroup 6 0x37f602a8051039937ee8d88840872f04141cb4ddba22643cc1e14dcf876649821d4c3a9208536de37b828320920544675c6cf0a0d322e248937c98ef31e464f4c758bd613d2639c72f285d2c5e1d88b1698df1b9ca8290eb24fe227c0b193aa98a7479c2f14c1b89321a4a1f9c3f308a11ade42687cd0d6e1742600c6510e663f225adc73324b921fe099887e94ff194c12b94e894ef04cc9114a5fa87a56248f393412bd927e67d5836e93b74c642f149cd87f2173a4e4c5bb0c36557a4cfc28328a1239e2e0860091870ce43298e5491231acc267488f84aa4c4243fc261244521769fb885d0a3a147c600487dacae5972439c48f25c1005e00b8e571c720b4c727485da7ee315c9fb851b18151fde2ad8c6e8fb731dc9798c8a8f7b1ef450389e50a1a27d23dec7bd2b0e276a3dec51927f91ee64e489cd0a322752195c08505f60b5c195479188764a2c29947818c1e16c4778476f86064f1a3b2cdcf1bb51d2e25895e28e8b0d3c09292268e6f0d441c7469f8816553234cc6570bc90dde36286c7200503f636386c90dee2ec407e83770d321d1434f85550a2e477c4cf84da8d330ddc36386c90dee0e3c07e8bb10e6e29dc34c851723be263a39bc3770d8e1b2437b838f01fa2ec439b903f0d0e1b1c36486f70e8b0e3c5cc47378aaa240c28b91df09b2100420989f918320b2c1e483c3033653ca34fc5650956485234cd03f0d921a1e2558a7e8cef1dcc08e40fd8dee1b24363838f06ee03f45d886f70d921a1c60d95450cee40fa343c147004d19de60d8b5b18e503f637b80fd110a2e2c36d87050b97143c5bd439386fa13ac81b43778dee2e2a07ec6f7072603f45bd882d101e213436d86c90cee1a1c1bb8a6b188612a42e5869917b60fe42698c53282608f41b1836f15c1172e40787cd022604b42698ae1068621e42e583648d3319640508557039a066c8e08439167d0dde34384a70a1e0e4c5d886c906ee159463a85b32aea497c57543778a1e40fc4418819094e1b6c364874b09ee0ddc43c85b30c3e31d233bc6f701fa2dec36486c7071e19da343c6f70d921b1c1c746778dee1b6c364867714d627ac6219501209a1a1c570467797621bdcac3903f07261b2433b856513fa29dca1f8aeb101e4f64343c11323d519de253888310321b6c36484f7027e187c4fc40fd85a203f2321c50f2a1918261b783f728150e4e37c8b28871f4804750924d2bc10e160fc858a8707098409c836e862f00bc7d98271880a1372114c659004d057e32c8b3e828f195c12c9472816312040f28848815b019c60c407788d2563a00bc0171e6e0b6c77d401785be0b5c77c400f81c64622003c00f1c065afc43e807701e6001a007ce09002e0c24705830b1c36001c709800f1bf621f46db80771bfe05a405b80b301a202b4700803721a21d4c3ab879d101602c48a58e170b2a1ec4b5c905c8163005c17e8e07055638640078dfb10fa36dc03b8dff02d2001c06880ad1c0243443a69075016e0dcca128e0e815b005c17e829d1c0d01de00b800701e2381c17f8e0b05f6381417e8e03016e383c03b874d2d1a0e4c70a4077800e03c4703801705fa380cb4e96a8802f5a8c00b80ad04e21d343da800f1bf6076c6fe80770162380c0af81471c0e0efc70296a9043639c2056c0770162380c0af81471c0e003c6fd800701a221f46db805f20f200c40028039006e41f47068e0106e602b2058c00f10fa36dc96382291c0e01dc0078dfb000e21f46db815f0162076c0f181d51bfa385c6ff92bf04e21d3483a8e0f2d06386c8a5837320b641ca138c00701a221f444840b18162001a114c077028e057e04480872d15051e0078dfb000e03c46ff81d50163034443e8db700be21ca03bc00f1bf6001c068887d1b6e382c0f080771c0e03c46ff81690d0e59ec03bc00701a221f46db805f001e37ec70581e1028e42543d688490e9a01dc701837b10fd01de058800f1bf6382c0f0887d1b6e017c00380d1028e21243a680771c1a057c01880371c0202b61148007017e02ec43e8db7015a0a1c2f48e811c22223c707415f801e37ec70581e110fa36dc02f800701a2051c424874d04e101de43e8db70072001c068887d1b6e02b403b810f00e24afc3a24147801e382c00380d110fa36dc0a387811c05051e0038e0b028e37fc95f887d1b6e000c0688e09053238643489676828f21f46db8003001e37ec0b491a08163382c0588e03028e057c70680ad01123814118808b1c22001c05d895f1c0200341b9800f1bf60784068887d1b6e4b1c0a0427190fa36dc83d80068283050483490d082bf051c006800306e6003c6fd81e1000e034443e8db702be381c0788dff02d24bec038415f828e022c70880891c0a00341b9800f1bf6001c43e8db702be4afc85c8dfe82bf001c0688e0902be1d543ab87c510160a6470c8691093e0ca422a82d11185057e43e810f1b6d051e0078dfb03c2001c068887d1b6e017c424874d0f2e057c0a3810f1c19057e0078dfb03c2001c43e8db7257e297c6ff4147801e37ec0f0887d1b6e001c06880bb015a33ac7048383071e057c0a38e0082bf08a494d40b1801e37ec70581e1000e034443e8db70c12005e321800f800e21f46db801701e237fc00781751c29003eb5180b120ea001c00b80d1018202fc43e8db7062e0dcc1c28e03001e) (ReplayFast.packedGroup 6 0x15642c69425123a1cc4537890f2966226442683b7114a1444478924323420fdc48494298b62183c2e754258a1e145c47892af1149506e8638916a82b153490650c780ce431aa05c517207d502602b9622a76f0f043684c1d881a3072925c63108221c3438c871b249542e637990b8a65718c4b0386310e1a1b142f14b038cbe19163228692804700ac011934d22a24c42575c45908c11a9638e87170d492b065608b0315d53e9638b871f0b49394e7d28e5d01ca394a7d2c0d701b23d0277acef50b2e3e9232ac655276d1da65788b8688e71da400884729c5b02140458e2c9f6f0d441e147838f06050a39ec5950e79122e24584269f0b1bec28393b50d9e21727bdc54d09c121769958fb68f7b21743de4f799ef613cc2758f789ef73dec2768f84a80f12ac5bc43fd8996010c1fe53fd8da24f5626093d4a7ef4c7c25d94cea7d7083c2a881c8a7ab12fc0174eaf8d963aba969c6591fc5449e0ea877e9bb3120c34784a2912316b40f685a48607203c44842c58e06221442f908705a6191a109c6df0cbe54440799127210e222ca84874701ca1a4a079c6df25a501f603e821301e5087e10f83030589372eae98dd903aa372a51ac50f14694eb6248844ca1df021c877419f810e067a888c4eb05851cf623e80e30e7a4442581cb030aca2b82322c4570c89473ea6591cf279d3bbe9d68eef0b223bca9e3c067009258a29d6c5931de532f609081c69963013420f4a97997a330c3078cb0951b57549234a87951a2a5c3078a869fef3fdc1614f5b81120bec84a40a79ee63c047b38f5b014e3c6a9d5c7210e3249da824ccb5209133ae3648ceaa6ff195c316937f26c24d029d4c6cf096a12dcabc91e0a74b0fe4a9189cc9d7313a42758eb8a747096434c53978c7639529c5c4912165480eaf186cb24054e1624c8696a43305441d592189bff0f846ff53838afa2b5a6e0c16b1b814dfe2ef91e704ca179a9bcd3612a294db61248257005d4da625892589d5f04445674e9f9d6a3a7c2e68eae9d3b3eec9724e839d06378c74e52cb8a3a4b2a98ccc9b0a3630f2980c3ad26014bee31995e6a5db0a5c1d152e186120c1478652d18cd63c2a882c33122094b2612c944ea58f18bc12c9600a57f0424b5d44f58956159427a52b594fa1bbc5b0413198f23232091c123026200ba2b1c1d30ac5400e37290029c0718e470152a5807210a2085c30902154a7e24496c4a537038ca03528b8dce541246cc62911b149fe04495ba835700a40d543478b8e0d1a00cc5c7003106760ee819ca4bb115cb5b516988fe45a2639c63918e5239e37b88e696130ec45845257806655727c0c1811f0148f637b94fca4731244a1a48b382ce22ca455c4e9115528c637f8a309eab19447aa52178e6255aa90ac0672895483e1ab95dca3d7123c92b4fcf86aa3f3a5ecc49317b1479624195caa37f07b496441ab803a06aa472c34b11c90b9637382e49bc3059c6f050918db24242518c6dd146146c628c9586a3431044a14503b8cae540a819c35324793d5639790329e774f548fb476780aa40ea2b1c0d504050b0e0ed953280271df43d68013233d029e10c938320ea1d343d687c30f661fd43d5908f0bea0c2c245823d04d60b1c7aa80a71cbe014c212800907ca5a447b18def08d21d9c02392e705a20b0c79d40a78ac608649c190750e9a1ecc3fa87ad0bea0c2c245803d01b25a4444b8def014e3dc480382ad1e851d9e7a182b101ca1a3c3b380468ac70044a4140a7814e201c345849f09461094213845508b2158c1ef8f632a7e3dba8cbc5391fd942de0b590b6a10b035c842808e904b07943928824a32b15348c7c7310b49462609a8127159d461e399956aa30b0fe428c9620a30351244ba51738aaa04bc90b5163894e479289ec653233144ae0138fd18cb23f42814c555205144a63279562a213129c37085190e0a51d44428883111a203c40c884727b2400427b949b0b32010c0ea81630236038c3b9912aa1d7044c91050e98cba264a86dc41309b942b62dd9393215a180285cc63323b942b618f907ea13b196491c4a5f8c6a297a843d2d10e0541fe2498682a0fb19744cf507b8c6a515a83cd35305ed41de37b84b10a0141ce1db8714a0d3196439150638daa4e8a31bc5170c6d41861fc950d29b2173a65fd43b27b12d6e36b8b5a9973393c7d883c2996b32d465c866b197d32d633086651969412665e8cc30cbe3302803c2df01ae41da51cca3902ad400e2da866b0bf122560ec81d711293f262a581ad2bed3cf631795e6981b303428e89f68f0319943c04f37ac821aba782cf051e953bf607882149df7141c07f865a9bab1994a318dd50bf13be609f837e9de306b47ed4e718c9e178272bced91d4605a46f44e4f863a0a1a71cc1f107b9235621d88d50c89386e2d889cc9c3308f48544e17825a483a70ac03f07f653ec0484e138a3e40fa708c439200d383e28993c89c173bdc77e837b1d3d382670481cb035a505470587190b5921d623f88749c1b07541014e0b9c12072c0d69415092654ecb228c0e9c13152c2a894149c0f05c48a74e058d9a0d541a993412751380e3978de69c031034abd48218266049456747fd86d24aca05ac661151502a6291882110461fac3cd8423016a02a4101442988521ff2243c487256937feb48847f2749013e0e5804f0391))) (q (ReplayFast.packedGroup 6 0x3ee67dc8bb69f0b054c7c24fb9a3963ee4aa6c6fb0c1a0a0c9ff9555133e053c9eb94c7005e41fc03d83152a8b10cc02c82b4aa6715d4aac53b18802496227ac5650dc23eec40c93b10bd613d2094c129005d548e28b850f13b953ee2b284ab07360e7c1e7813d03f94ef61aa93bc9f733ee45db91cb8c262eca819d0330802490a7dcd1cb29f648f44de82830df218349ff8b8d17762df428b8fb92066220c5cd8fcb11f940ce36b84b32a4640cc09a8c18a9f753ec28e8023156625e45c6515386a2454c1e254fba39626f491ec3ab041e0a0c3068083033204ac09094faa397472c5d351539dda0e8a8a8c2852c05008e37c82ed069218349a68023074a4c44141915107360e7c91e9152aa471b5c259903309ba104c2058401268d472e8e58bb6aa1b1554306950caa0b223c01351cb8c262ecca8283ab23955436a919554a3970d445dd94fd2a1a220c1e793bf078a2e6c0cd907d239554163098bb32a0a547c1e7950caa4746249035515a0fa3cfaa86cbbb137a267c28f865d1e7d5416a8f83cf05064cbca81cbbb14f62e32a7ecbbb1c2626f2a7dcacf2c053f3e7e79176a9ef0e5cac254f3897637e2326c8831f76221442f80b50c9a494aa77c1ad0696030c87481f9248d53a61fb9368a5ab1ccc2a785aca36b04dc9d4940e9dd702842ab81ca80bb04fc02e44df847a137a29ac5570a6937ce75d8df302d23baa7b0d13d004d245e1ac865a89bf0fdc96a42619f66136a127c4df122e12dc25a8261049e00ba7a9c0df236939660f4815c88b7116c7a9845908ae39627a9cf5108ba396a22dce5d1ec2116c7a954cf96064d6a18bc555014207340d4887f2446093c18b54cb826e31aaa5dc1ff20b152de13f9388a94b07d42854fa1989653ba707c137269922fe0f88fa08e934e3c3a48e0e8037006c45f5461803651827c2c01b1f094ff600d93fca7ab006c9ea4eaf80363aba42ec01b10b94fde00d93f68ecf006c3b353a980364ea29b6c01b26d9441600d91048247006c091537f80364dfa546c01b15194de600d9378a313006c8c44f3780363cda886c01b2219314e00d8c529c0b006c70249f9803627e2439c01b10e50e5e00d8396a6df006c9b74acf80362b3a6fcc01b1bf1208600d882092bf006c4af431780360c5a6efc01b1bbd404600d9010a3cf006c8f3549d80365272454c01b11513a4e00d8e92a937006cab054818036577a909c01b2425233600d88cca807006ca014a5f8036297a9a3c01b268d4cd600d9334a663006c9984a71803629c252dc01b14b53ed600d8fb49d03006c74052118036484260cc01b18313eae00d8faa9d97006c7654f8380363e0a983c01b260d51d600d9578a8db006caea54578036576a9a0c01b26814d6600d9358a103006c84052e380364b8a955c01b25553cd600d8f348fdf006c3f751bd803646f28f1c01b23c5454600d9150a2df006c8b74fd580363f52067c01b019d00be00d802e9f67006c7d94c018db23002a28d3fb0031513e370850f238d512e8348346a87b08f498d50358b621bac81a543b87125082a1ac2bd06464d0a950c615254150be35a89cca84b0d7443c4b0787f2461435886b3160e173aa0dd53728a54f7628e92a08a6b028453081cd087214d29cfc23d162d4d7e32c80a105e94b763a3962d0d29380e3298e02a58310ec9a552a1aa6e52ea422c8451d4148a63678ea0a34b03ac19f518f847a044c9114217842e4a82890c5471eb943a643f8140a0af006c82b4cbd835232f2863c2cb0aae028486383ed07e24692863c01b266a00bc1df935e8283006ca23920105964f5206ec0dd02813eb600d81331f59421e7dc8bce8677006c050909d06660cec2ab9283039a51840af848f244651227dfc28522413e5607f81589f0f3efc0ac4dff807237fa7bfc3e107f5245e48b836e9ef304dc8f086cf09b93c9e09b91e10d9e136a75ec51120012b8e2a39228924741d43a691ae923b11fc21148f78c2623da48bc6cf09bd243e12a91e092133e1c79385ef1efd240e09b88ce91ef1b7c32f908691e33de475e48df8ab65112452c657152906560968c6a818b076410140c3869622b205dc74927b101ae08993d880d313b478d406782264c3a00dc0670036243c452863d0c6a2474484946d26cd006e86389170186031405d806b00d2019c31486051f96065432e82b906460cfc0a382551212006c48e88f12ab6237a00dca6f217a006a478c6150dc6421a452c06708690656061806b00ce0ada061c0c31245031e32f86928187506c0ca8903018e030c035806911e223dc00d858b0ac24e7c48e8a7b0a263c2c1e794810cca237c452890e91e301a496e93b50ab243a4a524195a83606548c788f6914b0d24b184195914a506c571891d0dba1c14442880f0d12031c0628069032a23c496085e90cca1a147ca84f31d8d23c6033860d0c2a10cc48483f70822400447852c180d24b0476284f31f254b06314890ea3433de475d4195914a506c571891d0dba1c144418fbb296606543934ae38d12031c062806b14de243c34286651f2a3cbc2f78ae2832b19740ca890e914b506c8c788a511ed463e03492dd276a156487492c1123943a687494d3121d43a603593dd29ee183487448a580d2019c8d0918f123a143c28b88f1114a083c0978190a31f15448c751a189c61544a0d80c70186) (q (ReplayFast.packedGroup 6 0x2dfc9d08815111a40fc5e14c319c0a55a44f193110046009c32b8a5f0c1a179c1fb8e051c022bcc2de956914f606ac61886df0e0a22144078b8327de2e82579c0230c1a579c01349e3aca2307c28f89e2958f2b1c55b843b15e530c65878c311976320ca6f8a12a5a3097c126802e82473ecc09146b98e0a221440787cd0d720d92082c1051e054b262f185e70d9658324edc60d0bc6276c2de85bf025149de32b9378a40b4ef42f1509f8e6a418a702c0230c9e381479ec6d5181d048e091940e9c0b008c327860d2b12297c00e8e0508223ecc09384dc9c0b008c3278a5f0056007430695891c0a3014013833904b23edc35786a90e36197499a81a91f7a0f3c08980ff067209647db864f25920fdc37f8f3d14621ef438288851106203c7dd872909aa2e1a7dbc08307560aea79ed3b51e793b8637d8e13897a383e0a985069bdf09749884c758a32143c5ed4c05804629ee30695568b9718349a091e70bbd05160a285cb1715292e306840d085927a6a9f944892b337bc744816f1dc117162ad8c9684ef404c54041fd97762ecc4de8b8d176a145c968402384ee171470781fd0046183446195c084ef07f42e2802304ee25644efc6d710a218444df8b8f0a2e51424acc02303fa171436b860d0df612c498e93691186505420081b5271e39fa428c54d0e6649da2e2c02303fa09dc30688c310a217145dd8bb316fa2e34ae08349289e2ed4430889b2b2923f6a91963f180513d627a8c050a2e277a428c8fd004609dc0fe85c5267a184437f8b7f135a26fc5b68b8f12f20fe43218ab510260e941a4836b10a208f496c8bbc91fb008c47e81fc8b8b154430687330b4a22442bd910d0d5243cc8898fb689eb147428789ee88df404c63441fd88de2e9c2378bbb12b207f4525846f004617145c689bd0a3e540ca7e83cf11064efc27a8b9a8b8b1b5c37d85c492b30eac0fe846f204a020c5c6851306a254bc8ef92af08261b1c25b940b173507f62378ba708de2eec4ac846f14f627a452589bd16fa2e343a48ab3074a07f24acc46f177611bc53d89e914960d441d586df16fa2e34041818f079e0f149df819b12b22e6a0fec4a70ac21b7c6358113289e49cc44d880d2516206463a418f8ac2129c0fe9269249e044c09e818e94f711bc5d3846f2ad2384cb378a7a9c2755a452586df08de2eec5be8e132a0a2aca709c9bd2a021c145cd8883240a4efa4ffc9ff14f714644ee4a4b88de09dc5d9446f84ee18442378bc28b8b12c47b085550e32481c8c991e9024e100460c8767004e4bd497b909e88df184413b8ba92ad2184413b89bf08de2dfc2e28b8f06a2184413b8e1314f60f3c9df86871739171613b861100461bec2e28e0f1569171630884b10dae0f2c7b0855514961c6426d919323d20ce4093840118321d9c97b82f088df09dc3089569137e11bc5c78749156a0e9463581132c7649a45ce83cf018511be1a8861104ee008ca4b8ab50db20e947f98c6b047a096c12581132c7621745ce85af08de5234a6c85d488df0fdc1fc8b6d0ca215242e2846ea92f1b7430895011c262e7444188ad240b219c7dd83cf2409502eab194faa13f06ec17a49558972427a0d3cc8f0a9606ac0d38954a4a302f492853f580a6073a9e4c413279210da270c413086e012427053c9809213729dec28d086148ae9158898a47b0fdc80051b185960bc28a9c3d907b6033a843cba7272a2e6a82ac71d0e2e1aba7feceed283904e61a4838902b203fc1b64129827204a27dcc5552ab9384639085ac91fb1ccc3068651230e3cdc96a4277804609dc3068283133e23f47e5867b1c222f648ac80ce97b315f42c08bd89c231834aaa86cb050623f4a4b8ad72936443403d954498b3016421842778c1a008c14188fd04ee4ecc4bd4c0d981a27de287851713cd25ee2a891e3241923f633c860484ef3ee413b897b11fa2e344db8b8b17222ddc28f8e13110a217caaf865d1e1624d42ac8e1120a923f64bd8fb904ee27dc5d389bb17562dec28b940b110a220c42f93ff05061be4aaf938f0cba23f478589351732156470849f78c1a0a0c28989f692f74ffc7dc86ff04ee008c5c38bc9138e2e5c5dd85b3210e221442f955f271e19743238935057a10e44bd8b7508762e940d683c893ef40fc4418fbb2516197430248b7916e316428f89f6916f144c45b42779ffa09dc1d28aad15624ef455e4ffd9f7246c437c82831ffa454c1e795149ffb271c4bc8b969f733ee4011427780463ee48d882830bd21a241b98f1b004e0b4419c8f4305fa09dc7fe83269f7318341d5808327ea0ce4013402380463ee28e5c401005d36de1d58db68047553401150338c222efa011c0231f7355847dc40239f7218545c991cb1f7218540118ab91f7218548198517138540ce9ff82830df2185491e9033271e2e8430a93c9110623f45e6523d8c2a270c4bc8b82a39748f47dc91cb2ac1558e306827d005e100421955618c22592a9dec56122114e3e2aa86cf1f0647a620991e8a3974ef48e580231f721854aac903f11063eec9c7955f0cba2eb49458b92aabf155414186f90c1a180caaec6cb2312136a9c7cfb90c2a2ae47dc86152ab240fc442880f175a270c5c9938f17055566aac8c550a2e2812aacc51f0a2627ca9decfb90c2a2f328e5c3ab0c1a020c14182b70df24ef49ff936d004d) (ReplayFast.packedGroup 6 0x17fe2e68616835f069c3068c3103fa0ce430686a90cf2194c357871b1186069c0118a7f0bfe4d1c3068249035e30647d98acf080210c41fa828d089e3f2c1c745ff834e07f453f83390ca60bc41658437886e30622fec2491f66496c093936d086f100474941a7834e07f445e83ff0046057c306855706724274a158249035e4db20d3c1fd0c1a10dc0d3865300460ce412a89ed0d520bdc88980cb21da50740dd92228a174c3c9ec8c4c886f07f43068653034e1b646078023069621fcaf7833904aa27b4354922305ee0af4165865d022620840dd81c129ee507421b95cf079e3cfc382842d110a0fdc407885f09aa30b45458c3a835f00ac00e933522ae00ac00e81af03520d6454683c903d60b9c0e541a783fa008c37f860d036245640d341b18672194c0a382591685069e0fe8a7f0c1a230c19c80230d5219740d385fd0a1606c22fec60d2046513a0d8c02316ae06c4382450b828206b4249914b22260f1a0d8c8831f7606c43088e4483632ea49ca8bc2834f07f419c860d0d5219e49d980cf0ca61abc38d905514fe230c01186ff034a069c285843501061ef437b8e39085a06bca2b83ed0cb5069e0fe83390c1a1aa433c93b3019e069432986af0e3629fc0a081b103da11341f581c912ba020c0d3450b8cba008c306850b156e17f411e85ff1e7e3c2c1e78ac120461bdc4ef45ff95ee2b74565961b161917f601186ff0c1a57642ff85fd2046421c1dc8ac11f45142e06781a50cba008c306897b04921dbc81186f713be07d40fc88bf072e142a4efc1af13bd1dbe011844f03a217a437f860d2b9e160c38288851106217c7dd8e452ad20ee421a8f671daa3dbc7a18f63051a1204072852b1e36311c3b78a8a92f7197401186ff0c1a57642ff85fd210e25ec81183b91e0125ee01195cf20f61c142e68885105a2b1c3b4c76912f5421e37f860d0046576413f9023238e527283dc0232b9e1c144418fbb1c8b421c5dd4b43abb23ec417841b18a9606c419c80cf0cf6391253fc09b14fd277e83d936c836306c44ef853f0d9e49324efc1b10a8106be015801d2902515c16481af019d052e0a5943892f758f45c044e18dbe2d0a0fec1fd063f1b54327944083fb0c7c2aa897b00461834013933d0e6648fca0a84e1112215649bc81b5263a277c0fe4c01826e4ea492d431f92f60c7c5dd861117850c7e4bd80230dfe183499e80270e66154460088cd0b4a483444893bd0c2223f42bd91e3221a1aa4879831b063e47641e180252bb20ee436786c906b209a415c802124293006013897b1802006481f88831f76221442f8bb3176a2daca7894872b2a156421d86cf24022e6a600cc011fa9513e43e861113fd502e616851d142130d661a851d142d4ef65bf851d137d4ec61ac93b0992f30d428c8c96a72b4e545ce53b184ba3f6c0809222a7270d2caca49ffacde27fa9bcd2470d9e4ec4a3653478aaa409497a4fab882610047d552f58dee12c41b8cefb240d0db61b8825b04960db2948c95509724ee4aa3497b804e18349d9897b0cf253827eac0192b8110de01186ff086e3f543de44378c1a1bdc0a78fb71faa10dc8e3c02b20f712ec32d443784b610da7eac3b11c2d3ede58b8fb706de04cc1cb8efa9f6f1b3c1a7865a886f183420f836d054610da7cfc6051e4f0a5c21a437186d60dc40998faa9ce3183437b814f1ce21814145860d11ce36f47d6836e86db3eb47d5836c9ce318344738dbd1f5a0db2722c60d0d5138e60fc81f50a11209624688249c230d2c7f98e111c723ffa708c34b1fe647541e14e058dee4ed43034c83946609045954c378dee4e4a618c40b08593016327825d1f6a39c4366826696871b843718b42961f155409b92911e4e136c25b8fd495e7097458b465584ba195256cc55929912b1e1b1948e958747647ff81f12c152a463998e4494f7046428e87050d7222142e6880f274129b607f92d693b721f430989e285770aec1c382b48bc710442a685e2873309744ed40238732008c20885550bc7183496485e309b116fe36a920b0b7e4d1a4d1d2592592178e25a84b725a10e660118def0bc6184c1cc8c051569178e0118def1c0a2ae41ccc3990bc6184c4d18023180a29b43098b7e94db058427a8a310e0a221440783cb274250b41fb8a6d1497195c83d43998bc6184c011839914f62dfa1ccc5e31346184c011860d14f628c44df83ab171e143c8e3889b2aee195c12c8a5f1f6e05241cc8bbd079e494c5e149a58e3238424d1ce05004629ec33e956915e62a444d2861313462b1c28e8a4b1bde54cc55b8b1315862bbc330843b1f3e59246184ac7804629ec54889a50c2637bc56a49a39bde268a4d2c0231c0a2a44579956914f619f46f78ab7161e2b6458e89a5294614745259533158e524c7cf8559186311441f8934e95232bcc011956914f6178c30989bf2a662e745e186dd2a022dfa2f1d5691c0a270c2f1851d1705178e70280232ad229ec1e58bbf13861b7c3068705110a220c42f8fbb0bc630fc61b85e786a256522f1c6df0e0a220c7dd888510be203c08c93a10d720fdc11e85e70bc6195c3668a992b2a2a42579c02315e609640134af3804629ec5798c310c26320c988860d1c0216f455b8afb15862c4cad58aef004e195c0d58a5e9907008c53d860d1862184cab4887d004e195c2f383f7137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53d22f1d0f10af7015c20f44979ef23eac8f0415386921be41d28283073e1b640a9849728e912bea1e8b1684e712bc139437f8b5a1ef2113c34b0c52089c12d8fff158606a4804949a85832e043268b8684bf501c5bb41a78c5243e4218414b9722143c5c041298252100421640fd81fa069c011860d0dfe0b040a594e304b24d84af381472962292c32b86cb0d9a16f42089341168632e45c181ab035239e41e482e304be020c0908cbd207a0ada12fd4e305a21bfc1dc89c30a3a3c047b38f631cbe00f4b0f414b858203f40d380230c1a184c12f917306fe0e649b095e72962292c2d785bd07ee4d0409081ab0af6083c0a58c4c8af715ec5d48b2d16fe2e7437183430a3212a4996457b95aa2bec55195a315dd0dfe0a3802718ca313409093ab14bd097e30982c101fa069c011860d0dfe0ee41bf85e30aa2097c1cc825926c2579c32b86cb0d8a2d0c198867d050e029c27a93b51df61404625857b25c607221ccd5771569097ea62814704be0e641ac90450276100c7e4898514b50e660a394c50b761c14b028fff073206b44c283f50d8e48143034705828e16ec20183990e0a3f6c0d493408e0b09fc15982b704760c3c040833e873351ec968437f80460b0437f83b90c2603f40d38027028e52c4525841113b63d9c5d4849916d90b0607e81a7004618341cc8c4704ba2d541b781130582099c0928c5317060fdc5af948f0a3a270a160c0fd04ba18345aa836f0226311c1cc861304ce049462983f705824ef4309802316ae1c14442880f09aa2dfa160c60d01fa2d5412e836f024a099c62983f70226311c1cc8023186e573c3ca8705110a203c26a811591063eec5c08b77170e494c34383cf01862de207ec115034e2c34ab481a7022a0b0407e89c3135629ec5c1878706fe25e253dc02316622bdc5a249ab834e045416089c30046183437b9347029e2e0c37f83b90a3a361c53d8e8902322ae23c3c1a7022a2eda160c0fd1976008c07e91b5034e04541608b5f146a2edc00c825524461c140898885101e16e49ec8b828b732d7c4f98c09209a53bc6244425abf24c32160c60d044e095457041158c2618545d981150c2a03f401195c105822e3437084250f0e083c5be850f0e0a221440793d90226317a212c0230c2a04545958b8d01fa1bfc4de83b9068a2df4a1f8ab2868b2bdc31b42c18046185408a860d0dfe1bdc9a3814f2ad226f41dc8b7d0a3a361c53d8e8902322aca0d7d60b0785045630986151766185407e81a70046183408a8b0904aa46d4113922302260b044d581af197e2d02160c61511fa1b8c3828885101e3b2a113c6f7022f053c7db41158c2a008c1a5925f15c22cac30a80fd236a23f430986e30e0a2e344428883101e20644858bb5120e26f45248b7d1d9604fc75e84a70226045c08a936309ee488c1f08489084a08f43f68739058216e41a28221044d2b861a5860d0dee39c40a78fb723ae2b0a53dc6f715c107f612a9223069615341c1934903fa136456784010252272613f89c881fb03f401181a71662008c30a80fd165514d61fb85348283152c9ce921f03f6026c2cd855902811e1ea9791df0826100425b936d03f903f6ab480fc8e931554903919323d2049c200946d26da00bc16583c904d706ec17740fd834e03f458680fd0c2618545d940fd81fa069c3a4826b176e0dfe3718ab9170629ec4e1426b834e03f43a4802700461b8c30693470f0e385c38288830fa22ae44e18bc517260d0c2d9813f20421e841bf83cf095609ac5d08fcb11591d2607e80230c1a18540138ba7137a1e1c7058ab3171a1d245be4e399cb218da705c615137a3f4c4418fbb110a203c5598bb516fa584c5cd8bbb10ce1564b0b4787937a2e9c28f93470dc61c14446878711061f4444287cd0dfe0ee45598b8d068604fc1bf902104d60f3c705811329da05e411e806d056d382e2aa8fa11cee0d8c70582570492098260fc28127ca41fcaa340fd8db21b8c0d3860d1c8a30044f1802704aa0d2c911887f022620843828885101e03f471c86f7029e53da07ec0fd183e54c43684e458dc6185401382551c8a27fc3828885101e3a4c91181131d972e349ec8b7c988b4c3c6224e93804e095436c860d0dee053c1a5922310fe2084a7b4e45921e3de49a4834d0826472a71ccb8324e62e4a70bd5590c2a16da4c2c5bb089e481424886048f27153497a45b78f262612256c661251509ce3e8813f20420dfc10c830904e61eac39c85b7095a1e82570cefb0d9612ec1cb93c715c132ee1d8820f1c2d30de5aa825d06de097c2dd86d5186e09fca7b4c658dee42b4a644c5fa8724a4c9f54c4d81061544107943903324a4cb0a4c4784ba2d541d8836a986332bc3088cba968b1bfc1dc8aa5938618dc5c94979946a008c552897916892d56366834d069e4d04b234b3b85d64a1a1ccc41107312c368198bb695ef056ca2d84b7281d283662f861118c9209e4138a0c95c3015c21949c9859608ea0fec1fd1f65097e12f89c88aeb12e42ba94dc946b28d4604851d13e52b2e0118b510c222d524efc5190a1e2b824bdc661194d25762088a4a83fb0b2ca5b41af80462cec30a8b38834f07f40d381af0edf155409b824f0826100412a8eca8bfb1044b0041af83fa0ce40d781a70ca6008c37f860d14fe17f45a1461785fa3e5a0f8c1f121d9) (q (ReplayFast.packedGroup 6 0x1c044418819110a203c2708b8115262e4425384f70ab2488c8748113261e2e7a139c0fd02721c1c4428ab7025209ca212d5990b662b94193c23d058b0fdc113427184ba18d4133c6570b0d09169d88a5e844b025c06741fd8c6a3dc2035c25d14c201ac1b74139ab9e03f43808885101e04a40fe8b2313522c9409c8117285a2a6a09cc1fd164a04a459184a72b9e03f4380888b0e8e2cb47988139166203cc47b80c7044a03943db413981fa07f459281291646129c5968f310682573c380863b048a04e4595825d0c9e099c7da4139910604e444242458c7609c20fec1fd048909b60ae929328b6535a122d5cf01fa1c04445874710aa221442f8327048a2e3c5c985b504de03cc32f934511ee031c2fb884101ca1fcc3e282d50649091634083272b9e03f43808885101e04a4136825d048a2dfc16289be848b18d412e8e012b9e1c044458747110a217c40785b5048a26d44e189b316064002122c63504ba171c1ad95cf0e02222c3a38855110a203c21282451e11109612e8b83058b2984212426d81fa1c04442826d16fe2ecc572953707ee2db445e834684db03f4380888b0e8e21542da82c501e6197c47b80c70bf2039413687b785aa1eda162c0fd0e0222145c18bb715ca54dc1fb8b71117a0062122c5b504de03cc32f88f7018e086c16280e5064a4f0c1224681864e03f437f83b91ee218d43408b8f171a084c5c9468181fa1bfc1dc8f710252256431b890d02ba0a6c15380c901961a040534959936a26644e184a706864eec4df490d8c6e0574a2d81e912b11e964cc876f8796261a193c63b01fa1bfc7b883b9180a0c9a2c3c587082a3ed2219c74526fd0c9e07e81292b9e1c04442880f109a24f41fb935b137a2e3475e8b7c808b0d6c34482d104aa0ce44f68f091e8e3ec402283271e5a1f0c13687a484b718bcb004129825203f412d4129825207f427080fd0e0222144268b2d165e2cac5a7935b07ee240c3808885109a2cac98d823d26b6222c3a3885f0dfe2a6c64183f7165a089c5908b0316620d1632983390c762d0a094c0fd0252096e31a8432825307f407e8345158a009c2aa84e10e02221442688830dfe096c3b783b915aa04a41fb935b0c6e26f2094c701110620643e8888510be04a45598bb3137a2e9c1a1813f2042583c75a83cf173618ec4228a57176d04a62aa87011106222c3a3888510be213498d85b326b6474411e8045044e04a448695b7284d24364cc8aa9027e2c0c75a863b157104a655a89bf121a04a256acb8f171a2ab42da935b147e509a562c345004e2e444e085550dfe1dbc12d83b90c6d2a961fb8902868b07f427080fd0e02222c3a3888510be213437f91b512d22bdc1dc8f711d6618ec5498aa515aa0d144df89bd158a26ca56acb8f171a2d94562c5b5299d10ce208843325920a8c7b8426f8b6a19b41374ac39f660b2c9c44aa394860f2c5564a7b81e650d447b4a618c6a2d5218bc137062d296e314955494071bdc5014a158a322c1a4eec5572895276e0728dd893a71b8495a4573890215ca3a1c0e30e851956071865490eb036c43a45fd8c5a17f2082c4d70209230e31d88c29393170c7df49858a96487a1bbc63106ed25261898fde9153030445441ab805606aa436c0871c5920de1c892be87271b9c1c947d585fa401a195c03325d1035e06b832a815b013405645538aa628523ddc1df106d1e9e07096a4801f0764007457383b215ca3c3c4f518cd1da607495d68e8711fc8b5465583b2571a30ec48f2cd90c1618287ba87071bcc562427397022704a028b9084e31bfc1dc80fd1ee1096ea2d8fa084870f2c5194227a6be1f54530421d8c523dc20fec11701fa18a437f83b91ee104a61a182732ae9045e08b86292045045e08b8115044e054c9884117822a1bdc12a888f0c52045a08ac129022a009a09cc5b3027104a612a81150dfe0d2c91181fd0f7a0e0c9a48629159e272409441fd84aa488c089834b111e051c168811506b603f4383888511062134407882d10be243cae78ecb03fa1d0c9ad931b0b661e9c1fb80450486086c10e91c50f4210e42528a611d42413c3b441fd97562e049398b90835f40e40d74139894e51a443641158f0e04e41a581fd0bd203f408a825b04e20d1cae78b7d171a26f45958701094e04fc44192cd1032044c9b184f7244631ac2448fff054a0a2c151829d18963a9c6fb89491d5509c630e865484b704541a581fd2752478409b82711ffe06a4a3a411582720d2c0fe80fd236a00644c295cf0e022214407882d04b618742dd825d2c8e4a1491183f70226523c08a8b8284b70d2c5b58b7d1d96044c911825b1ffe3f240cd95f51735261607e95cf176a2e045c887010c3a16ec4429647101e48f209cc34b0df20a0c1d29431073e0f6c09c47878dfe46d44d645b99706506c5b8450b9382145c5c841fd8db24fec12a888f03fa488c089834b028e20844e48fad0a16196405089848a1753bc07e95cf0e061e54442880f06961e1c2dc89d30a16422462249d397aa27746168c031672026460845b9a9de573c3818885101e0d2ca5089db0c9a16e44e9930d0d0e30524edd5cf0e062214407850b170d1e1e442880f01fa1e1c4ed850b2112506c5ef49db9876301c3438c1293571a1c5cf498587fe3f8a4bcc09f00ae11e23c3ccad18ba1a1c63d4705a072) (ReplayFast.packedGroup 6 0x58448b98b6b174e2e34033d3291735011603389c100ce011428e8b810272011428f8555096213641fb806717561e4c97f8bbd26ce2ed209cc0450a2e2e44033c13900ce26a209cc0450a3a145c03380fd164a2c8c9a395b916ae0fdc20894a11655019e09c89c700ce261c07e90b1110a220c42f8fbb079626641a59595022e26fa09cc0450a3a04e40338b870dc603f438188831f76221442f94bd0696565408b8b7e8273019c09c8987079630044cc4139857e011428f851700ce04e42a692ff14860f2c6008aac8273155409c42bf808a147c28b806701fa0afc60086e30e0622144268aa306ca4da215fcb8b05b24cca138c62d1c01019e03380fd057e30044da89c70dc642c4442885f058209c44de42c18b6652847e683f907ee08f411389b2857f01140338c010a3a147c5bd8551057e09c45be42bf8dc603f438186d927f20b045c1406780ce26641a186e3008a03f437f82bf136a26b428c89bb17fe26e44e384a921623cc444289bf10f216cc0a389bc857f019c4cc83430dc6011407e84e112ba0afc4de44e18aaa26ec28989b725fe56e4ac689bc82734bfc5c54067808a147c28e82d10dc603f409c88f311de2dec4618b83170e1c0c330888b2b6a264c7e0874700cd04e6022851f0a2e257437180fd09c204e41a18ab3155a53a4a5041398e060afc5c6936902722eea15fc703110a16cca50887907ee0afa270cba717165634adc43e38b3e40140ec906e86eb1c04442884d26b60fdc98d823d0b66217c2dc8227149d0afe252925884e73fb4a244245826a049c8f3421d917a3a040af413991063eec442885f268e10042098bb3022b51b4aca406b955a2aa43218aaa808b0114597804500d603f408a81170272087412e82bf110a220c407885f1f76091210ec045043a0064595421d843a045408b804501fa0b4415f888b0e8e220c7dd88dd11c209cc5984245a3860dd4591421d822a04e410e804500320914595421d8db24fea09cc027043a04e40228115022e03f412a827116622cb436f91cf07c60af49af421d804e011408a811701fa10cc5ab821d16550f8e5948b2316564614590413982720456022811504850d961fb935b2b81090e1218a9a822b0b4402280fd11ba238408a8b310e0e222c44187471f7609ce59a81fd8cc2405ca3895bf00cf39ec349404584e601145e28915122603f4371870111063eec4458747110a203c03584e303fa00645da95ad022e0f8c12e8bbd1702009c2c78bc92952518ca5995b12b6a0f441e980e50902488c03387e483fb09cc0228bc50dc607f41b2827117690d9608b8bbd01fa1c04442884d28520fdc4818b81283622f45b741fd808a03f437f83b9156e0d940fe8bb486cb01144e080fd0dc61c0444287cd00d60d945c081192a02506ca768b9f16de08f44aa91a7220a42721b2c273008a2f144e080fd0dc61c04442884d00d612c41b2931d26d20fdca148bbd09371bdc77d436597560b445e28915122603f43718701111a211c445874706ca45b45b74365a88a126460d93e703b21a5ca3c830129750916327862f2b120912139c365008a09cc2e3862f18090f8e08b8bbd161e240c5348bb486cb09cc02295ac84e701144e0806b01fa1b8c37f8a7f04e6045c31183b9156e4d1c5c081192a023a2c5cf95b308d509ce02286ff04ce2ed419c80fd0dc61c04442884d177a16c41398255213a2dbca9b85cf154a2e02139c6ff1c320d12137cb6308762de2022c26f008a01ac139811704ba2c3c138802701fa1b8c38088831f76221442f880f06ca0dd61a5922317fe044c9878b9d2b2a2e921b2cb8714822e0c5bf901705aa473a139c6ff077203f40fe804484df1bfc022831f04cf18bc12c814704ce0d12022c6e301fa09bc08b80450e022214441885f1f762ecc9c98bba808b011400c426f808a3f5208ac6ff07722962022c04500d604541378117176603f4371870111063eec4458855177619ac80192e5079e0dd406194ff1e6109be07e86e30e02221442f880f0f9a26f42628ab3068604641b2930f158e08f45cd958107ee219c2a584b912aa2ffc0d68ea10d6a089ca9f8c8f2b91045608a8117008a03f412a86e304260876380959904de2b92109c5b30dc61c04a0d8885109a217c9ad83f7044e2dc41098b6c822b011408a806b0dee03f43718701110a213498d823d26b60fdc42f880f28361bfc1dc85b3098a089c55489b3068604643148879261e3a2c2528b67191e3a84a9f9290822b03f402286e30e022214426931b047a4d6c1fb885f101e220ca0d85b3044e2aa44d98b6d0232509c98784a516ce3a8421c945916e9011610e804500322df2022c0fd022a045c10e804484df221442f888b067227b4329863b057a3ec44b091c507c63cb4a418f92808b09543718b7d16fe16cc38088851116213442f88550e8e4d6c13783f7044e2d8c0228b031705011631d8044843b045409cc2d900d504567ea80fd022a1bfc1dc8b7d0dc61c04442884d263608f410e81298dfe2dfc10983451705045637f83b900d603f47b886290c7615548b686e30e02221442f87cd109a481c8c9811307ee4d6c7b38bb715662ecc5b5849b11ee4f3ca8494ec80d704e45c882730b0e03f408a84e102721c04442880f025201ac5c045878272161c2e3c0191769161e094813904e6045412a80fd09c2))) (q (ReplayFast.packedGroup 6 0x1b8c380888511161d1c0b08913122a223442380bb16de04e45da86ff09c104e6a72922c8177126460d93e7288a1a5ca3c830103b241c2023c0670dc6011407e8b9102722eac10780472506044c097870301762e02023c067172204e45d5804501fa0d140238b8117920d94844434580ce2dbc5c8813917561b8c02280fd176a098c5c0850f283504e603381fd178a245448986e3008a058407e85130e02222c4468747108e04e45b786590142458c5c08213ac22011209cd3e70932511460d81d90d2e157c180907082534c3c9f781130a69019e03396350089019e0338139008a14a40138067808a019c0948213027203f4250874b0dc61c0c2fb8bff0dc61c0c441837514f60d14a628bc286eb53141ba45f797060d145c344e18aae427a250c6ff027204a42ab909f042704a409c804501fa084c05086e30e0612845db834517751286a5083f725a5084e0228067025203f43718703110a217c426821305b21284257c5b329420c9e193931a894319645d38ad317350b6625c8ea1260e11aa109d02505b22df209cc139025201142708026827304e402284af025104e60338129008a03f4371902509c204e43288703110a084c5d38b9b15a62df2109c84d29ca4d6a09cc955234e1fbc84e823d0dc61c0c442884d0f9a203c42f931b2cce2acc5be90eb042504a60228129027217dc096c20f025a46ac9118051014602fc8ab84a08bef0114094813903fa14a637180fd15f2538c1a2870283fb4cf40224139808a2c240948067008a03f409c81fc868b220c7dd85f682731b8c99e81470e062214441813910be3eec5548b7516e22db45ff93452c2e0d0c2948b6682734cf4442888310be3eec5ff8139068a0dd42fbcad92c2d0dd655c8ba10c862efa1a2cba5179a58745e141fd808a17dc16886e301fa0d145b58aa911da23a45b18b750e0652842d98343110a222c44188790e8e3eec263933d03fa0dd21a2c129008a17dc07e86e3267a05045dd8bb704df198456c899282834b0c4ec82d88253009c0228b090252011403390250dfe1b8c07e86630e0605040a38883027214645588345175104e6442885f204a09bc09c46638dc6599c38185b3110a213416c8519139a2da216cc5b31f9a08f4a5083f705b1190e2da84a9284d04a60948026868b16d4a1384a91731050632b86d50a9606ac0a087228253019c0948345008916e63f7962f019d0d165258635082a100c9b0933082834dfc39a413996fe521c5c34129804e16e40138067008a03f42fb81610dc61c04446884711161d1c0948ba71216241c5be8b6b156605045db8c1b27ce12649679479027105063718701111a211c442885f101e1f34109811302822e6ca6a8bba8427194ca7684cf261e08f425286b5173625544338ea10afe10e43f793df0c9504a637186ff15ca56641fb823d264a04a41a282128bef011481280668b8f16cc7e6823d29420fdc381888510be089a2dccb090089161e5e9851317a1138610792d4836318b40d844af8c5a10348f84417a2e601121f1c9df159a144c568436582263132131c12f1899097e88686aa8327413c12f41918b66173c51f87a0822b00b419c936d0ca646c2033c067008a1b8c07e8703110a220c3e6880f10be3eec13181910aa2083c1f18113025604b409093d923ce2ab41e594ed148608f432b85e528e6100c5cb8115171d06460238551041e0f8c096812100d652f2023c551041e477c09781cf0392233c949841d082e06447d9804703264d82131c0670aa2011410780fd0dc61c0c442884d105a098c1b283e30dc61c0c442885f101e2134089812d1d964f642d9935b26360fe45b2832715450d9607e804500ce1b8c3818885109a20b41318b7d0dc61c0c442884d26364d6c1fb8551041e0d941f1c1c9252650e21b2c23d025a52f416cc08306c9098e2a8820f23be04bc91784a50392233c0cd83f726b62e6c56c85308273198c07083e280cf019c09c814505b22dec5c584a701fa1b8c3808885101e40049ec83f7022612bc1318026895f03f455880270686195c798933717510b6603382d9084b52c401342d980ce04e402282d9084a0d36579804484c7098c3a292270d9a0d349a08698884b03f437181450e0222344238885101e009c32b8425095e2ab41a18141209e133479883f7266e2e3a257c6570dc61c04442880f2002129c1fb933709c20d0c2578f3116d913863718701111a211c884855b02822aba257c657266e1b8c380888d108e0d0caba8f310b5e48940a08bbf11be2e72212c88d108e22144168b7702822de42ad963c85b30484013806b8cae297a033c13900ce03f437181450e02221442f884d16f62e9ca0d85b326b64c6c5b483f7047a089c00c40678dc604e403380fd028a009c380888510be1094050865916fa2e342538aa080cf138407e8139028a0114033835b00d62df45c691090ac22eea035c6e30e02221442684ae80cf03f43718701111a211c442882d1faa01ac5c68b6b0282019a035c6e30e0222344238885101e21342d9931b00d60d8caba82d916ee12ac0a08b7889c30114096811301fa1b8c09c81450e022214407884d1faa3b2c9ad931b07ee08f404182d906cb4c8c09442d98e022214407941b27b22d9209cc6e3008a03f409c94c0858312cc60b8464857f514c09cd52f07ee4abc426882d26b6) (q (ReplayFast.packedGroup 6 0x243c7d681bb07be491c1e280cb249a43cc28487bd02621f6c7d44281a9e219aca2f889884d7030c01387330aa204cc1a5826b1bb6124c2d2426b8186026431d951a826702641d8834b069e030c1d986d906b6011409982d104aa0ce453f865327f6031ca77890f24460bdc41081bb29ee1ef42c181311d863b5c956878b079904ce061862306961b64140802728821ccc099867b0cf21a6c382936f23aa0ad4167900f249a0204907413381860d2c1409658818702641d9804501862f2a063c2cb04d5030e04c83b10696031c12e9223008a0ecc5e389c5179e19840998bc10b6a29dc587812523ce2e1431a8e010c322dcc1fb8425079e0f14061819b28fa2e8a212c67f094210ec5ca846b174504ce063825d028e2882063c04501320ecc5e58099076601145e78099076604cc21282d10696011482480c684d70954911834b0e0a0f24198826a818f01145e38bc117722ccc48d891f0c1e11c444c889d109a217c3a388bb279e031c91b869488e35654a3194b310be0f4c1e8886f018e25fc34a4425808a2f2c51a804517822f1c5158a5086df0fe4a6d89cc869f312c92381f5078904ce099883d04aa18a404c83b307621b641a592230b8e044c8f094ef035e0af41a7901f0c523e7c9f285ab0036169a1a7c0450e6a1ef42c1813122563c1c7d38ec308e214cc53e8bb90b9217344d78f8909c2563c26a8f9d101e207c4a88424826720f412a86290dee053c1a7813306dd0d3e37b862901320ec4367834f128a307c6de49af94322874b2f89ae907b02645108367051618a455291d50e0904ce04c83b10266049441e8fac946b01145dc4a218696488c013901f050218a43028aa120fe169a4d8c9b102ea05ac6e849b19bba05b474c42818502402438249a38c52526a37eca3513611b8e62581c88d2f124c2c64533947e2872238cc71144204fc5b043ff8dc61a5c6e440998db22a5c2a8809927f22394906436da7aa14f204cca970db22b141a58ff318d60db4930832707fe1bf49ba90f11ffe06ec2388c6b069649847f98ac524c6097454b8327008a2714824824b1de219f41ff94cb1346407c3b282a71eee1c845f389ad0032026465543ff9fe60974a658a97064e2b141a58c6b24c6268c80f836d08d612ec28385090db6156492692470336011433e9049138a1d941538f770e421c9c44c882d07fe2f9c5d185330a6210ec2548c38958f3dc4772816b1d692b161a592611c2218a41408aa58c0a2a86066953b2a9d2a5e1a59261004d2a4e06694be94f712ecab84a4f96fa4c3c5cd4601949e529c61745c18bda17ac79143f58b820fd43004a69806e3d4a530c0bf01821a1252cc315067d295e010802d27fa113a1ffc3ff1225293e61f9485187525ee61e866118811cee6148c3c8e4325ec54b45438a7a150c390956d0e7529063078a1c947f2d7409f8c6c91cf189c4734a078c72437a4efc0c9017a0cfa4d1cc4b22760f124bdcc310c26185465349598d921b3c0fc94a4928b1b3436490fc922710b4153842e921b147450448df8cbe25ea46ed12d0a7920f61cb949b0dee307c47347f7a63228723f9c3f918791f9674786b4826331e463b81310ab631c23edcf911e56520c78347cd8a2e147c5ed47b796ae1c0a3c9c7af0a0d1d2e25487a08e8b1bdc567860a8dc73a0c0b781691cf91ad694794f3005d1a5e6f18dd681332d4c630809918fd1a0611d801b0c150fd636383f48cc73c6c0b68ea28c875af486e80d31cb917de2fb85ed0bde3d7a2fbcf150bd63c822e3d43b1ff9157e17383c881ab035483645359dee38ec16d8f0c8a530b84aff437584321f54697436586ca0dd2270cc0b027e2cf2250c6e724a622644078ebc884b281c09f8b4a882f566c2d3437598aa32742b287da86cb4bcc3fb87da869b3d7c79085ef1eed0c9e31e87148583183c2d893a4857f18d420889a284c7479c7c191a2842720f438141fd8f5244c42d341b18e66461c32892d50c423cda0a0cc630a2e2842096c4b305820fac2a04067a52e2b3c80840479f72564a022c047165e04b40238243028252c40a08147008e07f4033804501fa2d5c381888510be2ffcae88b2108762c9a096c34d028101160968067008e011407e95cf0e0622144078c4d02262c8c9ec8b24828303f4022804702822cac0d885b3273e3f320a0c0fd008a011c09681411656090c2e381b18dba2cd20a0c24316562c8459a86dd028104b60228067204a098a033c12d084a019a096c213008e06c409642138426019a096c067008e03f4383888510be213459580270b660c9c9ad40bb847a089a033c0bb069a019a05dc12d008e02ec0d8cb290a322c8a05dc047165203f4023802700ce0114383888d108e222c3a381610dfe23744708b21017606c4598412d882e019e023804501fa2c845958b29142a2c8c8128b252b9e144c15f404786ca0d340338bb5008e0d1c1b28047008a04b4013436580ce011cad642d9909a203c2e786b509a504e62a581ad1eb9011e03386e3008a03f40239025170204e410783652506044c3818885101e0b645cf84a929f10d960338139008a2f240fe8bc50dc603f41b2870311063eec0a38bbd15b252ca1b2c067008a011c8128b8116de2ed458483f900ce1b8c07e8ab70e0622144268345a85e251209cc06701fa07f45e28045008e40945c08bab0a32) (ReplayFast.packedGroup 6 0x222623e845711112d463bc87eb09e61224a1193ec969f00e4038906b01b63b6a342ca7914c252243424b4d9b8e39d45a68de102e237325a6ce751b82370a4d8c9b11be523c675c88f096974c5c1e24b4582322b9a3b2c0ff0ec92d0e2a588dc96831b5c03d826104fa136c550c6c715412cf6249860a967700a400e826896733c542448f1c965b008c7e04b1b891e1622122c411048a177a58bd1bd05ed2c462ae9031261d2c3e918902f261d2b8637d8ae0961b1b946ea4b098a9a16b2583d019261d2c0e3188dba9603166493594b290bb177c2f0805910b92bee3328cac83fb584495781fc95e722f40af83f708724bc2577c6cf06a647a421b4ae58c761aa2570c35527952b669ba845095ab1c842504ad3836e0bca568caa5086d2b162aa813528121372552c13521b52a8636586cf1f9d2a5e31e90bc94f72c6c3078b1094ef48ac94544d1902a1342535d09b28512966580941115b529465fe83f91881293e5308a58947f151c51f45858a821612525c115005d28fe25988dc8b0f31d42c34a358dba5482033c35100cd28ae6d18f7e944f124c3544a218ab20ec242bc2cb0049103e04f840f25a520f642b88991079095e367885c80b7026c12b807b082604d402d41fdaa5e04bc81281fc9433455c9ac49f9a8423d3204ec09d081e593a4f6c1a907911a6e34d95e893a7312c28249af9e0611e24c7c0ff16311ee637f92cb0f71262e1e28359163125be86490a5039124e649c9364928b3df42fa8f24923749d474e884a921f1594b2644d387f2134a486c3cb11a504ce011813291cb18ec99d483da96613a49d748258d9e4962410c6d314f50db62a5836c825b151c096401386f6004a3f9c4e313a50dde1bb924a831f1b9c0c7474989621d223edc0992bb11a6604c8ab88cf702648a3461b861a20922e3c0e321c516e6a86934689ab156477740138612004a056c401015912869ad93a7196d10762d99100868b21341a24125805604944fc434587f20d12166c3f90bad096e6f2842283fb083c0fe91aa8223011408886f90b76186ca944111883a044420887da822310740228111059a01ac770814482231074525841d04b601141a880fd07ee01ac01481a910260f241e782bd0c6a579436585af0b8e044c08883891ee1096e20e82cd008a1bfc942937f0d961b34362825b0352445470787bc84b70b3420e937f03564ce402280fd0e0e2214407825b07ee4a1436686cb26fe18b432b881303520f3c1ed83d90b72445453c833922521aa438d865d214e07247e0811309aa3bcc611441d859a009a20ac09b24cd0b3625080450dfe19ec1668415135a1a645254415808a2084166c67b008a026407e86ff059a10744d683510daa1becb0486cb1cfe06a48f386352ce10b3633d86ff0fe626b420a804506a21b5437d82cd0d96479c0d48e7e859b011437d87f3082a100c1a8855101321b54a4e8c691e06589452f827d0e3208ec16683bf0b5a16948df83a28fe7011404c80fd083b289c518870306a2107457c4699882a18d4af293d723cd19ee022809901fa20f4525804506a203f404c870f107a1a6432b8e790daa1544391867d00d600a440983d90fe6168c33d47f38e1e01141a880fd013220f4035802910260f3c0d483c9057a0fdc2a881c90226171c2d787f290431544107806b06a206a409081491f86044234cc551035a3d741e4869905962084a0493d4911f04ac9fa483d86a22be4383841d91063eec442885f2b5a56541cc42458d96091426e44098bca10ac2f04263883a102413148219bd6527c29e40f3857a03ca409c41508064cd23f9c6352bc91f6e2aa8699048a25ba387c64f1e791a6e28c890c8cf7169c24a91e28c33376c2e4c7ef0d51171e3838885101e217c26a86010c8e3f0461d45bf8e46073c10787348a671b5490585bd0b7d13860f18f3a88df1b4411d8fb282a7054c95843b3a0b6425c10f43a596e62f1c21d8ba284971bbc125405180a22cea176c6530b710b0621d935084bb1b3475740c381862f92125d0f72c1d054e0a9851f0a26262a0a9c98f0a2e29aa061c50d17c1026604c834b01860e9437c82832ab6410c98880ff02a60bb48bb411798420fe45f240998132522c04c83b306963fcc6358dcf01860ed4092825c8133030c6f7888f0132045c1a38bb8818f4dd423b4099818e0d2c7f98c6b24c2497c092824b013209741d3802684bb1384013424b818e31ac7f9825d0696532c36c809904961bec2f189128497031c08b834b24c23fcc12e8c6b0226092c92f94cb0db223947ff80271de206f423782c128a21ccc1bf44e18dea1cc4387828f22ed12862088635259111c63f98bf888df30ac5f58c61141e32ac6528c7f08764c342da8813101a2164415864b2afe57d2212c3f920150b061608bca879b30ac28d8c9285832ee44d68bc116e60b045c24117822e223c06143b1805e0e5c07f8504822f045c6f78044822f030c0638faf022d09ae21584d8822f045c13580c30692031c36c96350f2a1bec7f9846f20ae43c4489436b972e143c5c3426b8186031c7d7811701860d24063836b04964d34089802300323bc41358885101e293a135d35526ca329a12acb830a1e2e4a099cb510c262d32063c3a5018709ac0228133018627b47d882550ca60ce417b9223018e02641d8834b069e0ecc36c93fb29de)))) (q (q (ReplayFast.packedGroup 6 0x3c6405e859700fa05840b8816b1d0a3a8c89c8f151f0601941ef825a80fb021406a890100fa228a27fc1d7002238ec78c80331e36165ca6182078ea61e7487d40119e32039c0748de91db2075c5f48f1a801311fc78a40039e3600246f484ff1c7603a476c81751e32165c0758f0f00be034478a847f00223c84180868f13b64a8c4018003006a212474281d303763b32008c4ff1c763c6c0048de901d23b640ba90d51e323c5423f84ff1c763c6c0048de901d23b640ba8597002203443a987570f3a202c9e886892b36081c78844ff9e363c6427f8f130ae619b68f78f148ae719b40608011017e15cc76c92e31e1e00244348de889ff19b40608011017e15cc76c92e31e1e00246f484ff10d34c0c16882df05ae3bdc8ea8f0c8ecf11f478b44ff8cda030400880bf0ae63b6497180091bd23c6c78c80bd1aa6058433181731d0a3e5407f84ff09fa43c43b386688cdb004478c845508b2117478b949f1e2515ce0048de900663c6c0088f190b2e530c0ba874f0ea61d6c3ce85631d9a19b4789873d08aa11642b9466d801237a478d803329861d3c3ad915f1e31002678a80e71c763c6c0088f190cda3c4c004845508b2527c78b40099e3211fc0768ed901ce38ec78d80bd0e86201c40290930eb6230474288390012108c27184ed1d4605f47ca483981ce38ec39ec0d1012119b60768ed901ce38ec78c80d108ba00fc3a188050eb60242334cf0f1dee31ac85f92da8bf73b342b9d52b1e2d004678c8f1d00220b1e2c88f1a80233c7478a80111c760b1c76c80ed072b0e546338f16872b03b46f480331e32120482e8f190182115422e95c31e250b1e04280651e32120406881d9058e171c007909510060e5424e8de908ba03bc7898f0f0d22121e2158f1e858f0b1c78c84810cd237a40778f0f05fe0bec7888f0d0bf620143fc875b0ae63c5c1f28459090e0efc76645739e32034405f857325b63bdc8ea82d1012915ce22a845d0ae517ee78c80d10182354c24e84a30ed6115422c86891e3e17ec78b4669858e3c6424080d1072a201c24e845508b2117478b85739e260fac9d643958066428463a42c780ca3c6424080d11e420e5478780f101de3b646f482c71e2e0f9422c849d0e7a201c4028a250ff219b2163cf21072a3c3c0778de901e23b640328f19017a21a416387b1100e200c8508a25106a45ec33a857302c2395c0b784e318c10b1e1ca8f0f01e23b640ec80ef1bd23c6424080d10182199c33482c71e2628944038839093a15c422a85272165289605e90932142122c94f917b09c63a8c0b0816f18c121a66f480331db2021478c800f0e9a31d21cac08500ca3c6424080d1018202f46a983010d1e276c2e38807100a200c76c90a10eb6212405890ef01da31ac0f18f111d9a37a46338ea3006645ec78b81070122058422a845d02ae3bb4789839523723fbc4af40119e2a019478e8f1901d603a47878ed900223c5c04588691e420c0434785c690d33c5c0738de91e323c7451288691e2528962408039144921a678b83e501d23b640ec80eb1e1e019478c848101a221a47868f5b2126108c637c4e91e3521a60298f1701d6039c6f48f1910d231ac173914304d131ae6f4969b1ded21a678c848101a21d343ab87eb1016423425185e90d122982008c0eb1e1e3c6424080d100221d343ab87eb101621a424e89db07be115452bd3ad1e4100460748ed903b203ac78780651e32120406880c11aa6004424e84a30ed6276c22a86891e3e3c842fd8f0d1eb631ac84988688bf74dc49d694190bf6295a635c0e91db2039c6f4800918e921a678c80eb1e1e276c790848101a2128c34480e71bd221a42f48a60802303a476c80e71bd2019478c848101a2201c401909318de003c63590ef0022058472b8ecd0846138c7764c6f81d63c3c0738de91e3203041808f2118de11341ef88690bd2376a637c0e71bd23c642348c6e98eb530c78d4c6f821e3c4a635c05f100e200c850800f000601c2634c4eb1e35319e6f480331e321204b1c4c6584d23c32631c1751e3531867ca8e8498bf3b646f48e5702de44e47424c599a1e1c8a529c0a114a5157e12c811087433e0c1d0424f8aaa04dc127412590fe0d2c0d4923b0abe049262ac2cb068d314e1a89218989b1c6c38c80972caa59ca624c2c905e518b632c809d043909163168244988f1b9c33095a4988b140428484bd225d23c647891a0987f1584860928a9877026455b427b8a72112a119c27b04661c1261bc72f0c9e48d2585c2991e4d29ee53d8b0a9863026455a4c2f8dfe008c1dc4c29811245e2611c0db21864352610cfe71c1119b63368440983f1e643c6879b0efa03ec16181a309c6305e293858297e32fc45fc94b317f9037607b80dc982b04d47d94c1381fa3f02608c1f92555302625585652321246e335891a980f03f4a2a4c0581fa590a601c26504a200ba600c1592422055a061c0c317ad04363688fef021a257a5f5c0650116121484a4be785fa4f4a5efd0f10ecd2f6e0e781cb020252e25e9c1f51f291a7634e901497a3011414186231f72580a18fd18909b9012e31d831f04d2012c62c4269845602641344a6b94d652ca22fc5b31f8a23544178831109e1ffc2e7868b08bd2d7e36183c896af14342b084a718dd2d5627e84ff1fdd0b1e22e8fdd058d2d4e8ef86c70e25) (q (ReplayFast.packedGroup 6 0x46dc78a40d781ce3c4c02b8ae1009601bc76c81611aa602b401683ed07de424421b8f02815b015c57086fb03d200bc1d08313013206d408292f722e1012e78780e71e26056c21582b3020e3a8c0378ed901ce3c4c78d81671d0a3c54276847f00ca05842158f1f0d22026471d8d53036a3b340ed80d71e1a08ac0568c8f009632c422a887703bd012e0e18099020a17742ec95e70e46012c01383270b46140c37e410781ce3c4c0ad800302c210ac78f82b300de3b6402680991aa607a40ee825b0bba176412695e70b96041c135821484f3278c3fb426b881a1544afb425b9c76354c0b0806f1db2039c789809902b610ac1598f1f03ba3a1401d81e91e2a11fc787869103be115412d8159005202b488e425b9c76039c7898f0f02b610ac78f86911e2a11fc742803b03be115415984e3236e3c5c1f593e32b15077e06c90b50121077602686ad01fe04ec082850316aa02b20adc0e71e26026471d80d900de3b640b08d531bd20ac415c80332d2201642ed874f0eb63c6c33181731d0a1ab43d781050df609e433d40e79c7619b478d40d58906120479094031e3901be03781dc8183117470a406f98c637a40b0806f020e3bb40608f1f08563c6c0b88e8500920264adc813a818305840378c4b0046183477686fb03de041c6318de900063c6c85e81711d0a012404c89a302762f040de84b10bee2bbc280916f147101be0378e8502e23c6a037cc631bd20584001804901fe0264a5c855500de45f496b8f3309fa56e413584011e3e008c2dc83a1178245bc2fb406f82c2318c6f4809901fe52e478a81fb1e3a1194037842b020a3c6478f8f1b0b4e165427480c1269e140489d86c9078903060ad8c431e66008c8fd8c9e80df03fc0b08c631bd20264a5c85552b722f4c0ad8b1509b101b604c813a8023017c0ec84811eb6428486a400380da38ec0758f0f01ce37a40088f1d00de3b640ec8f190b2a120406880c10f361e7c3ce90a1101649fc3b58f0d1e3e000c5a790d100e23c4c77b80310bb60b9c1344003800601b471d80e700de02f40b0835118bd03060088f1d00de3b6432a8f1880db004478e806f1db23c642ca848101a201b424e88090f3a1952036cf1908ba3c4c0368f190182115422c90b31e2d01be0088f1d018202f405f91bd01e238ec787806f1d0a096c3c782c701aa3b340ef910e858f096c3ae80bd017e03048de8e3b01da37a4019806d1e3203448cd8aeb01263c4c78b84552165096e0378e85017a02fc06091bd1c7603b46f490a122f6040e0b98f1a80df004478e81b51d9a077c00180bd017e03048de8e3b010a03b46f4803301e23c3c78c80111e3a120432182ff05f63c441dd8f0c80db149c78c80111e3a0b1c0378ed901da01b471d8011072a3c72037cf1900223c74240800301a202f42ca81d902063c440378ea304b615bc41d879f040605ac78d425b802231a478e420588ba594c8af410380223c7478c865500223c740ec8f190b2a12043cb879f106a202c2b887b10e4a1a242d58f2080ff019478a406d9e32004478e84810006034405e80e701d603a46f48f0f1db2017c2ca806d00de3c4417f86550f2e02c42d3890480df04240ec88370722138c0ab856f02c220ec3cf820280db3c640088f1d01d23b642ca80e701a23a8c72b8e0d0f36428403e401180da3c4c001801104b63b6427f8f1901a201bc0738e3b22be1d7c3ce82050b2e3c6a037c06d1e26000c008825b1db213fc6f48573007201ba036cf1b00fe01b46f480e71c76000c008825b1db213fc78c877f0f3e202c334810307d63c5478b84590e8519a678c807f04b63b64001801109fe1dfc3cc875b0b2e01b46f480e71c7603bc78780d122ca0244334845907d63c5a27fc1d703aa3c4441b8ea28207039c71d80030d921b3c6a9803d00763bdc7428103242901fe12d8ed90022000c36686c9017a354c0b0816b1f0e3a8a036c25b1db23c64036857309fe3a8c0ea807f1e35196e276887489ff000c00888371e22096c27f8ed88ae7096c00880030d9a1b2405e8d5302c23e1c72b425b8022000c36686c9017a354c0768de904b615cc78980c1017e4b8c78780bd237a38ec0768de91e32196c22c8f1707d621ec334c00305be3bdc02c946c8cb745ec3a7875b00661cf22b9c0c1017e02f48de8e3b01da37a478c8e23017a03b46f4801100061b343648d5304b705847c3866281ab000c36686c90d9e354c16b80d4840f06d476c410d8f3a3832008c10d00223c520eecf1b02d63a8a008c0111e26039c71d803f1e32117427191690fda1d6c41c410d89c600447898f191bd237fc78a40119e32002400840d5a76e3c3203fc597040e01f686a8de880233c6c008800300fe37a403e81750cc605cc76c83910f5e3a1203fc0030d921b3c28380030d921b3c1c8810900fe196a03ec01109c6000c78c8de900fa3b6478a938d0f3a1dfc0e980d480fb138c00180c1017a02fc8de8e3b22f61d343bc807d1d460b0c06ac3bd1d9901f6001839122ad004627180030d9a1b243678f19018202fc6a98f11002238ec03e8ed901da4b8c6f48f0f05fe3c6c06a81dd1d9a3c5412d917b0e9a1fac48e884107be3c5c13d810d08aa19a212dc173036a3a1206acde90066021406890dc80fb3c4427f8de9009a3c6c27f8de901de3c3c17f81d7002238ec04284e30006) (ReplayFast.packedGroup 6 0x10ac7668f1f1e2a11fc0568ea309da076c07d84731ff21e0c17c91b70bee01bc8f140ad813210ac20687af0d5a077420080ad0565096e78c800502f63c4c1038f1b00ae02342a8858f009607ec2d385ad23da1ccc0e5810103e63c5423f81431d4610340be8f952272098c2158f1f2936008c1ca8bc08287075470684ed02861e5a0bdc17b040f036478c417b9e3605ec7518f1507c2081c22e8f18840f00fc025810d1c2a37a4262840c82f70e4410387f102f63c52103c0050b1e012c7fa879d058638341038ecc82f7228478c410da2f6034c8c1410387c62962036c0830f79002617c80ce800b040c78c8f1b021a3c4c02b80090b2e3b6400280ff02f601b2002cea31e323c6c0868f131e2a13b4002842b058e37a2002cf1b1e3200242cb8ed9000a3c740f680030a0610d209ec493019d00260028f1d021a3c4c78c81031aa604f41a48ea30012096a1a4c05701fe05ec3d786ad02761bec1a4918b09fa2f7a12dcf1b04b60e462768f1484b704f478a839103b6096a1c8cf1b1e32012c7fc81430e9a0e449538de88723001478e813d03da000c281413d800a3c740818ed9027a10341fe8ea282871fac3bc8423002a050a09ecde91e323b640028f1d021a3c4c102813d1c750816071804b006645ec3a787530eb61e7404892b90ac611542fd413d9bd23c6c78c81bb1d9a074c5f440059e363c6408180051d4610346f48205027a3b62102c003000a3a8c0bd8f9a827b07645f440059e323c6c02581e309d604f46f482050ef20e440a18ed9000a10a209ecf1b09d604f478c85910ab2012c78a8509074e27ac0c38ed8840b012c102439180961de4888825a840b037c87a410d9e363c64081810d1e3a0e4476c82051d4610349528de8840b038c2408591040a3b3407d90b6840b06ec1028e3a8723096c0868f1d1e363c641c88ea309d6012c1f78f148723040c2068390821b000c0868ed903da13fc281c187042913fe0868ed91e320e461c88de8821b0fdc081810d1d4610bc206c0ff009205f4036410d821a37a41fec08303aa3c6c78c810300960264a5c81010efe307c766410d9e323c6c2cb80e3009641ac086875287df3fdc8b443a781c616545a887971c190e4602581c11c4638ea163c04b271a196c7fa8ed90586096e0da8ecc82073c6c78c84c507fa040c7898f15085e0b1c1c8825b1c750b1e27683a702fa3a8a12dcf1502063c4c78d8f19098a012c8b483ef0fe1040e1fe82c71e363c64262804b0816135c200842b1bd23c540818e3b03823b648ef8597074e27aa081c04b22f61d4c3ab879d1016040c27484ed1e3a3a8c3568ed90b2e158c3a18ecd08b209ec78b4103809645ec3a987d90e9a1de408185231e2e165c2c88ed91e3a1ab413d825b1d450ff61638f1b1e3213140258d5309c612c48b68f1523be04d409395b9085610046f4938d1fea1f6429185970b223b6478e81c103da06d471d8ecd02060b0c78b8ea308a244846004391a2d200fc22e8a2a858f04bc1c882c71e3e3c6c78c804b1e2a0e9c4e589eb093227cc86f80fd13e90e9e27484ed1e3a29b475142c7824e42f42718391085a100420880571e3e3c6c78c84c50096526c78a83a707fa3c5c2268f1f092203f416390491e410ff6025884108b21fc471d83ef8fb2070429185971db10e9e4e789d50c2227421c8d16d24920e421cac3952cc2283a1cac61114810e46025858313fa3c72163cf1f21be18142fb826b81fa2f0212dc2c31d99040e4d3917a81af25dc751404b80963c62037c4911e2d012e025806f1db207047428103009601bc76c81c11d0a035c75181671e35035e025806f1db23e04193858f03d202640e08e85036e3b3407c80871e2a11fc78d80d709c649540738f1f085a096c3f890930fb2201c3b58f0f04d6046428e8af5058e46ec17dc5f717810b1ea0188931e3a14ac78b426b8b1e047c290425b9e2a21042138f17191617da08fc0fd1e3d039e032842b054e3c4c77b83e10086132c8b487ed0fae1dc439c83fd047e047a06bcf1b009605840378ed91f020c9c0f481c5038205740ac8b410056035c15686290c763c3c37e868f0cfa3c8206bc04b02c201bc76c81c503822d0478d832701323a1478a8d531e3e10b401180d50b463c742748b45181503560e287230ed211b4658404b81ae012c3318de8809701bc76c80d503da3c7406b8ea30096039c7898e3b02c20a7c78d80991dee059c2758f151d0a041401e80cb20a646dc78b83eb08a5035606b8ea30096039c7898e3b00de3b6412d8f1b0cc637a42158f1f01aa411c78840d59e2a13b406a806101b202140f0826b1e3a500c79085f72d8e424c245426b9e2a0364042859104d6224c78b84591b2d09ae79085f70d16186a12dc06f1db20dcc7518f1b02ce3a140da8ecd1e2a13b486740d781ae05840378ed903d23bb435680032235035e06b804b00de3b640f481611896055c015801d28ae070e5498f3481af138c02580e71e2638ec0378ed902c21bec57080d71d0a00ec0e18f1f004609ac79a9357074e3c5412d814f236e2f0478b84910bed09ae0e18e3b01ce3c4c02580d71d0a00ec57084e300de3b640f4816114720d4c12dcf1f00063c548db8f171d0201346f492bd0bee093618a84912231070e0738f1301ae3a142158103820637a20adcde90066138c1f58f17020f))) (q (ReplayFast.packedGroup 6 0x3c6c274891d0fe21e743bf405180123c5c02884851e29014678e806f1e42000c0288f1100fa01fc03b92e1003607dc7518f1b00963c642cb81431e2901f60718f1880ef01447888f1b03ae002478b808b10921e5c025877f1e3101be0288f11061a3c6c78a80651e32075c0048f170116012c8a640519e363c740048f17000a3a1402580031e32005407185971c7645bc79080771bd200d403794c325463c4c3a687570d1e014c3da880b1e1e02b405192e700a20b447868ef70436436203bcf1b1e32002478b80051d0a3c5403b8f1308ae02a403e40779e363c640018f1d22de3c8478a80091e2e0f9403b848680fb115c2ce40778d164a5484988072535002e44087a70f7d00260058f1d1e363c542748b39011e001474280091d9a03e400a8e3b009601f4789807708d23c642c887bb0856149c78f938b0bee18144f794c918a1023e0058f1d0872023c78c400b802a38ec78d80051d0a031400584cb0181031600a8e3b000a3a1402180c182b63c4a005c0051d0a002476680f900964f840058527000a3a140048ecd01f20682005c48f00123b3400a8e3b1e360014742804b26fa3c4c02184cb00163b640f68fed089e00ac78a8f1908aa16743f187e90fd61d5c450916920d63a8c2718de903020562005c0f927c244da004c0151c76002478e81b71db214e4247937d1e263c6478d800b08aa465c0028e850996010c1ef83fb1e2a02a63f388070e85002e0048f1d0a725922004cf19002a38ec78d8439000a3a140258591036e3b640ec80a901c6080c3cd87970f3e1df4411880b11663a8c0f780091e2611a43d8844d00fe0312004c0e30b22012c0ec82030f3e202c3cd88230ee61e5c21c80051d0a000c70387b1001600340628009001d023e6f480df011d02a62c980051d0a012c1ef83eb1e263c5426584e90151023e78d8f17000a3a146f4803500be012c78c8591090201c4951874d0ea61fac3ec80c50182023a062c8350fd612042c88f170096124478a8f2109d21a2c24585f30cca247429286670e0615b41f390ef2039030678d8f190b2237a4240804b000a3a1401a80710eae202c24e84552166149c6f48f1b1e320014742804b006a01c43a688350fd6164424092a31e2a10d4274860d123a109c2b7856d07d20794586408f9e2622ac78a403b85be0c043469084802b023c01d82b900763c3c0478de90182005402c804b0bb621ec16882d718c900ee047811b05a237a4060801500b2001474280d701f23b3407b8ea3001603d40cc8f1901b200ec0258003021a45ec22a845921423c5c1f58e8104f608ac78e8f0d0902031476c824d12923c8478881e51851023e00a80051d0a035c07b8ea301f23b3407a81991e320a9c78f804b053e3c3c34881ef01063bb40ab90bd0046287200ac199011a000c77b801505a214d416f8f0f061e0cfa00ac107000a3a1406b80f91d9a03dc75180151e32036401d808f0eba424c0418f151dda138c48e4107820e046e6f4804b10f5041e0bd8de9000a3a1406b80f71d4603e476681ef002a3c6406c803b011a012c0018535210201c43a6874f0fd61d6c95c8f17091e3c5478e8c6f1239035e0028e850076012c06b8de9023645ea06bcf1901823c6c08380051d0a00ec0258f1503ba115406b811d0eee20a4a4f8f1d09d2164429140d79e32036408380c107d63c5423f81dd08aa10ac06b8f1f04021a2c52b42019e323c5423f80d9000a3a1401d804b0946201c40287730eb6457206bc4551e36012c001858f0b2e16442868ed91e3a21cc0f6827b05f20854766818101ad077678c8f1508fe030478d810701b20014742803b0096000c04881df0eba1d8c84987731016047424e87430b22143476c8f1d084e21cc2158f1f0d2217dc18a8f0e820f3c6406c80051d0a00ec0258f1708b202443ae8773023a0014742803b1e323c6c78b845901b202443b1880b08fa127428681068237046c43d40c19e323c4c02580051d0a3c6c8af875d0ee60364265914f002a03020cccf1901b20014742803b00963c6c0cc8f130996457c060875d002a19da0cccf1b0d123c6406c80051d0a00ec78a847f03be115422c8f1707d6066476c953f1e323c5423f8f1b0d12012c78e85912546128c6f4880316a23a8ca8e8f80833311fc0028e850076077c22c8f1708aa03640258597253620243ce82030ac60764766827b1e3905f623f845d03bd05ee6f48ef7009649147874077800a4f8c0bd854b00ed05ee001805308d20fac20f8f191e361ea40ad8f1d0b22120403b8f1d0cae138c0028e850096354c29384b912aa4ee429e84e11806479c0db8ea308120664600415b88d2527a062c5950189046e3a787710796046a069c0e1040101f64559633229d01be83590e1111100160378e3b03823b640dd8ecd03a600142c7804b1e32038c101879b214201f478c8f1508fe01bc71d81c11db206ec76681d3000a163c02580e304061e6c4118f1b0b4e050c751840d02fa07dc2628f9509c6148a056c45508d21d9c24e406f800a163c0bd8f1300de37a40568ed91e320316069804b22f608143a98f1d0f3a0312056c06f1bd200cc0bd8f13000a012c0da8ecd015a3a8c35692551e32056c086845508b2114478b40ad815a37a4025874d22f502b63c592ac80df05ec78980050096354c78d82071e32096c76c820f036a) (q (ReplayFast.packedGroup 6 0x265c3818aef0d0d0e5637f83a7026e16cc11f80fd116e1b74858866114aa5284442888b13fa217c3a380c10c8a1f3209bc5b30f2a03f41ca95590aaa2f4445b8a312162301c4428883109a064409b835d11a50e9e0a9809912190e562d9879501fa15341ca8a3b0e063f344428883109a06441ae8698872b1e541ca807f17a228c21cac3f71279092e4e38517172d08fe3ca9243047e06b4096423fa4921e52099c133047d076eac881db0a5a092a11fcbb91782183c5e54133872202640348119072a044c2aa920707720e9c11f8acb0c2a04ca11fc555240e558411f8a0d0c26316a11fc555240e0e4401182d9047d0ee61e6861507722b2a1e6c3cd026604fc62d43cd8c22184c09983b9827e28321d3c113072202640348119072a008c1dc83a7013230bc74b43a7872202640348119072a044c0fd817102c605bc1d3802307723acc04c8c2e8773155437143a797820ee46e98eb3052e0e9a1dcc555240e07ec77681c8874f3a942f78ebe872b1cec6128c3287230e545098a0b06cf18545e0436189623bea1aac72f0ca618e4a87434d960a51242a59648818b06b40624349956e03f498d4333978241245dc93a710963eec5f8833325822f1a199cc8914d6323218ac389253250ea186c36313310be672a832705d70aa421a42d981320ee2167c0230e050b1e901811085871adc4424137892e532c481813706ce1822159c84d05b2463c2eb42738dc21c04446884711063eeca3f95a92c4e158444a86750ce620742cc417b82f627a2086c0330219034e0eb80d2802b007400a40d981b24ae2131c3552229097e2e19150820f1b7c08341158052045212dc5c30d010936b3783cc82fb00fc0be423f86e638e211cc03712462f9a11bc0232161084e12c8212845b16d498a4071901e20b4038422b89622b4210dc3331891085ea14884d10de212c7dd866528c61e04a598dc50d29084e3158c36840b199430995b48403008c0348201040a2f02103c995145e0464532420582320e52100c023186507763308c3e82532bd457381291591076e20d960e83430d4434389fa8333193c122417b81ae09ca0adc3f90b62183ca149061109a20f20a4c661156d050e2a7906882534c4c55b411fa2a6011208dd2090bc1041e37286eb18e1038e2d0951c81af038c06b8733004d039e39186c30785038e06b865101c606b45af944081c7152432880e3020e1c8ca9c844501ce1b0c92686512866097a083c5390e461b64a2440e78ca2038c22384450a92041c0738579221a2a42073c0d701c615243288447020e14dc0738239046e402422290cd27b6493446e4107aa86150a073c2cf2b8a510a071c6510a921c8c3608ea081af035c05080e2813f0bdca3b809f059600ba06bc0d70a6e111c22285390a92488477581ed0fde42749a1822d1bfa0b24a36802f23c603fc31d8619263e2d0a06bc0d70a92544c29d84bf01c6027c52540e38ca24fa206bc099289103560d68661016a24d415e8439018b48a41e440c18aae196452940bf8afe219a056c5150ac249f2054d4b10abd023e55b807f81fa528203ec3cf270d01de2b28b9a80e312a4094406f8dbe084c2fc40698ba629ea032c54f19310146625950b11ae14f2025c7bd1b5d010e26a8ef51de500560148f848013000c4a5834c800b02fc18a83608007000c78a80091e2e0014742804b1e3221043fa8757002a4aa46f4401580123c5c0018f1510821fc43ec80511db2010c2c780051d0a005471d81b71d9a03e478c808b00963c6c29280e7023d010e0288ed91e3201a403280df008501960048f1700063c5442087f50eae014476c8069000a3a14025929d00873e046f44003808637a427180511db201a478a8f1b09d23c74001801d25ae083c78a80151c763c6402980771e25000e27180431e2a3c6c2748f1d00de014476c806903d200240019519252601942a5854080cb3c6c2748f1d09c6160a001c0511db201a40f4800309c6010c78a8f1b09d23c7403782151bd20014742803500123c5c1f280650116012c0a4807d002a38ec0db8ecd01f23c6421780df07da01c410b802e80fb01f400a8e3a80fb014476c8f151e3613a478e84e3001206dc0e285410b0501be0288ed900d207a40028d53041e15442d1815d02b200542178aa1005638ec26d8769126611b420f404389c6014476c806903d23c540028d53030205740ac8aa1208600ac7c08327281e3c6c2748f1d0b46010c00a80d51c75010e78d806900a23b640f4815901ea002478b8f1507ca019404580051d0a012c7898043229e132c3ba842d122627944cd873f0c6a3bdc11f88fc80d33c54751806900de3a8c0048f171e2a21040028e8501ee002478b83e5090a012c00187ed0fe21fe47fa844127da0b0cb358f1d1d9a3c448b783bf267d01de0288ed903da002478b8485009641ac06f874d0eae3e643f0880b24ba10fca00865f0a4e24ac790406f9d463c6422a80051d0a03dc0048f171e2a0f9403280511db2022c025800308b2115c71d8f130f5206dc76681db00de039478782e305d63c6c7868ef709da3fe410d915a80df076c0028e8501ee3c540288ed900123c5c037877b0efa1e345f581a305f214ac78e81ed237a124c7908301060e3c3c1718f0c80df076c0028e851e2a012c03491f680a33c540288f1903b2002478b804b07ca) (ReplayFast.packedGroup 6 0x21402b80af026a0ebc72d4135837e021404580af025e04d42ac8159072a23b47358499123105667f59132826b02bc0458085037e39bc0448e47059621b41e08057026a2c140ac86f303724cc409581cf188a396a0dcd4c7104104d6057808b010a06fc737886d037204d471a4159825e0d941a98285120902be02b83b5025e59242289449070604bc19940ab810a02241d78e4080af02ac02b812f037e02140449649015e0564726844f037e0214003808914f22a4c72481cf1c660ea42ca855516f622bc08c8ab082b30efc1a681c6815f06fc09780ab2c92021402b80070da60fccac78451089e0c141f8849114f22494abe8383038e02bc1e08ad90de224447d882fb13fa2bc408c8099158102be04280891ca239343928e42815706fc0428057000e022c0578a791c6a02ac4534135811602147358595120902be0df8085011621b40d2812f0b1239bc49288ff0aba2412055c08b010a05c47364057874206fc43681bd160a022c042812f036a38d40448e47077e398c0d481a505960f04052800d015605647d69335026a012402b8dbf1cca02bc83c8e5b075a20041488e6d1c4238f40b5837b25f90566042808b0112391c0108159159e244433e8e671c7a3ec41d68e5a82b3022c042886d036a38d4052800d104205642c18e211cde42dc73643a1825e06fc1a6844f091e0fcc22883f1070655f454983a1039650742aa8c8e874304bc0de8b050667241419988ec869b29e4227412f837e021c04280890a9606b44c2886d0396389416582c9025e06ac1a68a792b86490c0d6886d010e02240428e2505960b240978099130a06b4436854b0396021c04480851c4a0b2c16481ab069a02bc647953f07410d36538812b08923fc2097c54b035a072c4c286d3045252c4222844714e23eb41a683a10a6e29cc0f680cf0de62a0c9b9812f01fe4c7a1d0c54b035a072c4c293b90a7a4acc36782f71e6a0f121a6c21b0567152c0e5846503da28fa0dfc1bf0142021c04582b30e5e194c89e89e1124a0d341d0892f125a24a48f9883110b2474449843a18742242a1a6c72f0ca60284043808b011218ac219834d1d9e0b9c91a43a1810e022c04283a112ae2dec8e083f924650e860458085074224ec1fc84630ff620fc8e8895a8743021c045808523e620c43ff885908c647441fc893e86a7021c045897312c624dc1a991d304361feca488946850b022c1428929256e24c2142c087011602148e682850ff63a6c4ad4395810e24b44b5896d12e61e444ab437184362dea1a9c087011602144c0896312a647348ed90ba8667249448c808b010a473414287fb105625320dfc1bf0e5e0ace050890511da246448a8285124906fe0df86d305661c8a182c4dd15c612d422842fb9c7e39cc2fa8e68858f02640578a948567026405742858116021404491ff239909be04c8aac84b70fe450a82b31561095604c8af8847f0b4401342359a16340c3478d10843704549a3821a845f3eec41f872915163302115d0cb05ed086eadc822f0ca6045420984010962496c115812728da0b2c0d087050376086a117c1152b721044117841308020fdc8b6946d08d601145e38bc117962dcc5dc8ba30cbe183c960422fa04a045425886f325761c6c1b841a1805e51b4b0c4115822a09241154115ab7210042588aa527c6049c017827d09624d3c37d84b10a0e56e42588aa508024f8c093802f045e1bec36b92f722da56e4a4f895d034208fc08a83c326121d2433e83cf07120c8c11a802305f508d62ac83f706664f145e48bc311ee2f32117d5b9080212c455293e3024e08fc98f907702aa007e0178285003d06862aa83ad047e1bec36b81a121e2468c90384b123d2049c828802f0e3208bc97b823507420bc417a946f062606ec0aa917084972f1c5e783a5292508fe1a9822a8343464c38d93008323215c013401f8dee007c12f825b0e8a18842d541538d9e245a0a5cd050e45051637b91c6827b07b409e414194fa1fcc63841379cb2542c2d4412f80520074809949c82470a9414e86a880ff04dc0a28045025e153436b80fd02961b843818885109a20b40fe807f041e477c42892af2a5e40a41a884a5096a05041fb888f0336048c16583c3082e53242ac85312b061284640407f828a01fc12c82c680ff04dc0a2812f23be2144957952f07ee1b3c07e86e10e0626ac07e86e10e0601fc137868718f9052e09b8145172e1b745c8814b171a573403f414b826e2e4409780fd0e1e09bc5c94145828a143c5c0812f028a143c09b80fd06d609bc99e8b82828b04bc09b80fd1722052c39981451725052e5c8814b171a04bc09b820f0aa216a42ac836b267a29545c9414b825e1c3c09b80fd029609540a2c26f06d504be0978144828312dc25a8c03058d04be09b812f004e054c34f855f0281054e0a980fd1722233c1fb8a352941054e28986e11756233c1fb807e82832e9c2898b8c826f1e5409b81530f2a0afc09b8141047e011411b8b8d0a2e06820a9c0990dfe16dc46982c7079609640a941378a160e9c1688795072a153409b85b3008a0dcc07e824b0dba42c43308a55110a220c609884d10be06440f283052b3d0e9e09b83a72056092a1d3c0fd047e1e540228137072a0e9c1e68517131a26444cb43cd81fa29d451486dd0c9a42c21d3c54d0796290c28b86e1131a))))) (q (q (q (ReplayFast.packedGroup 6 0xf065ec8ad6876b18ec15b43af873601121c3c38706721b4c36c83a9808a54f21d3c33907431b64369953c872b334466e85f519d10e1e1c186c321890e0e149836f852a10d21b4c51b15e50d4e2ae835286cb21841aac4a924e10d4e2548a84869b1984199400d8a260032199c861113621c2182c099155d0b3e04c95c084e742644068363099d09c62d883430d7640d440a836324e5097e31a95e68187161c06142558bea000a109c62927b5031e87880c6811323c45c780891211077653c9118823f1c3c1098026810b0264029c62f010a18bc029924d028e0ce45138618810b1b34af34053810a047c36a862f26c2195c1a8885d0b7a1b2c963833904b20bdc02994951495047e3178147042640ec19c82591f621f6a042c62f2bce02142de862f26c229fc99a4085810a18bc32b950e810b0214a24871b0e5e047c35086cb0a762a4c2dd862f0e1e195c9bf80a9178204c412c82f1077e098c2fe87bd1ede3e447d383871c6d047ea248495010b1b342dd86cb289218bc9b0870f1bb6077438d872f0a7617246ed80bd07b6047c65c808483bb16ec3668ddb0c5e195c6f341db802a1eda0d8c0d723d65122088c631129d03ce3199072811317044a2406b81122e0c0358079170a0054445874700460dcc4778b8701e656d43498b2d13260bfc072848103ca0442079c089170619845c0407980f22dfc03586271b7501e60448b8300f219945c3407980d603cc5c2807916062df2079cb8700d602245c18b2d079e0d441e180f31701044612f83d480f32e1c0358089170601bc7998b8480df199430785b106e6005403794d3040a42a4596888b17ce21543a387ad275e56c423f80e504a101ae5c3807902222e1431880891706077497d806b29621b145c08b63129e2decad581ab16f1044603c8099015252f203cc051008a2e12028c11116fe29bc31286f116fa026489a91dd0e36014402ec6f102a60d3c98f93b50a1212e4a55924d214d01464da8b8716462aac1a18b7b16ee158428a805d027e01e41e78051035a22b44228ec306b2123c5398b1882232e1c31e8099155602245c18b7d0c1e2c8c47783cb010e02e61fb842c81130774044823d017209645be408983622e140448b7d04e20442044c089170e2e040d88b8516fe0114a8888851106217c7dd85e683630d540ee40b9817206c40228b8501122dfc59185b116f62344639809916ee26d4555834303b62de42a58b052a8106c60d89551170906c604490a916fd02e646181dc811302645c094bd170e194c0a38b7d20362e1436e80fd008a1c0c445833920fa258203ccb7715560d0c5bc81db0b662e02023c1d705fe034c3ce80b8803f2eeca388bb4802b005451a82ce802b008c16786df21622f0c02382cf0dbe008c8588bc327fe0b3c011870706660c1485882730aea2e9412a81b10d661ac400a8551069a007c03c840f011101e616786db1c262b3c52d401f8aa20b3c36d8151299a56bc67589830afa1b0439185a3003e154403c888f08290d36139855106660c1401190b10aea2e9412a81b10e0e0b3c35986b10e32196493c80898a3a287ca058a1b13ae0fe421d836f08be0224aa4401584aa236400a936c8667051c12a4305804642c45c3427380461c1c8588db70d35095601190b104a9097e3ee82368363008c383807f267a097c0118707059e1b7c36d90b1036202644f88c35079609ca0d8c3510e1e23ac0d886212a0e0c1420f86d7096200546fc4305a42643c2139c115151d097e011870700fe09cc08a8023059e1b7c858825f047e2a3a12fc6d70c42097c00a862109624f248e5842c84e7008c38382cf0dbe42c434d8c9702a2188412f950727ed003600682728017003400542fb801a1e9a007c00d001d02c600680b085b70034b5e42c7801a171a142c00d2d9509e600690dc84cb00344bf4261801a4792128c00d25d502e600680b8849b00344244245801a425211bc00d0ed908a60068896842f003482c415982b2361a03bc07717750826549838483bb0264a5e41cf8066185a0e3c0992b7906fe7bd940f08024e3c13086cb26ed06f60c89334837306e416d82df1acd06e669e82d71a7d05660208d04826b0dcc16c412f8ffa0da481640af872209e4a27824d0c1e2f02055c0ab1e8a1a447b640ab8d161a347a040a586223ec4382408b89320772044c19b2641021e0068216810b04c47948bc0801b021448c808b01120034442885f124a192448a400d801a021c022800c810b003402280850e1e242c006891523a221844438087846e2492042c905122a0214442882d10be4744485864f001a0114043808b004e0d4412294b111e604448e0825104ca23fc29993d5071d021600680fd010a1c1c453851900fe40944794085801a147c7e9870700462382006c91f058e003202bc11916f5003600688b901320f2c465400d825e06fc02b815f010a2c6c006408582be155c1148087010a022405e80cb034a389477581cd26b20824229941d0aa6323a006c1bf025e015c429815f0aae08a40438085011200347128e2f1dd60734164923912f238c471590c7014a0f7492387af1c524f3470e872509e6254a052c087010a55f471394eb031229e2006c057037e02940068085011202bc1df93431c9a411c0558e411dfa42947198e1f216e392a057c857035218b402bc1bf0116) (q (ReplayFast.packedGroup 6 0x27141028c0c814f1c7c38b871d02da05cc68d86ad0295029602582ab055a0a8466b8d41006e335c69680050e3e1c5c38e80a7029602dc05240a79a5a001438f811303923bb4052d5271a35012e81180a7014a0aa4025800501be33340ee8eed03a5077605282a901be029c666902300960014ab980b703a733240b58ce281bf408c05380a50096001406f81d3016e344c0b68d3483a71c7c67e81c902ca3bb468940dfa046029c052804b000a1c7c0b4816f01be07247768cfa81bf408c05380a5009605d40b480051a3a02de38f86d70db23bb44c7404b8552001405b83d51a72339c025858f006e428c1118d1f03a63bb469240b78da627140119140814b029c36990231b1602dc06f80ef19ae34b438f87170dae1c7436c80a502de07bc4c7814a81bf362c00286bf0d7a0a4c0018d810bde181c36986d7178213d46c340b78da6408c6c580a7000a037c0ee80b70526000c0f482db178107a607e8d8a83bb408c36980ee81bf029c36990231b16001406f80b701df03f44e240df8d7e1af41498606816f34b438f87170e3a335c052816f1f2a052a053c6bf0d7a03c405380b701de037c2f48d810c0e55bc14482930922350466b8d8514d2360a06fc0f1014e408c36980b71b1603f4077847b17820b6c00182890526350466b82151b0a163cb4d80df21c209d2077c26b019d02de002871f0d7a1b0c36081eb03da07a40f3839d1b1214f410580ba814f408c369829105b2029c07886bd0d863bf49ae81dd03d60e8a053c2910d7e1af430386d301de2f0481182910416163c16c837305520a74053829f07be02dc66885ef19b902de06f969b0e9a1d5c83a880b016d0a7e6ae85ef1b3102de13a847b016e120c8868fd727a6359213ac6d317821b54251860f1771029e1ea8ce7014e00dc344910d08f636ac06f827481df0014077404b8da61b5c0254155801e1d32077c07f01d703f46d740e78e6e011205dc6d301750336361924d1b1102ee0228130814b0a7c68d4005817601141d380a50c52039c4ef80a50bd2138c35f8005067e03bc07593db05220a246c28cd719ea35046c0803d2579001635f86bd019a0012073c0bb01ce05540fa81f927e1055619883dc81cf039c05286bf05560a449ed40e7814a1c7c38b871d01ce0b840aa836f2bf5055635f86bd05260ab430340bb91b2029605d80a50da60554155867d056d09ae3618313061e0f0a05dc155014a0a5415580bb2cca1b0c0228b4700de361a05dc6bd0d860c4c1d7406f8dae1b5436989ff10fa278cb31806f0089029605d8155014a029e369867d04d5029605d80a705d61b4c5e086c3014a000c16dc5ef1b010ade8248d8c853f335c0b48d2c814f1b543698155056e1af436b86c1086a1404ad7829f05260aa494080af014d0ade05d81550daa1b4c36082b70e42408c16d93830622293c1714311866e0cc46ef42e38db21b5436980690d7a1b0c54382e306260c441cd8cb5053a353c183c24117710b8e38f87171fbe16b216dc4e30d7a1b4c36082d91df6056215bc2eb1b1509ae8248db481a308648c6914481771b5c0aa86d50db203f433e8db50c0202ec294830f1a9a034415b804506e600546c58885109a217c70d82db156e090414882a91ac6339c18593d30f561d6c230826b19f10b6e2d882bd0e3e1c7436c866b0cbe192c9ad8b1d17f610e41fb824108ee0b8c54c42b785b619ac32f8cae81a303f433e8db50daa034415b8ca081a303f418782bd0dae19f46da860106461c7c38e8045002a2214426885f177a4d6c4ec91c507ee034421c847704d70b8c8d240bb82aa1b5c07e867d1b6a180419186d50db235ac05d826b156e328465b8cb307961b748588a89110a0d145f6935f09be22f2135c6d504d60ade46f8ca284d71b5c30080fd008a0054442884d13b2034407e8641008a0054442884d0ba208f49ad83f710be089c1a340d197e630145f740bb81fa1b5436c80d10cd616d432f8caf163a011400a8885109a217c1e5935b13b249d454c83f701762fea068c0fd1ad61b5436c8ab705b6011400a8885109a0d1415b830701a20cf48d3826a867b2fd43328bf6860f011407e86d9156e0f2c1b98d6b06220ecc6b140d1819e03440758cf8856f255413540d1860e033c88580d119ce1d846d580331176120c0ef426b8daa0b6c13584a9056d0b6e57d8ca8856f1b6455b86df01fa01142d8801511061e841ae8fcc84d7321c3328c8482ab0adc0aa83830da60aa46c58d81000617bc13542b7855a0552142c40d02b105561c186bd0d861b4c1c383e1079a2f044e282b7047a0ed48a082851ac6339c01b82db0196055468f83a302d23cd469c42db99ce1b04886847b115236cc90d83891b260c240f282db1b550a161c383830da60f841e68bc1056e08f41da9141050a334401b84e30d861b046ac94d11aba037c6fd8d5b09220f048864285870e0e0c36983e1079a2f0415b823d076a45042f7833d02aa0e2488688a919ba00dc6c78d9d061207941428d98867b1b4c1e68bc10bda17bc1c18387067a0f8415b823d076a450435e86c3074636848b793f0856f0ce41ea82b7053a0f7e69d85ef1a8d0ade27186d50dae1b6415b8b3b256605621e6c38307c20f341ef43e185420aac1da43df81fa0f566a6829d1b150f361c18387067a1b0c360823d076a45041558fe90d4a) (ReplayFast.packedGroup 6 0x33940058ce90906033422a845708ba337c662844b04f6101c0e08527199603d407f95d3033d002e670801719a2018c03782fd0002336c0498095198e00fc6728cd70d7e1af466e81a708fe05f48b08cc519b207040058ccc819b335c04a8cc7012601bc00b8cd105fa338407286d50dae238c24f82d1100e04bc3d68ccf17ce0dcc8a0403f89020b1c66681c1198a117401f81de812b024c0008cdb0da61b5c67184cb008230f4271807e81273384037869119ce18a4347867d19d102461d191408003338403780010d220374673400180de024402c80cd198a03e400b8cd105fa338407286d50dae0ca43e0875b012a0924000845508b244744af8cde8003001438e80cd19c201bc0728091198a016407c801719a20bf419487c10eb61f1c405809505e6238c049937b08fa00046748cdf0bd2506204ac6d90daa1b5c88b8455012903e636a82d105ae09a466940cd812228f40668ce12aa6337c037801719a20bf4072869106521f0c8498cdd0bde549206ec8f901210336048805900de1b54168826905aa334a048c06f002e334417e806319c2039436986d719c6337423f8091019a037427189ac81bb554c66f8ce30dae1b640208841198e424c78181bb0382091407f8dca81b3006c17840cd99c6001400b8ccf19a201bc38f86bd0e2e1b4c36b871d0d820bdc66282df0faa26242338be70b5a138c1b9879328c9024600b8005056a02441ca8cd119ba17d467082b10c52183466783f700de0bf407280cd0872554ca0c8db9198a334c01e80d90f820c9206cc219211e1e8c102821e819b0eac670847f19c601bc00b8cd105fa018c0728cdf07ca0364020891d198e424c0c4817f019a091206ccce30e3e1c5c36084e309da13a46648ce503064a4c0fb84930b5a1612048c01719ba3344667821900de34bc1ba87b3198a1fd40cb406f800a35d466a84c901ba1d4c3ce80170e3e1c5c369871d0db2024406c8d6d01f2271408682b50c5235dc03785ad03820bdc3d2410d8da6271436c80051ada0a946178d7a81f300140bf81891aee34648938d2a81b300146ba8cd5002e3544264809101f2001467980dd0e9e1d6c850871f0daa1b5c0e6887b1c46043406c8d7108aa35cc1f5861d2b1635e40dc848104a20efc6b740f9800a340c6ba8cd5099203e40a680051aea335426480910e2e49e43698baf000a35b401a80dd0e9e1dc40b98d1901ee04746bb81b78a1a01020b9c005030635dc2cb8d2a829b011400283ab1ad903e604886d3138a0014681803501ba1d3c3b8874d01f2346407b811d021e00146bb410f8a1e010207cc0051a0603e477684e3008235da07cc0051ada340c3c58d212ae603e4074831522ea35ba048c0dd0e9e1d6c00280911a0605cc6bb409182c2001436a86d70db2323c0878cf30066457c0488d7108aa15ea087c1610dae1b640028407038203fc69581691a31037600286d50dae1b640878d71228a495c03990d31a7e33cc01a81611a0635b40978c8f014215ea066ccc903aa3332034c017000a33846ae8d751a9213247ec8d30802f005c36a86d30db2033406e8dab00d203f40e98307000a07bc26480170daa1b4c06680dd1b5605340e991450eaa1f141458d750dae1c7436c824705ee0bc47d882bb075608046c88d0b21060704699414d819a361206ec2991b09033600281ef002e1c7c36187170e3a07740f48299044603347d8837305760eac1c683c5029a35ec6a68d931a3e0b7c0f08cf9037606dc62c83ff01b9053600286d50da61b5c36c80fd04020e440a68d191a0605a40da8d2a819b0a6400286d304c203f406682751a7d033607e80cc84c300146bd8d4d05a635aa111c1e90532077400281ef002e1b5436986d70e3a1b641118fb105760eac1c6826101fa091c100839105ee09ac13ac691179509ae0028d031a3207040b48d2a84c30014264805f1af635346c98d1f006e0bfc0f082611b6a50646d2847d04f1088e0f48299000a005c38e81dd05e2091c11181ee848f1b5436980fd150d088e0028d7b1a9a088c33e8db483d3077400281ef002e35b46a082230cfa3632066c6d50da61b640668bb883bb00141458d6d05160a3c6c580fd029b1a443698bca802f313c0a68629000a005c0ee8c4f0bd21c746d58d9f0862362c14581e8844700dc347830105ba3e5a00bc00503de132413f81dd189e17a436a86d90c5236ac6cf956f086211fc32e83f722aa46cc6a68037235e1d343a787eb0f4654946d29553201235ac00b90e5040b4d2c12341ef989e05320f4c2f71a9a554c01b91af1b4a440c84641dd989e00143148d7a83a735241458d84832f554ca928cde830f183c1b34181800a06e46798ced05a633c20a6cce70532335a085c97b1871037e0e08c5881a3070467640cd84822aea05bd4d12bd502962f78bc080eb34242f78d0080970bf483391ae800b012c1508295014a020c15580752c8a001438f86c1032e02dc0fb81ef029a14f405d80cc816f00148b383731a5a000c66b8d411b0e036c06880b317d2361203ac0a502c2012c00286bd0d860aac31d80830c520a541508cd70006350410c803700ea1d3483a80b71afa43fc0858d1b25260f1205bc1c306e64f4c33e830b1b19029e0c081871a3636046c384ed02b10296052804b000a0c8c36986d7055a0aac31d862919ae361c05386fd0f0e))) (q (ReplayFast.packedGroup 6 0x4401a811300aa003c0e480171dda0abc27180411b5d015600580010046020c8a0403f855e36ba01ac00b000200d40c2818b287100d6008800100161c7c38b86d70e3a005c8a082af0046103462c40178016000435e86c318424bb48a040118016004400b86d700021c7c35e86d30db21b040078bdb006a06ec20682af0a7a14140368daf1b5a008c05d401780221b5c32e80050daa1b6400b803f1aee34d46d68da701ca07642408d3716f62ac408c82030f2e1e7c405849d07f2259464a82fb1e7d012e6d98daf1b3e13a4020403f8dae132c6d48b7a806b3434018c6bd0da61b5c36085010f79005e00b86d700021af436986c10a0201b200bc0011b2a10ac07540118e3e1c5c2d4400b8016000435e86d30dae1b643608d87001e1ef4271850702b203fca5c400f81060002005cd85000a35b432e80010e3e1c5c36986d70e3a1b640058d8b085636042d688911b0e16946bf80ed014e006c2ac8d69001e27148f78cf503820a9c0a58d4105e20b4c103400f8002361c35e86d70d82264c60689f7050a141a005c0051ada3614348800b0da603f45e5400b800a1c749cb4001800200144584001801e004401881890e2e1b4c36b806b0002342c6d381b7021e49e45d74001801e00440188001000a13240b090d30eaa1f14005806f002e1a440c1818907561c5c36986d924f200d401f82fd133a0b441d4403f9ac60a9469d40358d7a1b4c36b86d90d820b7419282fd1a02357c2838363020500c6007801107560584000806f002e011400284c907420b4486987550f8a0c9405982fd184634a2008c00f0016001400084c900de005c36c8031002200d403987550f8a00fc15a860d0c52012c6998d4902de0c32025c005099200d403987550f8a1b4c0258d2900aa349a025c68f0daa1b4c0b789c503b62214426804b1422507c7e0404b8dae1b4c4e286d9133200141e590831f82279c50b89971c3642744eb403f8db20a9401f86911a72358c0b782fd1342266201fc6d31a6636ac0b780ee802300c4007800b000a0004264806f002e1c7c36a86d70db200fc15280111a164acc097935302020b9c5af40118e3e1b5438b86d70e3a1b64348868f1a7231646b18db5256604bc9a980ff05ce025c68f8d6b10d605a40088d9322de36ca01fc031001e002c0028001099201bc00b86d70db20ad43068629007e34a40498d3b1a0201cc3a7875b223e33bc20380ff2a4e345a01fc2fd00961a3c002871f0daa1af436186d30dae1c7436c80951a4e353c67f805f2282350c1d181d701fe2fa4203813b1e0641e404e8d45007e2dac49c8b7280bf349c02f871f12de458468a8d4b02aa435a025c6d300d23572018c00f000201bc00b86d3006235740258d0b00c607046a4832b19ed012e025806f002e00c46ae800f00021b5436981331b560a94034c0551a91012e00b80311aba003c000806f0bd201a4031804b1a15018e00284c90daa1b5c09781c105a2018c67b4031802e1afc35e90fd0061012e3698035026a012a018c06f00161a3c348800f000a000426480170da600c433e8d6500aa353a04ac6d300ab04d411c40318e3e1c5c38e82a51ac636d4018874d24ae01cc67c803501bd00c617e82a500be00c46d98481016243bc1268d931a4a078c8528d1e806341d4152849322820dcc82d94171ad5003e00580050002132403780170daa1af436186d70db20ac415c862900aa3614001868f05fa3634018874d0e9e1de43ad800f019a36248b0839b012a4acc0e08b3b19ea0b448a440958e3e1c5c38e814b01a2025472c40cd89020332068c0030d7a1b0c68d839f01ee05948cf8d7d03d643b2007c0310eaa1f143a6801700de0004005800505620ae431480551b0a1a3c6c6800305fa132402f86d50d7a1b0c36b86d91a5a0c9400782d11b122cec8b092b31afa0e6c8ce886b1a3500c600b806f0002001415882b90c520154264871f0e2e1b5c38e86d924ae01cc8698cf5006200d40a5813b03821d92066c05f21de093469181e3036a346c776809589c6056202ac0050992058486987550f8a08f400284c90daa1b4c36c800305fa0c94168803f07962aec8548ab2807f1b641cc400b800a0004264806f002e002c15882b9047a18a400180550db21b4c55c86d7179601ac4e18bbf0a3a046436f86b8801701bc00b80010016025436986d915721b5436b803f22820dcc11c8bcb00d62edc4e18023002a0464161405585fa058486987550f8a0154194403f800a0004264806f002e002c04a82fd007d025600284c91aba34a404a80390066024c6ab8cef02c2554c8698d5f1ab61d5c2cb847d22fd025603987550eae1f1440588810f6235546b080950756452c1968d64812b45041c48d1702d2270a049c6d50dae1b640188035007200cc01b8d011aae33bc69d813b037604bc775911c8017001400084c900de002c02a809300e61d543e2832e812700d4019803701a233fa005c8c50015018e019908a80ab1b64464400b800a0004264806f002e0ac400182fd001600fe0b0875121a5002e36c8ab90e3e1c5c38e800b029600d41e5861680171b5436b86d900aa04ec59d81c105a2073c67a400180020254663809319c21c5c369927919ae06241d58ce3199a165c0228c9a8003025466380930002336c037801719a20bf40318ce101ca1b5c36c8c8f007e) (q (ReplayFast.packedGroup 6 0x195c54a80c681830304068ca43079609ba060c0c129622e32060cb97018e026455683cb14861964050855710a601945c98b9101820344306860f001e2e3c0d68f330de2072c8ee8a79169629cc51140d1818e026455683cb148619640328b8b10a62e4c5cb92b7019b10e40af40c7972a031c44280150089031e5ca80c7136e0344a9783f7019a2e3407e884d26b62e42068cb95019a2e3407e8099155a01ac5cb8a35079642c45218885109a217c1a28b65095e2e42066c099155a03345ca40c782c21bfc02280d1171a031c03589ad172e005444280232a6e2d9406c800f00e20d1a06cc0d7172600145c840c781a2031c5c640d181322ab4066c3cb0152290a063c6ff00fe09bc5c88b95018e011400a888d108e220c7dd888b0e8e221442f884d004608fc5218b8b11ea16cc9ad931b07ee08f41138b65000e2e4c5e88b8f0bce2e5a003d44518364e142468301000d031e5ca804501fa2e4400a8885109a0f2c9ad931b14860fdc11e92591ef6016c60a827d1585000600080c68177000413b40678002019a05bc0010d3902ce00085be8163000423740af8002178a055c00126e9029e00087e4814b000435a409d80024e6a04ac00113b9024e0009450812300049e34079800244aa03ac0011fa101be000901080db000460740698002482a031c0011501017e00093c080bb0004878405180021c8a025c0010da101063778ef8807f14c4ace859a806325a420588bd004d007600086cb04ad006e8a98c528023046418186b8800f51149f3800703b2085a007c00f1e66003c00d88d1174200745cd8ba5038e00fc0088b9d0c1e03045cf40118036003c31280110de600c201fc00f003600445cc81c7043601e44688ba1003a2e6c5d286f316ce12641fc8781173a1894018d1dd00b90046007801b038e086c03c82d1164e00745cd88d1174223ec3798ba514de253c0088b9d0c1a2d9c1fc8086803b026455791c9001e006c493871914be00ac00e90b913720ddc03c8099155e046437981111732146c3189589007e2e944688ba12962051c5b38b9d0cfa12645808a211d29006e007801b0c620ddc5d28b8900f200c45cc850d007e02e453b403f801e047c5d08ba50cc22e7a018c00f00360ddc03c8ba5023e2e845c485510e6229bc0888b9d0dea19945938031137204dc288813f0cfa3b1a018c0f3001d006e0078031003649ec4dc401b801e00c41938161001e00c45c48a6f0e6215445cd8ba5075a18f45938137027e00fc448801b286e0be200dc01b086900fe5ce8ba10cca183c33e8ec8806302640188ba50b062e6c0078b8917322abc5938561007e26e428a813f272201442aa826d1d8500fe007803f18e62e8201fc00f17122e64593863d076e3f945a98b9d00f2064c13840358ce23242018cf33001d006e34b944c8023028432c8443242d003e5d28ba3008a003c1e58304801f003c52280850021005e3298b3e80230d445d1801511063eec442885f173e56545ce8b9b173e2e8c00a888510be213401186dd001e2f44257806b13b22d9a007cba3038e02a45d08ba3174a1b740228015110e2e6c5cf866106a20cca005c0010285001e07281ff0b3d001606083468003000400786d7000a103421680010106002c00386bd0da61b5c36082af0c520a6c6c68d810a0e005a002c0010106002c00386d30dae00142718011055e18a414d8d8d1b02005e12a87868023003c21640058002003c0058007000a1c7c38b871d008205646888d07046a0a8c14b82af19fe34042ff8c58801f000421580072ade002c38f86bd0e2e1b4c36b871d0d82020c00884e30a0e01042068d111a123164466800e80230004041842b000e55bc002871d0e2e1a9c00586d30dae1bf43c380b7052e02ac6c5400b800e001438b871d0d56002c008800700021b5435f86bd0da61b5c6d78083081a361c68682970c0604ca008c007000a1c5c38e86ab001634740028d77000e36c400086d50d7a1b4c3608daf0d1a366c283956f0bd62f0404183b9104d003e2f58bc0801700041578d86800f000400582a3000e006c02084e3002e00440058001000a1b5436986d70e3a1b6400789c50f7a05c42888adb18560abc0408d4d009634e4120820b01b2081a00dc0170062002a00bc0070c1a002c00080050daa1afc35e87170da61c7435780170c0e020c0994017852e0002003c011001600040038017052e357c6d786bf0d7a1b4c6cd86070149005e00582af0001001e0058001055e0004002871f0da61b5c38e86d9001e005c17b800717b6020401a87bd08ce082c0c0801b1f4900d600086d90dae02040058297297203fc0148c8f00921af436183b122de0242003c71d000a005c17b800f0022002c000871f0daa1afc38b86d30dae3164003898908ce0a5c72a8213150d005e00780010e3e1af438b86d30dae1c7436c801718b20704a5c840d13060dfa00bc00100160a5c00880050e3e1b5435f86bd0e2e1b4c36b871d0d5e181c0578bc10b5a070403a4007800a33fc68182df000d00460058011002d00c601f8000802300d47d2803500160004008818d006100d632e8559006a015607e8992806b001438e800b0002004415180ed03da006c178818d0dae1b6401a8c2f00aa0abc1304055932e147453340358016005e0008011031a1b641578c2f1b5d004600580010e3e) (ReplayFast.packedGroup 6 0x2e12098c0070749045e0038116825f001c2384121800e2bb208ec007026104460039048821f001c40f410d800e37d2085c0072a79040e0038c0a8203001c63640fd800e315a078c007175d039e0038bca81cb001c5eb40e1800e2cda059c007159102c60038be08153001c5b9407f800e2fe203bc00717c901c60038aba80df001c5e3405b800e2cca02ac007179d01160038cc2807f001c5fe4023800e31c200fc00716c1006e0038c408033001c58f4017800e30f200ad40d019d00469dc800e801b12cc0074007800e1554006805b0022011421b8029005a092416581a1037e06d40dd89a505e90046008800f000e00344ae8031008a00541a8801b004600fa008c007001a086c25980e6801b003404c95c1000e0afc0134007803202a4037800d137a00fc02a86dd00225404007851d000e006400688c3035a03f40229387079e007c5db4011801a2df2003c03f001a01bc4ff903f110a004400b80fd001a01bc4ff903f111a211c445874700320b445db8ba716d6241c0034017803229fc022800d00de27fc81f809900360d4401181028023003403789ff003201540388339213a08f4008801716f501c62ab80190cb21bfc39a805080df00640548099001a03f45dd8bb5008a0d4436e90b107562214441885f1f7656545d982832a3e4cbc1e78b8d278a494c2ac807723022eda00cc02700de1b74058870f00aa026407e90b11116220c3a38fbb0796538ca9a88b5003101be55f805580aa02cc04c80a915f1015604c80b3015252f4038807f001e026455c80fd156e42c43308c0500aa222c60982ff0ad2159c3a395f3118e0394037804480ff02640388ab900fe156455b80558cc2015203fc09915722adc070807f0a3a12e44cc91f90089038681f88831f761b7492983cf277e0112059c099001a2aca038c0710aa21ccc02f800d00e21c3c1674071813200340388ab28163026400695c080e302a4013406f846e0dcc8d6404781c2011a01fc00d1775008e443800d0aba1a1c4be900d0046086c5ee843b18b9008e613843b17a9005e00680d7008a003c00a8351002e22144438439036201c44be83171859006e0068ba6803356fc9298c05020257ca006c045002a22344238885105a2134011801b00de12cc00784b1094a00642aa803f047a02cc0228015110a217c00d806f0966003c36786cb0d8e003400c85b326160af402d80b0816701bc367801b008a0054259800f096202ca01fd31b0bae0fdc12783490d6e044c7bd807f007d02c67d9827d016102ce0368687179100fe0368bab0ab600fa037c04500362a9400d91f500460054442884d07ee173c2d7935b26ce006c200806e801b02cc0068045002a0d4444380f102162dd2025c31f009503c60598b6e801b006c0598019043603c43298bd101fa2dd45b28b6d16b62da4474800c81e302cc5b8408f89660e3a00dc045016603c400a806b011e221c1a88b6f16e2006c085c6dd0699023e00a8885109a008c4e686b1011d006e078806b004602cc5e68b7525424f741b5801b138d023e00a888500460fe41a28099011d040617f81e504c903c60118015110a2134078823d016604041668023002a2214426931b16dd04060118015110a2134078823d26362e02078c01901de230c0358019016629fc04c8351020203c4081c00f035604eca4c4101802a2214011834504b503c600a8885101e1ee49878aa9023226ca037c06f1779030620280c081df0ce41d588e4816703c40228015110a008c00c86ff01de02cc11e88bd07ee0cd2059c5570142196419d80b281df00640778045002a221407880230226048409586b7047a4d7c62a821c81e300c4077835b008a0054442880f0046006432c8557014203c408986b7047a427407c93871dd63cd4035815f08f211141fb936b001d03e62ab81a9135d03c6018855701420054442882d0cb24a0c0e692210336069400780f901e201ac10a8a2d238103e60d480a10cb208ac31640f5823201aa038c51900e103be0228015110a213404c8349047a217c55b80190b66008c162935a81d7119400740198132011407e80eb15f21b74a5e8015110a213400c95ad068e16cc9ad89d926362aa4263942481d70264018802703fa03bc55180f506a203ac7e3800e81eb03bc37f809904860b6457b86370f4903be04c8bff001e03ae57c80fd216203f4442884d15fe009c9b48aa3104a1a1a00dc01b12cd02fe0f58f35162d006e022801b01d61464812806a8037006c107902516f6054405f800f095203bc079c5590a1103be1a880150c3e2ec200dc20d003503ae01181fb25de1564a6640df90ce003a06ecb5d16b256ac59b40d998722f5c085841c817702eca5c40d5835a152c9dc8941163103469ce800e8183106460c409d89a21f3a043cf571ea214ac768406d9722031c04380d10ca61cbc0608b65013a01b40078b8b08762e5c2ae949320362e3a043c099010e2c9479980c6810f03545c58551172e03645c68b9301a20b440608b65018e23d4537863d129e2e3c363860f010e0fdc1fc84d900d5035655680d9171a2e442d98b9301ba037c15e8b9701aa597c43085592cb649c206fc1ad0b1e0314a2383c7091e0e1206ec0c116ca2e4c06f8b9081b32e445c980d101822d9406380d9171618c406e80df801e56ac5cb40dd835604e493b40d981a2)))) (q (q (ReplayFast.packedGroup 6 0x4ea03ac007018e037c02a83cf00320b2c17483bb039607345a581eb00ee04a4091912501ae035403a407780de10e433f81370df202aca9f844d002201d653c812b1fe100661e7806f018e037c1e486cf0d921b341a88123001e10e40be914b0cfe0c743058136800f05cc03a8055010a054403780070066507400c817b283a01c41e382bd270e16cc8e2805b06ca01aa003c0e70d1201e402a8075010a05440378661000e01dc21d88db126a03f4430821b109e204408b8b7b28264dac02cc23d02260d8c9118070800f01bc330808502a216cc2ae95ab00b202c410d80e50952001c15e965f098601f407040078aba1a241e383c9079e0d041a88a850dd2001a02cd5ab0d1212ac37380591132217c43c95672b3d01d6078807503360154042815103020264038806f0b6601e4037855d000e1ba41a180bb2b561984b0b92c5113202c4416821b25be039205dc07f0876464405d84a90202086c00b41818302015403a80e72b5601ba0c0c0550aba01d40cd8181043600c40588059215e409a0c0c075033601540428151030201e639a807883030d442ae80e525be20c44198859113e01bc03f8165016a4a343964075833601d4054803300aa02140a8806f0b660604417883110b24c2c15e91d9078601c400c835102660d5402d4181887647cca7395f506e203f20a1c03f003604d40a1417380f201d439a4085828e02120b4c0e70cc20152042c169010a01bca58808d826e044405485b500aa243c046817282ff04cc046805482fb0f241e381f9251105a604280df018e05a48318735021e04742d1804f0396025c06782c900d20f248f386cf06ae048c74093a282f710ec054417380d6086c036416f895204ca0b4c0c701be04a4008800f0d960fc432b81a1180650242f2412981be031c094415f834a40e49ac8eea80eb01d42ab872f006606440af812510fe08720afc0750e5e00cc0c8815f036205ec1ac80210439059603f8661007d056672e8f4105be3bfa0aac00d018a136a0a9c02d15a1050e254845e8273149c2c641318a4e1622096c52708a1003e29e800e825314fc00741238a82003a090c449001d04762bb800e821f15e400740ef8afe003a074c581001d038e0d9800e81bf06b400740d7897e003a06ac4c1001d031e2a5800e818b151c00740c38a8a003a05fc4b9001d02ee3738c08816f0d440a940a78462029a01dc03d007502ce2868a76814f09f4119408f8b661334996881106820d32046c5b50dca08b421d84a910c257c4a5a867e8033230c00c4087933e061a041c5590aba037a02ed59f251a494a02cc07f007e12b403740538132042a025c5ef171d00ce01988c301320062019c04b0ca654b411e809900b2012c01983cf00de014c0a8805d026e021c0cd81ad0106003a043c06f010e0154098867e810f16cc062854b0872072c33f808d007e04d49a8405d809601740d69447079207e41a886232c15017602c8099047a01bc0298151001e01740cd8083826602a4254842480bb012c02e83c880d30d644f6405d801e01bc04c805302a216cc461823d00b2012c1e7865306820d4419c862305e6023402e806912b2582a034c00f023a04340a08a8480bb16cc01f81350581016604c88c300663bac1de808e80970ce404c83bf00663bac1df80330ca6012c17381cb0e36441a025ca7f0c7601bc029815107760b2c1df82bd11860f3c00c804b07b607d40fc87db06da32e4053800f0242050408e95650b663e2c880803e8097230c32982f7012e006431d805302a20efc18c803307ba0bb48838ae501de0aec38d916f092219e406a95c9163202ec054800f223a0e2c09983f9010d00ce19c808502a200cc0f586530096026402c838100ba0bcc17b806f00320efc11e8069029a0a9404786af01521c6cae480f10266044c28d866e80d300cc1d5805880bb012c01981eb012e071410a818d086a02dc5724059806607ac1ee83210632048ca334033879e00cc190831907b21aa4a3382670c1a08f40a88623026e01bc48d80548067012c0f58653010602cc10a8a7901d202fc32982f30776455c04c80530032023c05480331ff6494409c8068806701bc34494490e22003c019811d0df6116c02c805d083d00ce7b28f691be2398421e843b0066077a059c04b032a08345388a9306a2023c04183cf00de006405980c712ea003ca66811d1eca10ec08780e500ee00fc061818e818f45bc57240b390e6291a047c1b102bd020e0f5804b00bf020c3ef404b8e66038c02f40198ca6155410d80190142035c2c1944908e900667b0821b00320504037819902a216cc02a807100b601b41a1804b011e003c0988c08811f086c0d581ad12824abc09682b3041245f40a682d9078e04fc1738e9e809701b407885610ca6183435182810095006610d801906a2023c08e81430097188409b4019833201bc0a885b3018e086c1a8808f001e2a9c08e85830956006402a80a90262050c373890f2626464409b865d105e0d741af86f91392213c2ea8e9107ee30540254019801e01bc0948019016620c441986e70876216444f872b251a192a063c21b018d027e32c936d220a027a06ec941001d001e00380dc81b3001c06c4151800e2ee20a6c0071389050600381408297001c1174143800e092a094c007025104de0038bc0826b001c5284133800e) (q (ReplayFast.packedGroup 6 0x15403d8327152e012c019809900f22a4c015813b018e037c006807701b900ae01580e328ad01e6799800080ef123c091403fa4a2031c06f803f131501568d480008097000431e9022806700ec02a80328077000401d8ded02c22a5c02580771d6205b47b3407780023ccc72c404b807637b403b8ede8077000404c803b1dbe05847b3816b02e23ac474380ff29720054799945a8077000401d86f502c200f43ef8f8103d60d441ce403d864e000201dc001064e3e04758803b03823a1c0b38f66807700040b087df03da3da47c08eb11cba00ec01e8eff152e18f41468f6b1ece56847ac800309d6012a01dce5d1f023ac403081610fbe07ac7a481ed1ed229e4076935d28c23b4c0e8807900060a6c14682931ed63bfc7a08e5302b2447c01d82ff033a42143ac8f6d1e721a2412692391f1901e600081610fbe07ac7a481ed1ed23e04758837b140e3d9cad084eb0d0a25c454b8b4880ef05d47b34019818e006201fc03f182e031c06f83c50d9e048a03ac6330001015e02b8ab080e3037c1e2406f9d6e3dd42758f7280cf3dcc2c98f7480ab015456f8a0880ab159402a405b8002189470240598a2a14445bd40558aba27aa029c6270001014631c8000809f18f4000c00100a501160fc8138807f00b44394033982e3da2016c0c9208100962888b0705c9008e25386e70f4100860fc8130803f2e3c2b285c4803b048ca9f800e80370d3c08481568033037c00740158132005410d810a802b0054903871b2575005e0f68130802b1bcca3586f306c2026479981150215001e096953f018e003a000c06f002a006c1df83cf01be06940cd808502a200048239343000e005c10d8141015210ec02a866124a6417c49a40178b66007a003c0071186039a000c01500360ef400383bf0352037c461801d04361bec0008021002e12a400c40018aa21964050935f00024db2010c01d043602140a885b3002a037c0cd801f82861984054843b2be204ca00ec06d00360f3c00a80df0336499402a401b802a037c00d821b005a006c00e83c3004a1b3c568401d800e086c00a80df0336230c0428151057a01bc2d9801d0046219442c8833113a3f14058803f188e01fa00ec2cb0cb202840608fe28037005406f806f02de006604281510b66005406f819b000e230c099816911aa57c406680a8802b001c2a888c3010a054400a8019078e50749c383c5057a0b2c367834106b201bc2d9801b00462184408801f0066086c010801d039100ce0a0885b005b12ac03640218416083c0ab83410aa204ec0e682e900a2168c9e6810d0282216a00fc55101362b140e6801d822604cc25480328037154432c80a11dd607341078fe3043a52bc7814019800e006400d800b0b463baa00dc007003200b404288c303f20f3c00a801b0d8e1b2c36783c9248e0af4165801d1f6604e402d82831679006e0038019005a02140a8855100de16cc46181f90ab20f3c00a801f005604940348021151a01c415e82630046053443088591022227402286b309521cac00d404581b20464019c4d3015100b62a88741281210ba00fc0071186021400c81f92b3615641e7801502a200b400f924707ba1b24366831d0c160234037401f80de16cc1a88067079204dc08882bd0046130c4308045026a213ca1440198032007c5628021005b054c0d0402180522b4200fc021000e1544461808502a2007c32c80a11dd602640e6820f01ce323c7f1932707ee50247818439151a01a415e923900de4714430884f010e4d6a00fc019079e005400388c3010a054400f8135025e00cc016806e806702140a883f9015100b6072843b11b619fc08194dd026d007e0038085002a230c0a8801f06a20f2415e806f0b66008c430884f10224b6402c936b00d5008e323930b02c9007e0108019079e491c3648501003d008600c83cf000e154410583db03ea22fc02780210342049c284801e804314240168ad1003f00540868141000e230c042815100de16cc00f834110f22264073925300a9007e042815100de16cc00a810d0282001c46183c9057a026403880210c8e3e2c430802324da007a010c16900dd00661e78015000e230c2a880850d8e1b3c1e482bd0596006405e80cb27ca082c45f815f009e3f0c60a8021072e0684057805b0c520fd200cc6cf07920af41e78007118602149238019006612ec25a93ff00b701bc0a881370222041c0a58f8b109604d456a4033802a1b3c00380191186021403783c9059600cc04d81a11f6644745f18137022205fc05440338d961b1c2a881cb039a083c7d68091020a10ba010c3f10259006636783c90aa2196405090c728123f8a00ac0070aa2008400a81cb039a083c00c801101d63c0ca5c842e8033001c2a88015039600cc1088018806715441e383c505921b3c8f1811d001d005600385510136025c019811d00b6043c00a405b800e154404d8033012e0062019c011001e035c0d04019800e0474608801900a900862a8834b283a21fc09283c903420b2406b8123001e04840fc91e3146e033a003c173010a05440378007018e037c02a802100660f1c9c383c5057a1b3c36486cd0246003c21c85592926471409b885900b6439c44e86e92439008600380c701be1cd40288075078e50741e282c905d21b3c1ac81cb039a048c007953f091e00845388a730436) (ReplayFast.packedGroup 6 0x1ba403590370e4e0f3c32e801f001a2f145df803301c206f404d802f0a5e18fc3a5401f803a01acb0b94b3177a00cc0a380e1176a06f404d802f06d2007c5b7402f81be031c0e5402b80522eb45d5801d06b64ccc41f8fbb0dd201ac92983cf005e08f412c94ed174e1f3c05a8815057a4c3c015402fa66620fc415802f057a567c05a85af2bca2e9a017c01d00d64d7c01583c72c6e2da2014c01d107e3eec374806b06b60d0c288851b00da02ec04b8bad0e324ccc0148ba7175602d492985b3057a0f3c3d084a9005500a641f8fbb14be097c1ac85af00ba2eaa007c07713a6003a00fc3f9003d0076014801d005d00a602a801d009e00a48cc8069009a10dc040835703221b14033806300f608ec07582e9004d01a68fa804f00521b1c040401d8aaa00a400e84d90d8e013c040402f961200a605180a700f6019c031840108260264025871b00fa00a401784db1586009a017c07d00d21c64082802f25f20bc401340298146104c0148436814f01bc21a40a380de10b2042c00d0cca197403c809916620334121405780f226a2006c66b187619ac3328bc500a202142fa85ed00ae16c41a183730cd61994372800d0e4a0dec5e280a310f2206c27d8015815e01b2006c0850bda015c3358665014e1f4c44c86e5068616c4006806b002a01b40578bc4802b16c41a186e5094e0e4c0118272801b40dc1be801500da13bc2b29065001a03141fb84d8814f02142f680570b620d0c1b9866b0cca1b9443c8bc5014702bc03684ab094e01ac0aa807f01463e4c2738ec0814713c42728ec4810b015c1e585b1068619ac33286e50cba2f14042806b0aaa03245264085815e01b425388790fa60104066804b130d015e1e5805680bf157406840578cd6199432e8057176e0334524405781ca2f12022c03314c20c6c342813d00fa545a018c51b00ad007602584130802007401881eb037900c63ef8054803b00742aa84db0d8e013c05e401d8802017c26b841300aa03b403c81b5003a049c01880cf005e3e3c0c84031802a0114a2b401d8aaa00c400e40019616000203fd45d000101ee14b800080df01fc000406980f60002033c2a90001018e151800080bf0624000403380a600ca01ec4a90b36210c407882d099e4b7c089819b2b9100ce000803300c2020403e803d14f23ee4033403d807a0264030808100fa01e453c935d0e32023402f81c1036a323c34180630d9a2d2a031c00100c2018c301936d05220bda02fc061010201f49ae8a79007a01e4021805f189a518438d81cd01360974030808100fa29e4033c08d15f9017e00082a30869010e03e871b00d100f6030808100fa009a001c50d0005005e53c8016805b1c6c4c78a5c803f1264b15401b83ea006a009c6e7094e15849cc40098b62011c03689bb00d6129c129887907f2552c32889b2800747f480040018026038c03c805f0002037401e804f0096002400f8003137600b45d3860f175900b64fc8ac68007037403c804f0012007c016805f0182010c7748a93227e00ec00185ed00ce3b9a01dc0a71c9d00b603c804b2a160374060803d005a0824004804f00be3d2c76e8f051e9a3ab47a7816b0d16281200fc009009e021438d80dd007a01e402580c1177e09b400f8209005a3d343458f4e803f03740608bbf171e007c33e806e803f012c027803d00be030406e801f0d162b1a00fca1314021a2c0214009807a017c06080a3182e00245d4801f1ede165c7714009879e013c01d86c9078601e40608fb1009e037433e80088147013c01d83cf0d9201c2022ca93008900b6016924080bf013c02f408780ee141c2848017017d01a63d78fa080bf021c06580850e3200ec3648069014603041e283c303ce3ec402f94ac8147455c549935903862b4c5a54069810e009a000c0750002021401d80870e321b14ac485df0236100c9a0804b014629e499a8a1900d1028e000807500761b1412f80850e32307402580d90236178438d809901e2455c051935281e301d401d80850d8a1c642ef9589102503ae2aa81cb077e0bbc01340e78a3601aa000cb030001039608f800080cb019400040e3952e0002070c8e700010376503800081b30ddc00040d7914a000206ad32b0001034e95d8000819f465400040cd9c060002065cdbb0001032658280008183568400040bd929e000205dd123000102c65378000815f234400040ab9eaa0002054cc990001025e4318000812344d4000408da0360002043c715000102167f0800081031c34000407f8e16000203ec731000101ee384800080ef1bcc00040618de20002023c72f000100ee389800080670edc000401180222c62010c00103360f3c2c78a93153a037c2ae802127e6499444c8acd105a1bcc28284a50a6100ae06f83c68027000404c8a97064e012c019805500f602040098a7926ba51845398011018e03ac09d800f0d9e3ef2009c00100260c9c54b804b0066037a009c00100260c9c54b804b006602640758011018e2c62009c0011dbe00ac02a8327152e012c019803b070a162c7a481d103e607dc7698eb101f6068c3c7878b00261e5c001829301a63d02015c0011e6600041938a97009600cc01580df1da500ae000804b00762a4c7a4802b1d0e2a5c065815d1d6203dc03081d708f60154193803303461e3c02380131e820a4c001402b8002))) (q (ReplayFast.packedGroup 6 0x3e013800d800e02c45df88c30731002e0038bb30016014c000400b800e02345d94009808e01bc0004007809e000400a8009000e013c000804b005a1444286801113750026006800b009e001c007801d0002011c06986ed0686012c4e380090023230c3b7400f809e000402380d30016001c016800f00d9003600e800b009e000402380050096001c069800d137a01b4035800f82321bb41a184a7027e50143c287d3103605e40bb9021008213dc27c80db084209448508073006e00e404e94ec801b00644de400b80f20014595801d00d6013c000804700f2002cb3482428017001c1e5800b001e0fe40278001010a011c0698079146601b446180b31651002e03c8b20800f001c558807d000a2acc0258999009e034c00080190125001e00e80051566012c4cc806b000e0fe40278aa9000202ac057865d157a2d5c03640078006012c4cc8abd015e0074035851b00da007c009400581ca01d40004003809e00060258003000202644e389c3000e195c006837313820014a5889bb1366002cad5804c801b000402b400b803a1984035850d0166022c1fb88bd1365001605d80a900ca01b400280c2800f000404c87a4800b236c4d94003800202643d2801d000e00044de80030cb202844e380991382001430789bf00664a0c07c8eea800702640008007003a01ac4e389bd13660fe400589bb09321e0400189bf00da1e94030814f00f2051404b871b0e3200ac36586cf097a4f6c052936d0706026c17b400b803a01ac05d806d02b602c44df40079386000604c801d000203d40034001801a00040058079005a001c1e780bb1562146c0898161012e1c6c7d0801101be0694079803c80230f1453193cc801b000405d8ab100f200b428d8161000e044c0fd816301a22ae455e8a9b0aba1ba404b871b14ba3e840cd8ec5260a20b44a84001800200b455c806d15622af40a48b568003003400583cf02c20dcc2a8826d0032005c574813f01622c4c0088161017a1b2476283c30002011475285ed1d8d005e00583cf00da02f403086c918620f14038808503364b12005c0170016006600e802300d5002e006801715720dcc005803300322a4c0e1913f02c20dcc72c801b003e3b1200dc16106e6396400d813f1559006e754868d1d8d00660b0800b001a0dcc00b8e59003e3aea00bc00b02c200341b980bb012e29e40218086801700740b0800d06e6001c089800b0176025c558871b002e00c40b8816715ba29747d080211d31005e00580970e3602ec0b0800d06e6001c0898fa1169a01ec02d8abd02c2044c1b9871b1f42297455886e9002e058c55a8ebb010a07c4763401780be493a005c00700222ac4005801d00620164566400b803a01ac55e800b00d9004603e904a801b01e454d400ba156058c9374007800e02ec04c8079001a004455b8abd00fa002c0168a9f15722a6c0368aa90a22009425380c320c600a45594007801a001c0088099156201e4016851b079e2adc0b0801700322c3c00d8b1c805b0074035401b879e006a00cc01d0031006e00e8099156e005c558807902c201ac55e8b0f015a013200bc01d156205840fd80e715722af400b80d1005e01c41ac8406802f00740358ab12b562bcc5544007803a003404c8ab1156e01e40088161002e2a4ca9d801b01ce01ac55c8abd153649a401f86610dd201b476385e90b6a001c01d835306f23cba00bc01d02c2026402a95fd00f2004400b807f005a00cc9ae8a790d0a0a1c5398088805b007403c80550022026400b807f02c2323cafe89b100924cd200bc01d013201e40b08097002e0174625802c80bb007403b809902c226c44c194b8802f026403c81b50f5e001c1e280172799015600e800d01322ac40738e8c807f05840368ab500ee025c38d814f00561b2c3679507014900ae24d8fa1263d008e288806c803f026403c8a9b027e01b2008c099002202ec0134011803a2be40b08079001a2a7c0358a9b00da129c2888025027e4c34406881701be031c40c878909ee05dc2ac81fb0021003603c801d003e008c05d806d0dce01ac28884a700fa00341ad8b310486002c59780d716422cac014c3f9011d008e00f800d004600a403c8b31003a01e41ad8161005601541e7801980e21b3c00c8007007d015600e806b06b649a4026c00700d900ae00e806b0a360da45888499164100a6006835b00f2090a011c00d00f22ca200fc00d001f01e459a400d803a0d0c035800d1242003c036813f0dde129c28894050f0a1f4c40d817702f2408402084f709f2076406d8309091208dc3ee83d6801f0074035800d01762ec428d816106b60dcc55f8007261e12a4406800f2702509c5e1400f817601dc05b834f035e4c7c284894320fe280a003c01d01a61c6c05f800f01be03bc0748a630246491c6478359013e001a006c01d0dd201ac1a1837306b6058400687cb101a53b411e930d00da01dc05d80230a3602045d693330e322eac330801f26d612a41fb80d5174e16cc2e692dd0f91007e00780ef01d2007a011c01d00d602e49d0401f8e324ccc882947705ee250c112400f817e034c38d800e801b0074374806b06861f4440c8029001a02ec0368023027e408402084a7280a13dc1e983d1044213e43c2856b0be205dc0bc80db04510036013801d00d600acad3806d00520d0c041801d1f76) (q (ReplayFast.packedGroup 1 0x254005400180021a240014001800e00340008053177d003600e8009015e01b4028800b001a01ac003800f0ca600445b68ba9006a2f0a008c0090121) (ReplayFast.packedGroup 0 0x26400280090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41597 : (runProg 6 (evenMask 217) (s41597,get4 s41597 0) p41597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h104 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z779 u14 14) u32 32),Z4884,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1740 100),Z5754,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2660 u99 99),Z6887,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3854,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z950 84),(R Z5291 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R Z5827 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2874 u117 117),(R Z7078 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4441 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5401,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6118,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7527 u28 28) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4727 u127 127),Z577,Z577⟩,⟨Z1368,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1368,Z1368⟩,⟨Z2440,(R (R Z6542 u28 28) u99 99),Z2440,Z2440⟩,⟨Z3428,(R (R Z7787 u104 104) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3725,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4903 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,Z5772,Z1782,Z1782⟩,⟨(R u100 Z2698 100),Z6911,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u78 Z293 78),Z3967,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1009 84),Z5319,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2054,(R Z5853 u117 117),Z2054,Z2054⟩,⟨Z2913,(R Z7211 u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4465 u32 32) u96 96) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1175 71),(R (R Z5432 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2263 u36 36),Z6250,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 Z3207 126),(R Z7596 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4793,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1392,(R (R Z5629 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2484,(R Z6650 u99 99),Z2484,Z2484⟩,⟨Z3477,Z7841,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R (R Z5237 u32 32) u96 96),Z882,Z882⟩,⟨Z1894,(R Z5788 u127 127),Z1894,Z1894⟩,⟨Z2732,(R Z6972 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z322 71),(R Z4239 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1030,Z5366,Z1030,Z1030⟩,⟨(R u121 Z2128 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),(R Z7276 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,Z4579,Z514,Z514⟩,⟨Z1235,Z5475,Z1235,Z1235⟩,⟨(R Z2346 u125 125),(R Z6362 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,(R (R Z7692 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4834 u32 32) u96 96) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1490 93),(R (R Z5645 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z5273 u117 117),Z907,Z907⟩,⟨(R (R Z1948 u46 46) u54 54),Z5805,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2827,(R Z6998 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4319 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,Z5383,Z1103,Z1103⟩,⟨(R Z2188 u108 108),(R Z6010 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3021 57),(R (R Z7449 u28 28) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R Z4646 u127 127),Z546,Z546⟩,⟨Z1296,(R Z5508 u127 127),Z1296,Z1296⟩,⟨Z2407,Z6438,Z2407,Z2407⟩,⟨Z3378,(R (R Z7754 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4864 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z6789 u108 108),Z2608,Z2608⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z785 78),(R Z4888 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1746,Z5758,Z1746,Z1746⟩,⟨(R Z2664 u99 99),(R Z6891 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R Z5303 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),Z5835,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,(R (R Z7133 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4446 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5405,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6142 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3104,(R Z7562 u108 108),Z3104,Z3104⟩⟩,⟨⟨Z584,Z4774,Z584,Z584⟩,⟨Z1373,(R (R Z5617 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2451 u127 127),(R Z6558 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3439,(R Z7812 u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5776,Z1791,Z1791⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6923,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z306 7),Z4014,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),(R (R Z5341 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2089 57),(R Z5857 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2927 u104 104),(R Z7244 u108 108),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z476,Z4523,Z476,Z476⟩,⟨(R Z1205 u20 20),(R (R Z5436 u32 32) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2306,Z6298,Z2306,Z2306⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7615 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z4800 u32 32) u96 96),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1424,(R (R Z5633 u32 32) u96 96),Z1424,Z1424⟩,⟨(R Z2503 u108 108),(R Z6678 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3498,(R Z7850 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R (R Z5241 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1908,Z5793,Z1908,Z1908⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6977 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4262 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1051 93),Z5371,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2140,Z5962,Z2140,Z2140⟩,⟨(R u121 Z2957 121),Z7292,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,Z4590,Z522,Z522⟩,⟨(R u121 Z1265 121),(R Z5480 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),(R Z6382 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R (R Z7736 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4849,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2564,Z6746,Z2564,Z2564⟩,Z3560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,Z5277,Z915,Z915⟩,⟨Z1957,(R Z5810 u127 127),Z1957,Z1957⟩,⟨Z2834,(R Z7019 u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4425 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,(R Z5389 u127 127),Z1112,Z1112⟩,⟨Z2194,Z6026,Z2194,Z2194⟩,⟨(R u57 Z3031 57),(R Z7456 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z551,(R Z4658 u117 117),Z551,Z551⟩,⟨Z1328,(R (R Z5601 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2417,(R Z6454 u28 28),Z2417,Z2417⟩,⟨Z3385,(R (R Z7760 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),Z4868,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z5740,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z799 78),(R Z4893 u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1752 100),Z5762,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2668,Z6895,Z2668,Z2668⟩⟩,⟨⟨(R Z269 u14 14),Z3868,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1001 84),(R Z5307 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),Z5840,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,Z7160,Z2897,Z2897⟩⟩,⟨⟨Z436,(R (R Z4451 u32 32) u96 96),Z436,Z436⟩,⟨(R u71 Z1161 71),Z5410,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z6166,Z2246,Z2246⟩,⟨(R Z3120 u108 108),(R Z7588 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4780 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1379,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1379,Z1379⟩,⟨Z2459,(R Z6582 u104 104),Z2459,Z2459⟩,⟨Z3446,(R (R Z7827 u99 99) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u65 Z849 65),(R Z5207 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),Z5780,(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,⟨(R u100 Z2706 100),Z6931,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z312 7),Z4042,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1017 84),(R (R Z5345 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2112 121),(R Z5862 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,(R Z4539 u117 117),Z481,Z481⟩,⟨(R u84 Z1209 84),(R (R Z5440 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6326,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3302 126),Z7630,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4812 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1434 84),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),(R Z6698 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z5245 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1922 u69 69) u117 117),Z5797,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 Z2812 126),Z6981,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,Z4286,Z334,Z334⟩,⟨Z1076,Z5375,Z1076,Z1076⟩,⟨(R Z2160 u58 58),Z5978,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7354 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z529,(R Z4618 u127 127),Z529,Z529⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5496,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6406,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3353,(R Z7742 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4854,Z705,Z705⟩,⟨Z1571,Z5708,Z1571,Z1571⟩,⟨(R (R Z2582 u54 54) u58 58),Z6755,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3828,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),Z5282,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1972 u104 104),(R Z5816 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z7026,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4430 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1124 u94 94),(R Z5393 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2204,Z6054,Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R Z7483 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z559,(R Z4670 u127 127),Z559,Z559⟩,⟨(R Z1340 u94 94),(R (R Z5605 u32 32) u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2425,Z6502,Z2425,Z2425⟩,⟨Z3413,(R (R Z7764 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),(R Z4872 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,(R Z6845 u28 28),Z2629,Z2629⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4899 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5767 u127 127),Z1756,Z1756⟩,⟨Z2693,Z6899,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z288 78),Z3882,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1005 84),(R Z5311 u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2044,(R (R Z5849 u117 117) u127 127),Z2044,Z2044⟩,⟨Z2905,Z7193,Z2905,Z2905⟩⟩,⟨⟨Z456,(R (R Z4459 u32 32) u96 96),Z456,Z456⟩,⟨(R u71 Z1169 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6190,Z2254,Z2254⟩,⟨(R u126 Z3201 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4786 u32 32) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1388,(R (R Z5625 u32 32) u96 96),Z1388,Z1388⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6634 u99 99) u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3470,(R Z7831 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5214,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5784 u117 117),Z1871,Z1871⟩,⟨(R u84 Z2710 84),Z6957,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4203 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1021 84),(R (R Z5349 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7258 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z4554,Z486,Z486⟩,⟨(R u84 Z1221 84),Z5467,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z6342,Z2336,Z2336⟩,⟨Z3319,(R (R Z7647 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4830 u32 32) u96 96),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1443 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u57 Z2525 57),Z6717,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),Z5265,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1928,(R Z5801 u127 127),Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z6993 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1081 30),Z5379,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2183 u108 108),Z5994,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z541,(R Z4634 u117 117),Z541,Z541⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5504 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2401,(R Z6422 u99 99),Z2401,Z2401⟩,⟨Z3372,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4859,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),Z5717,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2596,Z6764,Z2596,Z2596⟩,Z3602⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3835,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z943,Z5287,Z943,Z943⟩,⟨(R Z1976 u104 104),Z5821,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2857,(R Z7049 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4435 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,Z5397,Z1129,Z1129⟩,⟨Z2213,Z6094,Z2213,Z2213⟩,⟨(R u121 Z3059 121),Z7510,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4691 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1355,(R (R Z5609 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2431,Z6522,Z2431,Z2431⟩,⟨Z3422,(R (R Z7778 u99 99) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4876,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z5750,Z1729,Z1729⟩,⟨Z2635,(R Z6878 u108 108),Z2635,Z2635⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u14 14),(R Z4885 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1741 100),Z5755,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2661,Z6888,Z2661,Z2661⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3858,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z952 84),Z5293,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z5829,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7080,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4442 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R Z5402 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6126,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7553 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R Z4730 u127 127),Z578,Z578⟩,⟨Z1369,(R (R Z5614 u32 32) u96 96),Z1369,Z1369⟩,⟨(R Z2448 u127 127),(R Z6546 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3430,(R Z7788 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z5193,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u36 36),(R Z5773 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2699 84),Z6919,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z3997 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1010 84),Z5322,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2055 u36 36),Z5854,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2922,(R Z7217 u28 28),Z2922,Z2922⟩⟩,⟨⟨Z470,(R (R (R Z4466 u32 32) u96 96) u127 127),Z470,Z470⟩,⟨Z1182,(R (R Z5433 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2264 u36 36),(R Z6254 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7598 u99 99),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4794,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,(R (R Z5630 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2490,(R Z6654 u104 104),Z2490,Z2490⟩,⟨Z3489,(R (R Z7844 u104 104) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R Z5238 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1898,Z5789,Z1898,Z1898⟩,⟨Z2735,Z6973,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4243,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1044 u29 29),Z5368,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2131,(R Z5872 u127 127),Z2131,Z2131⟩,⟨(R u121 Z2953 121),(R Z7287 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z515,Z4582,Z515,Z515⟩,⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),Z6366,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3327,(R (R Z7693 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4835 u32 32) u96 96),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5646 u32 32) u96 96) u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z5274,Z908,Z908⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5806 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2829,Z7003,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z343 7),Z4334,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,(R Z5386 u117 117),Z1105,Z1105⟩,⟨Z2189,(R Z6014 u108 108),Z2189,Z2189⟩,⟨(R u57 Z3022 57),(R Z7450 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R Z4647 u127 127),Z547,Z547⟩,⟨(R u30 Z1305 30),(R (R Z5598 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2408,Z6442,Z2408,Z2408⟩,⟨Z3380,(R (R Z7755 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),Z4865,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5731 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6791,Z2610,Z2610⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z788 78),Z4889,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1749 100),Z5759,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2665 u99 99),Z6892,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),Z5304,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),(R Z5836 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,(R Z7135 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4447 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z5406,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2241 u99 99),(R Z6150 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3115,Z7565,Z3115,Z3115⟩⟩,⟨⟨Z586,Z4775,Z586,Z586⟩,⟨Z1374,(R (R Z5618 u32 32) u96 96),Z1374,Z1374⟩,⟨(R Z2452 u127 127),(R Z6562 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3441,Z7816,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5200,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1860 100),Z5777,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2703,(R Z6925 u99 99),Z2703,Z2703⟩⟩,⟨⟨(R u7 Z308 7),Z4018,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1014 84),(R (R Z5342 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u57 Z2095 57),(R Z5858 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2928 u104 104),Z7246,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u78 Z477 78),Z4526,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1206 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2310,Z6306,Z2310,Z2310⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7627 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4807,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1428 84),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6682 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3500,(R Z7851 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R (R Z5242 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1919 u69 69),Z5794,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6978 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4263 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1054 93),(R Z5372 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2151,Z5966,Z2151,Z2151⟩,⟨(R u121 Z2961 121),(R Z7316 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z523,Z4594,Z523,Z523⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5492,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6390,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3341,(R (R Z7737 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4850,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5650 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2570,Z6748,Z2570,Z2570⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z5278,Z917,Z917⟩,⟨Z1960,(R Z5812 u117 117),Z1960,Z1960⟩,⟨Z2836,(R Z7022 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4426 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5390,Z1114,Z1114⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R Z7457 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z553,(R Z4659 u117 117),Z553,Z553⟩,⟨(R Z1336 u94 94),(R (R Z5602 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2418,Z6486,Z2418,Z2418⟩,⟨Z3386,(R (R Z7761 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),Z4869,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6818,Z2619,Z2619⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,Z4895,Z802,Z802⟩,⟨(R u100 Z1753 100),(R Z5764 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2671,(R Z6896 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨(R u84 Z1002 84),(R Z5308 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),Z5841,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7167 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4453 u32 32) u96 96) u117 117),Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z5411 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z6174,Z2248,Z2248⟩,⟨(R Z3121 u108 108),(R Z7589 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z595 u108 108),Z4781,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1384,(R (R Z5622 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2461,Z6594,Z2461,Z2461⟩,⟨Z3447,(R (R Z7828 u99 99) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R (R Z5209 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u108 108),Z5781,(R (R u100 (R Z1868 u99 99) 100) u108 108),(R (R u100 (R Z1868 u99 99) 100) u108 108)⟩,⟨(R u84 Z2707 84),Z6934,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4046 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1018 84),(R (R Z5346 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2115 121),(R Z5863 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4546,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1212,(R (R Z5441 u32 32) u96 96),Z1212,Z1212⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6330 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3304 126),Z7631,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4827 u32 32) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1435 84),(R (R Z5638 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),Z6702,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R (R (R Z5246 u32 32) u96 96) u127 127),Z899,Z899⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5798 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z2813 126),(R Z6982 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4294,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5376,Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),Z5982,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7357 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z535,(R Z4619 u127 127),Z535,Z535⟩,⟨(R u121 Z1276 121),Z5497,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),(R Z6410 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,(R (R Z7743 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4856,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z5710,Z1572,Z1572⟩,⟨(R Z2584 u58 58),(R Z6760 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3829,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z5283,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1973 u104 104),Z5817,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2842,Z7035,Z2842,Z2842⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4431 u32 32) u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1126 u94 94),Z5394,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z6058,Z2207,Z2207⟩,⟨(R u121 Z3047 121),(R Z7484 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z561,(R Z4671 u127 127),Z561,Z561⟩,⟨Z1341,(R (R Z5606 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2426,Z6510,Z2426,Z2426⟩,⟨Z3415,(R (R Z7765 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),Z4873,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5746 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,(R Z6852 u108 108),Z2630,Z2630⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z4900 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5768,Z1757,Z1757⟩,⟨(R u100 Z2695 100),Z6900,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1006 84),(R (R Z5314 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2046,Z5850,Z2046,Z2046⟩,⟨Z2908,(R Z7198 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4461 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1171 71),Z5415,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2255,(R Z6194 u28 28),Z2255,Z2255⟩,⟨(R u126 Z3202 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4789,Z599,Z599⟩,⟨Z1389,(R (R Z5626 u32 32) u96 96),Z1389,Z1389⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6638 u99 99) u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3471,(R Z7834 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z5219,Z859,Z859⟩,⟨Z1879,(R (R Z5785 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z6961 u28 28),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u71 Z319 71),Z4215,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1022 84),(R (R Z5350 u32 32) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2123 121),(R Z5867 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7261 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z490,Z4559,Z490,Z490⟩,⟨Z1224,Z5470,Z1224,Z1224⟩,⟨(R Z2342 u125 125),Z6350,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,(R (R Z7648 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4831 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1484 93),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2535 121),Z6719,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3522⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨(R u84 Z904 84),Z5266,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨(R Z2821 u117 117),(R Z6995 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,Z5380,Z1082,Z1082⟩,⟨(R Z2185 u108 108),Z5998,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z7418 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z543,(R Z4635 u117 117),Z543,Z543⟩,⟨Z1288,(R (R Z5505 u117 117) u127 127),Z1288,Z1288⟩,⟨Z2402,Z6426,Z2402,Z2402⟩,⟨Z3373,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4861,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),Z5718,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2602,(R Z6783 u28 28),Z2602,Z2602⟩,Z3610⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3837,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z944 84),(R Z5288 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1977,(R Z5824 u117 117),Z1977,Z1977⟩,⟨Z2858,Z7050,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4437 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z5398,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2215,Z6102,Z2215,Z2215⟩,⟨(R u121 Z3060 121),Z7520,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z573,(R Z4706 u127 127),Z573,Z573⟩,⟨Z1358,(R (R Z5610 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2432,Z6526,Z2432,Z2432⟩,⟨Z3424,(R Z7779 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z758,Z4877,Z758,Z758⟩,⟨(R Z1734 u36 36),(R Z5751 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2644,Z6884,Z2644,Z2644⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z782 u14 14) u32 32),Z4886,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1743,Z5756,Z1743,Z1743⟩,⟨(R Z2662 u99 99),Z6889,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z5296,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z5832 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),(R Z7097 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4443 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5403,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2238 u108 108),(R Z6130 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7557 u104 104) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4768,Z580,Z580⟩,⟨Z1370,(R (R Z5615 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2449,(R (R Z6550 u28 28) u104 104),Z2449,Z2449⟩,⟨Z3433,(R Z7791 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),(R (R Z5195 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1788 u36 36),Z5774,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2700 100),Z6920,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z3998 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1011 84),Z5324,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R Z2925 u104 104),(R Z7223 u108 108),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5434 u32 32) u96 96),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2267 u36 36),Z6286,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3231,Z7603,Z3231,Z3231⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4796,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u84 Z1422 84),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6666,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3491,(R Z7846 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z886 u20 20),(R (R Z5239 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1899,Z5790,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6975 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4246,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1046,(R Z5369 u117 117),Z1046,Z1046⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z7288 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,(R Z4586 u127 127),Z518,Z518⟩,⟨(R u57 Z1250 57),Z5478,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2377 126),Z6370,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,(R Z7696 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4836 u32 32) u96 96),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5647 u32 32) u96 96) u117 117),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2556 u117 117),(R Z6738 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z5275,Z909,Z909⟩,⟨(R (R Z1950 u46 46) u54 54),Z5808,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,Z7010,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z344 7),Z4338,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1106,Z5387,Z1106,Z1106⟩,⟨Z2191,Z6018,Z2191,Z2191⟩,⟨(R u57 Z3029 57),(R Z7451 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z548,Z4649,Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5599 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z6446,Z2413,Z2413⟩,⟨Z3382,(R Z7756 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4866,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6794,Z2611,Z2611⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z795 78),Z4891,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1750 100),(R Z5760 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2666,Z6893,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u84 Z999 84),Z5305,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),(R Z5837 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,(R Z7141 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4449 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5407 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R Z6154 u108 108),Z2243,Z2243⟩,⟨(R Z3118 u108 108),(R Z7568 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z589,Z4776,Z589,Z589⟩,⟨Z1375,(R (R Z5619 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2453 u127 127),(R Z6566 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3443,(R (R Z7818 u99 99) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5205,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108),(R Z5778 u127 127),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u108 108)⟩,⟨(R u100 Z2704 100),Z6926,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z309 7),Z4022,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1015 84),(R (R Z5343 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2097 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2929 u104 104),(R Z7248 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u78 Z478 78),Z4527,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5438 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2313,(R Z6310 u28 28),Z2313,Z2313⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7628 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4810,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u84 Z1429 84),(R (R Z5635 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6690 u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3501,Z7852,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5795 u127 127),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2745 u61 61),Z6979,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4270,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1060 93),Z5373,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5970,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R Z7322 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z525,(R Z4607 u117 117),Z525,Z525⟩,⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2386 126),Z6394,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,(R Z7739 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4852,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R (R Z5651 u32 32) u96 96) u127 127),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32),(R (R u30 (R (R Z1521 u14 14) u29 29) 30) u32 32)⟩,⟨Z2576,Z6749,Z2576,Z2576⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z932,Z5280,Z932,Z932⟩,⟨Z1969,Z5814,Z1969,Z1969⟩,⟨Z2838,(R Z7023 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4427 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,Z5391,Z1118,Z1118⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z7458,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,Z4663,Z555,Z555⟩,⟨(R Z1337 u94 94),(R (R Z5603 u32 32) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2422,(R Z6494 u28 28),Z2422,Z2422⟩,⟨Z3388,(R (R Z7762 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),Z4870,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5743 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R (R Z6843 u28 28) u104 104),Z2620,Z2620⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),Z4896,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1754 100),Z5765,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2677,(R Z6897 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z271 u14 14),Z3880,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1003 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5842 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7169 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z444,(R (R (R Z4455 u32 32) u96 96) u117 117),Z444,Z444⟩,⟨(R u71 Z1165 71),(R Z5412 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨(R Z3123 u108 108),(R (R Z7590 u28 28) u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z596 u108 108),Z4782,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1386,(R (R Z5623 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2463,(R Z6614 u108 108),Z2463,Z2463⟩,⟨Z3449,(R (R Z7829 u99 99) u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z5212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108),(R Z5782 u127 127),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u108 108)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6940,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4201 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1019 84),(R (R Z5347 u32 32) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2117 121),(R Z5864 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z7255 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4550 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1215 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6334 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7637,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4828 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1436,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1436,Z1436⟩,⟨(R u57 Z2518 57),Z6710,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),Z5259,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6986,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4298 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1078 30),Z5377,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5986,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7358 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z538,Z4622,Z538,Z538⟩,⟨(R u121 Z1277 121),Z5500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6414,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3357,(R (R Z7744 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4857,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5711,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6761,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3830,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z5284 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1974 u104 104),(R Z5819 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,Z7038,Z2843,Z2843⟩⟩,⟨⟨Z387,(R (R Z4433 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1127 u94 94),Z5395,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,(R Z6062 u28 28),Z2210,Z2210⟩,⟨(R u121 Z3048 121),Z7486,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z564,Z4683,Z564,Z564⟩,⟨Z1352,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1352,Z1352⟩,⟨Z2428,(R Z6514 u104 104),Z2428,Z2428⟩,⟨Z3417,(R Z7767 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),Z4874,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u99 99),(R Z5747 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,(R Z6866 u99 99),Z2632,Z2632⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z4901,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,Z5769,Z1758,Z1758⟩,⟨(R u84 Z2696 84),Z6901,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u78 Z291 78),Z3884,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1007 84),Z5317,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2052 u36 36),(R Z5851 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2909,Z7200,Z2909,Z2909⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4462 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1172 71),(R Z5416 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z6218 u108 108),Z2258,Z2258⟩,⟨(R u126 Z3204 126),(R Z7594 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4790,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1390,(R (R Z5627 u32 32) u96 96),Z1390,Z1390⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6642 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,(R Z7837 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5221 u127 127),Z864,Z864⟩,⟨Z1885,Z5786,Z1885,Z1885⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6965,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 Z320 71),Z4223,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R Z5868 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z7262,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,Z4562,Z493,Z493⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2344 u125 125),Z6354,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3322,(R Z7674 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4832 u32 32) u96 96),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1485 93),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2541 121),Z6720,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨(R u84 Z905 84),Z5268,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1937,(R Z5803 u117 117),Z1937,Z1937⟩,⟨Z2825,(R (R Z6996 u28 28) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4317 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1087 30),(R Z5381 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2186 u108 108),(R Z6002 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3019 57),(R Z7444 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z544,Z4639,Z544,Z544⟩,⟨(R u30 Z1293 30),Z5506,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2404,(R Z6430 u104 104),Z2404,Z2404⟩,⟨Z3375,(R (R Z7752 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4862,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5719,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2605,Z6784,Z2605,Z2605⟩,Z3611⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3839,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z945 84),Z5289,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z5825,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7051,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4438 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1135 7),(R Z5399 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2228,Z6110,Z2228,Z2228⟩,⟨(R Z3069 u127 127),(R Z7522 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z574,(R Z4711 u117 117),Z574,Z574⟩,⟨(R Z1364 u28 28),(R (R Z5611 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2434,(R Z6534 u28 28),Z2434,Z2434⟩,⟨Z3425,(R Z7780 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z765,(R Z4882 u127 127),Z765,Z765⟩,⟨(R Z1736 u36 36),(R Z5752 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u32 32),Z4887,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1744,(R Z5757 u117 117),Z1744,Z1744⟩,⟨(R Z2663 u99 99),Z6890,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z5301,Z969,Z969⟩,⟨(R u7 Z1992 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7132 u28 28) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4445 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),(R Z5404 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6138,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7561 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R (R Z4771 u32 32) u96 96),Z583,Z583⟩,⟨Z1372,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1372,Z1372⟩,⟨(R Z2450 u127 127),(R (R Z6554 u28 28) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3437,Z7796,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z833,Z5198,Z833,Z833⟩,⟨(R Z1790 u36 36),(R Z5775 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u84 Z2701 84),(R Z6922 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3999 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1012 84),(R Z5326 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u57 Z2086 57),(R Z5856 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2926,Z7225,Z2926,Z2926⟩⟩,⟨⟨(R u78 Z473 78),Z4514,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5435 u32 32) u96 96),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨(R (R Z3232 u61 61) u64 64),Z7604,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4797,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1423,(R (R Z5632 u32 32) u96 96),Z1423,Z1423⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6674 u104 104) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3493,(R Z7849 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z5240 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,(R Z5792 u117 117),Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z6976,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4261 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1049 u29 29),Z5370,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2138,Z5958,Z2138,Z2138⟩,⟨(R u121 Z2956 121),(R Z7289 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,(R Z4587 u127 127),Z519,Z519⟩,⟨(R Z1256 u29 29),Z5479,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u126 Z2380 126),(R Z6374 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,(R Z7728 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4837 u32 32) u96 96) u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5648 u32 32) u96 96) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2560,(R Z6744 u108 108),Z2560,Z2560⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z5276 u127 127),Z910,Z910⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨Z2832,(R Z7016 u99 99),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5388,Z1108,Z1108⟩,⟨Z2193,Z6022,Z2193,Z2193⟩,⟨(R u57 Z3030 57),(R Z7452 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨Z1316,(R (R Z5600 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2415,Z6450,Z2415,Z2415⟩,⟨Z3384,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R Z4867 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1674 1),Z5738,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2612,Z6795,Z2612,Z2612⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z797 78),Z4892,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1751 100),Z5761,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2667,(R Z6894 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R Z268 u14 14),Z3866,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1000 84),(R Z5306 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2018 71),Z5838,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z7155 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4450 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5409,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6162,Z2245,Z2245⟩,⟨Z3119,(R Z7578 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z593,Z4777,Z593,Z593⟩,⟨Z1376,(R (R Z5620 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2454,(R Z6574 u99 99),Z2454,Z2454⟩,⟨Z3445,(R Z7820 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3737,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),Z5206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108),(R Z5779 u117 117),(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u99 99) 100) u104 104) u108 108)⟩,⟨(R u84 Z2705 84),Z6929,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z310 7),Z4023,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1016 84),(R (R Z5344 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2099 57),(R Z5861 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2930 u104 104),(R Z7249 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u78 Z479 78),Z4531,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z5439 u32 32) u96 96) u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6322 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3301 126),(R Z7629 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4811,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1430,(R (R Z5636 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2507,(R Z6694 u108 108),Z2507,Z2507⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R (R Z5244 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1921 u69 69) u117 117),Z5796,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 Z2809 126),Z6980,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4282,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5374,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5974,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7337,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z526,Z4614,Z526,Z526⟩,⟨(R u121 Z1271 121),(R Z5495 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,(R Z7740 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4853,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1553,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1553,Z1553⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6754 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3569⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R Z5281 u117 117),Z935,Z935⟩,⟨(R Z1971 u104 104),(R Z5815 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2839,Z7024,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4429 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1123 u94 94),Z5392,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2202,Z6050,Z2202,Z2202⟩,⟨(R u57 Z3034 57),(R Z7481 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z557,Z4666,Z557,Z557⟩,⟨(R Z1339 u94 94),(R (R (R Z5604 u32 32) u96 96) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2423,Z6498,Z2423,Z2423⟩,⟨Z3390,(R (R Z7763 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z4871,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5744,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R (R Z6844 u28 28) u108 108),Z2623,Z2623⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z4897 u127 127),Z811,Z811⟩,⟨Z1755,Z5766,Z1755,Z1755⟩,⟨(R (R Z2689 u20 20) u36 36),Z6898,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z287 78),Z3881,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1004 84),Z5310,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2038,(R Z5846 u127 127),Z2038,Z2038⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7192 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4458 u32 32) u96 96),Z455,Z455⟩,⟨(R u71 Z1167 71),(R Z5413 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2252,Z6182,Z2252,Z2252⟩,⟨(R u126 Z3200 126),(R Z7591 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4783 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1387,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1387,Z1387⟩,⟨Z2472,(R Z6630 u99 99),Z2472,Z2472⟩,⟨Z3469,(R Z7830 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z5213,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5783 u117 117),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2709 100),(R Z6955 u108 108),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4202 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1020 84),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2119 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z7256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4551 u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1220 84),Z5462,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2332,Z6338,Z2332,Z2332⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4829 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1440 84),(R (R Z5640 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2524 57),Z6713,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),Z5260,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1925,Z5800,Z1925,Z1925⟩,⟨(R u126 Z2816 126),Z6990,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4302,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z5378 u117 117),Z1079,Z1079⟩,⟨Z2171,(R Z5990 u28 28),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7392 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z540,Z4623,Z540,Z540⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5502 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6418,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3359,(R Z7745 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),(R Z4858 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1577 u29 29) u32 32),Z5715,(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6762,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3833,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),Z5285,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1975,Z5820,Z1975,Z1975⟩,⟨Z2850,(R Z7043 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4434 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),(R Z5396 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,(R Z6082 u104 104),Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R Z7491 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4686,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1353,(R (R Z5608 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2429,(R Z6518 u108 108),Z2429,Z2429⟩,⟨Z3420,(R Z7768 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z749 71),(R Z4875 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5749 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2634,(R Z6867 u99 99),Z2634,Z2634⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4902 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z5771,Z1763,Z1763⟩,⟨Z2697,Z6905,Z2697,Z2697⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R u84 Z1008 84),Z5318,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2053 u36 36),(R Z5852 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2911,(R Z7205 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4463 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u71 Z1174 71),(R Z5417 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,Z6226,Z2261,Z2261⟩,⟨(R u126 Z3205 126),(R Z7595 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4792,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1391,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1391,Z1391⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6646 u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3475,(R Z7839 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R (R Z5236 u32 32) u96 96),Z873,Z873⟩,⟨Z1893,(R Z5787 u127 127),Z1893,Z1893⟩,⟨Z2731,Z6968,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1027,Z5365,Z1027,Z1027⟩,⟨(R u121 Z2126 121),(R Z5869 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R (R Z7274 u99 99) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,(R Z4575 u117 117),Z503,Z503⟩,⟨(R Z1232 u96 96),(R Z5472 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2345 u125 125),Z6358,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3323,Z7675,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4833 u32 32) u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1487 93),(R (R Z5644 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2542 121),Z6725,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),Z5270,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5804,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2826,(R (R Z6997 u28 28) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4318 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z5382,Z1088,Z1088⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R u57 Z3020 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,Z4642,Z545,Z545⟩,⟨(R u30 Z1294 30),(R Z5507 u127 127),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2406,(R Z6434 u108 108),Z2406,Z2406⟩,⟨Z3376,(R (R Z7753 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4863,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5721 u117 117),Z1659,Z1659⟩,⟨Z2607,(R Z6788 u104 104),Z2607,Z2607⟩,Z3613⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3840,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z947 84),Z5290,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7072 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4439 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5400,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨Z3071,(R (R Z7526 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z575,Z4722,Z575,Z575⟩,⟨(R Z1365 u28 28),(R (R Z5612 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2438,(R Z6538 u28 28),Z2438,Z2438⟩,⟨Z3427,(R Z7781 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z776,Z4883,Z776,Z776⟩,⟨(R u100 Z1739 100),Z5753,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2657,Z6886,Z2657,Z2657⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41597 ok41597)
