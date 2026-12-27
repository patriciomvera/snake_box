import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870486713761803) (lf 7674728330355460833316) (lf 90117)) (node (lf 11476967587) (lf 1080947480969642008) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8486511179185817124916) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 7969876220142187741192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 92919001391241) (lf 102263037575179) (lf 8191246185913173721150) (lf 92919001391241)) (node (lf 128104447385737) (lf 1008892086894460956) (lf 128104447385737) (lf 128104447385737)) (node (lf 1744981) (lf 1008911876358930496) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 909804095509102604) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 981902372551442443) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8265096200508301541416) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 1008922871475208276) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 8560172037099036901396) (lf 3522875) (lf 3522875))) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 8855419034664868462636) (lf 1597507) (lf 1597507)) (node (lf 13134550210374361710628) (lf 8191020976244990836744) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342703) (lf 909811792090497050) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1204359) (lf 92365687947271) (lf 8560145025396877279270) (lf 1204359)) (node (lf 99517145063557) (lf 6641602571436743295004) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 1008908577555415098) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 8781623031379431981064) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 80999653353768227677749252) (lf 1080969471201902599) (lf 8560226106682844512324) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8486276985408123666472) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 1080976068271767624) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 8191120057635816423436) (lf 3162391) (lf 3162391))) (node (node (lf 83417800140907063963435012) (lf 123154362826848) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 319511) (lf 8486511172588747358248) (lf 319511) (lf 319511)) (node (lf 1843413) (lf 8486511197877514797142) (lf 1843413) (lf 1843413)) (node (lf 3342667) (lf 972859988789952534) (lf 3342667) (lf 3342667))) (node (node (lf 120409073901723) (lf 8043618169236979400728) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 8264979113515059462196) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 6125012661583527231496) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441023) (lf 7969849208440028119066) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 981879282806915083) (lf 8191327237512327004198) (lf 2483134469)) (node (lf 1035920284480454790) (lf 8043618171436002656284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449731143) (lf 918839882200711232) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8559955859918876213260) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 9060515912) (lf 8560226109981379395658) (lf 647199)) (node (lf 7449468971) (lf 7822257249148155150376) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 119855223881800) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277089) (lf 8191264172823892541452) (lf 3277089) (lf 3277089))) (node (node (lf 7822230220957885309074) (lf 126452293746699) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414164371814629402) (lf 8855247897879028072492) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 1035947769519194202) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424599) (lf 7010555464011580047382) (lf 3424599) (lf 3424599))) (node (node (lf 10537312397) (lf 981868287690866712) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821732469624815622) (lf 1008905279020531764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 7231862342004387381256) (lf 57731273498665) (lf 57731273498665)) (node (lf 83571943997464) (lf 999895880608120864) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 319495) (lf 1008905281637974068) (lf 8191210149419573297200) (lf 319495)) (node (lf 57727649128485) (lf 85770363273244) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429430988) (lf 8265096213702441074752) (lf 131956429430988) (lf 131956429430988)) (node (lf 16510681304) (lf 6493947545257412608012) (lf 16510681304) (lf 16510681304))) (node (node (lf 5435957257) (lf 1080976069815566412) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607913) (lf 954855485617012776) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348809) (lf 1008918473428697164) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 738671705165398036) (lf 3244337) (lf 3244337))) (node (node (lf 18143619768341) (lf 6862945483724127797272) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 123710025179345) (lf 6051162634893771505672) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 954846692342661144) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 954862083760619572) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040681643) (lf 7674611221371986198536) (lf 16040681643) (lf 16040681643)) (node (lf 1035911484024225803) (lf 1044949469739221024) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 155659) (lf 1035913683047514123) (lf 8560181053094384680996) (lf 155659)) (node (lf 12013854883) (lf 6641584557038233780252) (lf 12013854883) (lf 12013854883)) (node (lf 12175256455500754599946) (lf 1080962874132430900) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 7674737322161552801800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 756688309476966532) (lf 954868683179196480) (lf 8560226103384309628990) (lf 756688309476966532)) (node (lf 8560081976655523119240) (lf 8855473069064303984668) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12544182333624451366932) (lf 1035933474257403968) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 6125057699778824273932) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 954855488435683368) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1035944469373681748) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227973) (lf 8560181044298291658772) (lf 3227973) (lf 3227973))) (node (node (lf 84122707067016) (lf 7084360455804573614104) (lf 84122707067016) (lf 84122707067016)) (node (lf 13356277955) (lf 1008900882987483180) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 6051207670890045292552) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391859) (lf 6125057707475405668378) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 1035920282600914984) (lf 7674728331454972461094) (lf 1335435)) (node (lf 774711505958748292) (lf 8486276978811053899804) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724033677) (lf 954865384040333370) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957360) (lf 666609712812425228) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 112711552868493) (lf 105562176995392) (lf 8560289157077627813956) (lf 112711552868493)) (node (lf 97318390243469) (lf 7527082322370501181480) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 1035944469373550664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195163) (lf 7453340366678639755276) (lf 3195163) (lf 3195163))) (node (node (lf 99516339626131) (lf 1080987064931844192) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544167936022) (lf 1080956277062664232) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1745053) (lf 1080981565830103126) (lf 1745053) (lf 1745053)) (node (lf 3211601) (lf 7010501420816051503126) (lf 3211601) (lf 3211601))) (node (node (lf 8043618172539877081226) (lf 7527136356769936703512) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 7822284277342989189172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 8559982879317617229832) (lf 127008828350631) (lf 127008828350631)) (node (lf 702645113813434392) (lf 8191291202118238208026) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 10000343173) (lf 837768490630152203) (lf 7674701312056231444522) (lf 10000343173)) (node (lf 26940786663461) (lf 7896071240443822080028) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192783) (lf 1008911876090298432) (lf 62128917192783) (lf 62128917192783)) (node (lf 135255098540210) (lf 6051207673089068548108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187975) (lf 131950455947336) (lf 8560289163674697580624) (lf 1187975)) (node (lf 1450033) (lf 8855274917277769089064) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 123153758814280) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162407) (lf 8781650055176219508748) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 6346382606463792283672) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 7896071249239915102252) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373598) (lf 123153758847072) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391835) (lf 7969849206241004863510) (lf 3391835) (lf 3391835))) (node (node (lf 2214846487) (lf 1080947480969412632) (lf 2214846487) (lf 2214846487)) (node (lf 117661100425350) (lf 98964502806580) (lf 117661100425350) (lf 117661100425350)) (node (lf 57731139051561) (lf 8191093033839028895752) (lf 57731139051561) (lf 57731139051561)) (node (lf 954846689523597323) (lf 936853181466918944) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 1368199) (lf 98965107228724) (lf 7969876242132420296752) (lf 1368199)) (node (lf 3288670217) (lf 8855392004271011168284) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 954868682575216704) (lf 1728595) (lf 1728595)) (node (lf 1900760) (lf 7453178237092054122508) (lf 1900760) (lf 1900760))) (node (node (lf 9731940489) (lf 963886877550231636) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863656) (lf 92365688209448) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287332377) (lf 8855473095452583051340) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391797) (lf 891794094777696276) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233367) (lf 7822176175558769311768) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935583390) (lf 918828890439909420) (lf 105565935583390) (lf 105565935583390)) (node (lf 6913040483) (lf 7453115184498247565320) (lf 6913040483) (lf 6913040483)) (node (lf 3359079) (lf 8191291199919214952470) (lf 3359079) (lf 3359079))) (node (node (lf 53328528777233) (lf 8486466127796380549144) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120437257) (lf 8043744285419708792884) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973564586) (lf 7969786148149640167432) (lf 15973564586) (lf 15973564586)) (node (lf 83572212875288) (lf 7010510435711887654948) (lf 83572212875288) (lf 83572212875288))))) (node (node (node (node (lf 548883) (lf 837761893560287243) (lf 7969786164642314584102) (lf 548883)) (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 1080962875072053300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856913489) (lf 8781541966586139164680) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221195) (lf 981890277923356679) (lf 7969885260326791331908) (lf 221195)) (node (lf 1400875) (lf 7084324435803647606824) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 1035933475868033088) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 7453232280287582666764) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 117656200593419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162708) (lf 8486466136592473571368) (lf 12148162708) (lf 12148162708)) (node (lf 122610245066907) (lf 1035944470984310868) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260743) (lf 8560226080294565445652) (lf 3260743) (lf 3260743))) (node (node (lf 118757524668552) (lf 7896017195049270280216) (lf 118757524668552) (lf 118757524668552)) (node (lf 13624729795) (lf 8855473077860397006892) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 7305586267904576503816) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 7674611231267590848538) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 92368037462056) (lf 7674737338654227218470) (lf 1597603)) (node (lf 1368103) (lf 7822230220953321111580) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8855419042361449857082) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 6493920523659648335884) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 112159246352456) (lf 8191291226307494019142) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 8264952085320225423400) (lf 95119165653132) (lf 95119165653132)) (node (lf 103367511432038389123694614) (lf 1008923970718318664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3375389) (lf 7969876222341210996748) (lf 3375389) (lf 3375389))) (node (node (lf 99516071190661) (lf 126452897726564) (lf 99516071190661) (lf 99516071190661)) (node (lf 532521) (lf 810742495758942252) (lf 532521) (lf 532521)) (node (lf 53332690034775) (lf 1080981566769725526) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375445) (lf 7010510428015306260502) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 8265006119719660945432) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 864790091213045812) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805189808295) (lf 882780298318970888) (lf 135805189808295) (lf 135805189808295)) (node (lf 756688302966505483) (lf 855775192826560544) (lf 756688302966505483) (lf 756688302966505483)))) (node (node (node (lf 11074117765) (lf 98965375221812) (lf 7969876238833885413418) (lf 11074117765)) (node (lf 3288670247) (lf 918820090991411228) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192777) (lf 105561572573248) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040503) (lf 7453160222693544607756) (lf 1040503) (lf 1040503))) (node (node (lf 86871083401350) (lf 954875276826345483) (lf 86871083401350) (lf 86871083401350)) (node (lf 91882494649641645491159056) (lf 7896071247040891846696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571222) (lf 126452293746760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309863) (lf 7674521155976508391444) (lf 3309863) (lf 3309863))) (node (node (lf 118207768879251) (lf 8043483061248158040088) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155389082) (lf 918828887084433452) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018385) (lf 1080990361923141732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539291) (lf 7305793441184017317910) (lf 3539291) (lf 3539291))) (node (node (lf 6375596059) (lf 918817893578801176) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 8265060178308352278580) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960214593576) (lf 7231871349203642138632) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 981868287690473483) (lf 936856480001851424) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 79790579942186610048679940) (lf 918836583665713163) (lf 8560289146082511536176) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 8486466129995403804700) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107619411) (lf 8486466149786613104704) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 8559982881516640485388) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940553) (lf 116557293060180) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 7822338313941447966760) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 963886875201421396) (lf 14564384981) (lf 14564384981)) (node (lf 3178809) (lf 8560036929110215540756) (lf 3178809) (lf 3178809))) (node (node (lf 18143619751945) (lf 756688306993168408) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592305) (lf 8855392013067104190508) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363)) (node (lf 3506535) (lf 8560289131788860375062) (lf 3506535) (lf 3506535))) (node (node (lf 87046200935750735069642768) (lf 981868288362102808) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333810761) (lf 8855401024664405458996) (lf 57730333810761) (lf 57730333810761)) (node (lf 925773) (lf 7305766411889671651336) (lf 925773) (lf 925773)) (node (lf 864776894657298443) (lf 7969741127546529169444) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1138821) (lf 954855489039663144) (lf 7305766428382346068006) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 756690506016423964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 8191291192222633558024) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269899) (lf 105562176782400) (lf 7674755369545411149892) (lf 1269899)) (node (lf 12550774955) (lf 7895981175048344272936) (lf 12550774955) (lf 12550774955)) (node (lf 119311307415701) (lf 981896874993221704) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 8560036924712169029644) (lf 3293455) (lf 3293455))) (node (node (lf 46731190542357) (lf 1035947767908483083) (lf 46731190542357) (lf 46731190542357)) (node (lf 417831) (lf 981877084455125032) (lf 417831) (lf 417831)) (node (lf 1843419) (lf 8486484176279750525014) (lf 1843419) (lf 1843419)) (node (lf 3457353) (lf 855766396733489174) (lf 3457353) (lf 3457353))) (node (node (lf 85232590831888008332066826) (lf 8855247886883911794712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 837768491569725492) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 8559964864919107715080) (lf 128108608643239) (lf 128108608643239)) (node (lf 3416479) (lf 8560081968405024210970) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 94567060275244) (lf 8191264187117543702566) (lf 1409359877)) (node (lf 6912598055) (lf 8855247889082935050268) (lf 6912598055) (lf 6912598055)) (node (lf 5302214727) (lf 1008908579568877626) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 119852807815179) (lf 8781623065464292442182) (lf 385041)) (node (lf 4228259887) (lf 810740300359565352) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881943) (lf 117656200593480) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522845) (lf 7674737324360576057356) (lf 3522845) (lf 3522845))) (node (node (lf 117110136348821) (lf 9060728932) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271601672216) (lf 8043591158634331406380) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 53332690001951) (lf 1008926171754922074) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490133) (lf 7969741119849947774998) (lf 3490133) (lf 3490133))) (node (node (lf 1279038238836817932) (lf 864774699795087384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630151028807) (lf 918833285130944564) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 999873890375434248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 810731504870522904) (lf 1044926379994693664) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 13221798021) (lf 963869285364187188) (lf 7231979457584931782704) (lf 13221798021)) (node (lf 7046766631) (lf 1008892084880998428) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461298454544) (lf 918839883811356736) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023655) (lf 693631310576697356) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 1008918473160097803) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 8486367057400671240232) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 7231817312605183361044) (lf 3260715) (lf 3260715))) (node (node (lf 963853893275631750) (lf 8855139800492854706200) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592315) (lf 1080958476085690412) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315920) (lf 5460866824533992112136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375457) (lf 8560172038198548529174) (lf 3375457) (lf 3375457))) (node (node (lf 12819095707) (lf 8265096191712208519192) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 918833288486420532) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145129) (lf 8191102041038283653128) (lf 16175145129) (lf 16175145129)) (node (lf 1008889885857349643) (lf 936857579513495584) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 79791760605869320014209030) (lf 981886982677020730) (lf 8191237178713918963774) (lf 79791760605869320014209030)) (node (lf 128104984289447) (lf 981870489130188828) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430134419) (lf 981890278594658368) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 765688905285763084) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 1080980467862077524) (lf 1543675923) (lf 1543675923)) (node (lf 417811) (lf 918826689671823400) (lf 417811) (lf 417811)) (node (lf 14564368537) (lf 8265123246295321624660) (lf 14564368537) (lf 14564368537)) (node (lf 3359035) (lf 7305793440084505690132) (lf 3359035) (lf 3359035))) (node (node (lf 2214797321) (lf 6641602569237720039448) (lf 2214797321) (lf 2214797321)) (node (lf 12953567408) (lf 8486466138791496826924) (lf 12953567408) (lf 12953567408)) (node (lf 6778806309) (lf 7231790284410349322248) (lf 6778806309) (lf 6778806309)) (node (lf 3244399) (lf 765696601867157530) (lf 3244399) (lf 3244399))) (node (node (lf 2885984291) (lf 1008889886126374936) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877828) (lf 8486484157588052852788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 630829) (lf 8560145008904202862600) (lf 630829) (lf 630829)) (node (lf 954848891969896476) (lf 7305766427282834440228) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637963) (lf 7969876235535350530084) (lf 155653)) (node (lf 12013838499) (lf 83571340247064) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8855446060660679245876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291503) (lf 8191237149027105013768) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6198790635083801870468) (lf 102263910547514) (lf 8560181067388035842110) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 1035913683048103964) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933972254741) (lf 8486511185782886891584) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 936825693675978764) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 1008923973335646294) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 954855486690852904) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 8486511196778003169364) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 8043555118842196099096) (lf 119307280507029) (lf 119307280507029)) (node (lf 4765294659) (lf 981879285223211052) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 936833390257373210) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335431) (lf 92368037249064) (lf 8781505954281794551846) (lf 1335431)) (node (lf 99517413499013) (lf 7527046286976412385308) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027432139) (lf 1080966172667084858) (lf 14027432139) (lf 14027432139)) (node (lf 132507191877809) (lf 8560289124092278980616) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000833945388945089052676) (lf 1080969472745799744) (lf 8191327254005001420868) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8855211866882985787432) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 112158642372680) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227927) (lf 7674638245168773726220) (lf 3227927) (lf 3227927))) (node (node (lf 86321931657363) (lf 123152013983755) (lf 86321931657363) (lf 86321931657363)) (node (lf 974887) (lf 8855446054063609479208) (lf 974887) (lf 974887)) (node (lf 1843405) (lf 8855446079352376918102) (lf 1843405) (lf 1843405)) (node (lf 3440973) (lf 999881586956828694) (lf 3440973) (lf 3440973))) (node (node (lf 6862900449933387776138) (lf 8264979098121896673304) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 837768493448773684) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 7231817306008113594376) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473791) (lf 7674728324857902694426) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 1008900880973791243) (lf 8560262118987189125158) (lf 4630618117)) (node (lf 126455112851590) (lf 837755301054070812) (lf 126455112851590) (lf 126455112851590)) (node (lf 7449862223) (lf 954868679756546112) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 9328951368) (lf 8191327260602071187536) (lf 647215)) (node (lf 4228243495) (lf 8043618178033072422952) (lf 4228243495) (lf 4228243495)) (node (lf 118211661586583) (lf 123152013983816) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293473) (lf 8781559983183671934988) (lf 3293473) (lf 3293473))) (node (node (lf 7822230218758660702340) (lf 131950456062064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371814563866) (lf 810742499382820908) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099679) (lf 1080983765792981082) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473751) (lf 8560081966206000955414) (lf 3473751) (lf 3473751))) (node (node (lf 86321998758028) (lf 1008889885857742872) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 98962757976116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 7305649318299359805448) (lf 62129454243913) (lf 62129454243913)) (node (lf 918817895927611416) (lf 1044931877552914464) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 581639) (lf 98962757812235) (lf 8560145030894435418160) (lf 581639)) (node (lf 2751766537) (lf 8486421093999130017820) (lf 2751766537) (lf 2751766537)) (node (lf 123159329734800) (lf 954868680830386240) (lf 123159329734800) (lf 123159329734800)) (node (lf 2015464) (lf 7010456379322219577356) (lf 2015464) (lf 2015464))) (node (node (lf 3288604689) (lf 1080976068271767563) (lf 3288604689) (lf 3288604689)) (node (lf 132503030800529) (lf 963862685005971496) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348761) (lf 8855446073854818779212) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260721) (lf 747678904554356756) (lf 3260721) (lf 3260721))) (node (node (lf 1677910037) (lf 7084306412609045069848) (lf 1677910037) (lf 1677910037)) (node (lf 106115691405471) (lf 918828888695078956) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272273) (lf 6124949611188743929864) (lf 15101272273) (lf 15101272273)) (node (lf 3539297) (lf 8560181045397803286550) (lf 3539297) (lf 3539297))) (node (node (lf 53328528793625) (lf 8043744270026546003992) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729259986953) (lf 8486457135990288580660) (lf 57729259986953) (lf 57729259986953)) (node (lf 15235375275) (lf 7231916385199915925512) (lf 15235375275) (lf 15235375275)) (node (lf 1080947482513244184) (lf 999917870841004064) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 286731) (lf 85770362912779) (lf 8191291207615796346916) (lf 286731)) (node (lf 15235080355) (lf 7084306414808068325404) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 98964503035956) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 7969885227341442498568) (lf 16175194343) (lf 16175194343))) (node (node (lf 756688309946753158) (lf 954868679756480523) (lf 8191327250706466537534) (lf 756688309946753158)) (node (lf 1044928033423917192) (lf 1035913684658733084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1531270608053633044) (lf 1080969471202197568) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 7231862344203410636812) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 1035945568885194763) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 8043744278822639026216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 1080980466318475348) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162439) (lf 7674755343157132083220) (lf 3162439) (lf 3162439))) (node (node (lf 972861642219094152) (lf 810731500642664472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624713411) (lf 1035922479141126188) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 7969741122048971030554) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 1080956278606266408) (lf 7969876236634862157862) (lf 1597579)) (node (lf 810740302977712260) (lf 7084360458003596869660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027432077) (lf 8265105217603160948794) (lf 14027432077) (lf 14027432077)) (node (lf 132507124760752) (lf 6051198665889813790732) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 95118293049477) (lf 105561572507659) (lf 7674755370644922777670) (lf 95118293049477)) (node (lf 792728653582860428) (lf 7822230227550390878248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 1080980466318344264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 7969849200743446724620) (lf 3244315) (lf 3244315))) (node (node (lf 117110136283283) (lf 1080987063388209163) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 92367433269288) (lf 532533) (lf 532533)) (node (lf 1679517) (lf 117656200708182) (lf 1679517) (lf 1679517)) (node (lf 3244369) (lf 7231862349700968775702) (lf 3244369) (lf 3244369))) (node (node (lf 1286173) (lf 7822284261949826400280) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 7896071253637961613364) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805726941383) (lf 738665108095631368) (lf 135805726941383) (lf 135805726941383)) (node (lf 702645106632753163) (lf 8560226083593100328986) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 11074084997) (lf 864790088797028363) (lf 8191210146121038413866) (lf 11074084997)) (node (lf 2751782949) (lf 8265006121918684200988) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395977) (lf 105559827742784) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 6272568601973985820684) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 9060728904) (lf 8781650092559614853200) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 837761898123837480) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804116066455) (lf 126450683117640) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211559) (lf 675621310113693716) (lf 3211559) (lf 3211559))) (node (node (lf 5838675991) (lf 6641530511643681980440) (lf 5838675991) (lf 5838675991)) (node (lf 105015911211163) (lf 8043645201829859950636) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269340830) (lf 8855473106447699329120) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440987) (lf 8191210135125922136086) (lf 3440987) (lf 3440987))) (node (node (lf 4228128799) (lf 83571340017688) (lf 4228128799) (lf 4228128799)) (node (lf 126457193447558) (lf 7822338320538517733428) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129453998121) (lf 8560027915313891016712) (lf 62129453998121) (lf 62129453998121)) (node (lf 963853892201398296) (lf 972881979022753824) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 1630343) (lf 98964502642699) (lf 7674737344151785357360) (lf 1630343)) (node (lf 7046832169) (lf 954848891365916700) (lf 7046832169) (lf 7046832169)) (node (lf 5839167571) (lf 8043744292016778559552) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 7674539165976971395084) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 963886874261880843) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 1035920280117641256) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972287513) (lf 1080976069211586636) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473717) (lf 972858889278324756) (lf 3473717) (lf 3473717))) (node (node (lf 1677910025) (lf 7895963151853741735960) (lf 1677910025) (lf 1677910025)) (node (lf 12886466718) (lf 7896161321232462676012) (lf 12886466718) (lf 12886466718)) (node (lf 6913024067) (lf 7674476113383164837896) (lf 6913024067) (lf 6913024067)) (node (lf 3408231) (lf 8560226081394077073430) (lf 3408231) (lf 3408231))) (node (node (lf 53330676293661) (lf 8855401009271242670104) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 8265105214304626065460) (lf 57730333745221) (lf 57730333745221)) (node (lf 15168258218) (lf 8560081958509419560968) (lf 15168258218) (lf 15168258218)) (node (lf 810733703893778460) (lf 7231871364596804927524) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 548899) (lf 864783496492089384) (lf 8191147093527231856678) (lf 548899)) (node (lf 55528357437477) (lf 7895963154052764991516) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 864793387868880954) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 7674755336560062316552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352267) (lf 981890277923356683) (lf 8191246189211708604484) (lf 352267)) (node (lf 90067113590792198824411146) (lf 774711499716657192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916741) (lf 1080969472141819968) (lf 14295916741) (lf 14295916741)) (node (lf 3211535) (lf 7674593209172499939340) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 1008926169741606923) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 8855401018067335692328) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245001371) (lf 1080980467258097748) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293511) (lf 8560262109091584475156) (lf 3293511) (lf 3293511))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1035922480751755308) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118569510) (lf 7674521149379438624776) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3449251) (lf 8191120065332397817882) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 92367432777739) (lf 7969885243834116915238) (lf 7158066364012550996100)) (node (lf 3154452519) (lf 7896017197248293535772) (lf 3154452519) (lf 3154452519)) (node (lf 5436465223) (lf 1008908577824047162) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7010429357724455305228) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 116557292929096) (lf 8560226107782356140102) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 810740298614734888) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441748167) (lf 117654455763016) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391773) (lf 8191237151226128269324) (lf 3391773) (lf 3391773))) (node (node (lf 117108257235077) (lf 126450683117579) (lf 117108257235077) (lf 117108257235077)) (node (lf 532505) (lf 7527082324569524437036) (lf 532505) (lf 532505)) (node (lf 69825498701915) (lf 1008926170010091610) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391829) (lf 7231871356900223533078) (lf 3391829) (lf 3391829))) (node (node (lf 18143888187405) (lf 864774698050256920) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 8486367063997741006900) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394310) (lf 891787497707929608) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 756688309610414104) (lf 882796790993436704) (lf 756688309610414104) (lf 756688309610414104)))) (node (node (node (lf 13221601413) (lf 918833285130780683) (lf 7674737340853250474026) (lf 13221601413)) (node (lf 26940786663433) (lf 954848888547246108) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750363153) (lf 7822338327135587500096) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798679) (lf 7674521151578461880332) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 963882479503720524) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645356941328) (lf 8043645199630836695080) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9076770979996205891734) (lf 131949851967560) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326247) (lf 6051225691885624573972) (lf 3326247) (lf 3326247))) (node (node (lf 118208171548823) (lf 8264843990133075312664) (lf 118208171548823) (lf 118208171548823)) (node (lf 102816283967642) (lf 954857684640268332) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018337) (lf 126452293746788) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277151) (lf 7453367393773962166294) (lf 3277151) (lf 3277151))) (node (node (lf 6375596055) (lf 8486421091800106762264) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 918833286741590068) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145191) (lf 7305658325498614562824) (lf 16175145191) (lf 16175145191)) (node (lf 981868290979348504) (lf 972885277557686304) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 79791760533807327459983364) (lf 954865381221548043) (lf 7305793463174249873470) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 8855401011470265925660) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 8855401031261475225664) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 8781343810401557757964) (lf 3162371) (lf 3162371))) (node (node (lf 14027202705) (lf 116554944118795) (lf 14027202705) (lf 14027202705)) (node (lf 434227) (lf 7896125290236420390952) (lf 434227) (lf 434227)) (node (lf 15101272279) (lf 8486466160781729382484) (lf 15101272279) (lf 15101272279)) (node (lf 3211577) (lf 7010528441314304147476) (lf 3211577) (lf 3211577))) (node (node (lf 2214797333) (lf 8486258962213521129496) (lf 2214797333) (lf 2214797333)) (node (lf 4362592289) (lf 954857687458938924) (lf 4362592289) (lf 4362592289)) (node (lf 15504007331) (lf 5682263782215928414216) (lf 15504007331) (lf 15504007331)) (node (lf 3228009) (lf 8781650060673777647638) (lf 3228009) (lf 3228009))) (node (node (lf 87046201075363972919787536) (lf 8486484142194890063896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933703852041) (lf 963869284760207412) (lf 48933703852041) (lf 48933703852041)) (node (lf 925741) (lf 7674701293364533772296) (lf 925741) (lf 925741)) (node (lf 85770967253020) (lf 8191102056431446442020) (lf 85770967253020) (lf 85770967253020))))) (node (node (node (node (lf 1204357) (lf 963862688294420520) (lf 7453340380972290916390) (lf 1204357)) (node (lf 99517145063587) (lf 8486258964412544385052) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436448837) (lf 864793389747929146) (lf 5436448837) (lf 5436448837)) (node (lf 62129454063665) (lf 8560226073697495678984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400971) (lf 105559827677195) (lf 8560199085085080240196) (lf 1400971)) (node (lf 12550758563) (lf 8043555127638289121320) (lf 12550758563) (lf 12550758563)) (node (lf 14295802005) (lf 1008918473160097864) (lf 14295802005) (lf 14295802005)) (node (lf 3326223) (lf 7010528436916257636364) (lf 3326223) (lf 3326223))) (node (node (lf 46732801155093) (lf 1080983764853276683) (lf 46732801155093) (lf 46732801155093)) (node (lf 417815) (lf 8855419032465845207080) (lf 417815) (lf 417815)) (node (lf 1794261) (lf 8855419057754612645974) (lf 1794261) (lf 1794261)) (node (lf 3162443) (lf 882787994900365334) (lf 3162443) (lf 3162443))) (node (node (lf 85232590957989897410068490) (lf 810731504266543128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 7527109350565335220276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 8781325793804024987656) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359103) (lf 7231979445490303877146) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 918828887084204043) (lf 7969930279830390702118) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 810733703289798684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 102263037919290) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 7674512144379207122956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647185) (lf 123151745351687) (lf 8560289158177139441734) (lf 647185)) (node (lf 7449485359) (lf 7084387486198430908456) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415303) (lf 1008926169741606984) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178785) (lf 8191246158425383026700) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283269) (lf 8456536075) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 8264952087519248678956) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 1035947767908565082) (lf 69825498701903) (lf 69825498701903)) (node (lf 3539285) (lf 8191102048734865047574) (lf 3539285) (lf 3539285))) (node (node (lf 86322065875085) (lf 918817891968155672) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 954862082686779444) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 1044909887320227848) (lf 1908841) (lf 1908841)) (node (lf 837753102903230488) (lf 855777391849848864) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 1105927) (lf 963869282075574283) (lf 7305766433879904206896) (lf 1105927)) (node (lf 57727112241161) (lf 85768618442780) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353741) (lf 8855355995265201438784) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023639) (lf 6051225687487578062860) (lf 2023639) (lf 2023639))) (node (node (lf 5435957261) (lf 112159246549068) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 8855301938875533361192) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 963882477154910284) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309867) (lf 7305604288900155785236) (lf 3309867) (lf 3309867))) (node (node (lf 963857191877664902) (lf 702645113209454616) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823350956091) (lf 94566456295468) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315872) (lf 5534653800828964536328) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408225) (lf 8781532967083465801750) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 954846690597830680) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 7896161325630509187124) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582760) (lf 8560036922513145774088) (lf 131957033582760) (lf 131957033582760)) (node (lf 1008889888743620632) (lf 972886377069330464) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 84122371432581) (lf 1008908580441292858) (lf 8560172060188781084734) (lf 84122371432581)) (node (lf 128104447402121) (lf 1008892085149630492) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698569923) (lf 8486484164185122619456) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 855760899175350284) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 116557293273172) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8855355982071061905448) (lf 12550840499) (lf 12550840499)) (node (lf 15101272217) (lf 981901273710936148) (lf 15101272217) (lf 15101272217)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803))) (node (node (lf 48930482233353) (lf 7084324427007554584600) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953567408) (lf 8855401020266358947884) (lf 12953567408) (lf 12953567408)) (node (lf 55531981545509) (lf 7305577260705321746440) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260783) (lf 855768595756744730) (lf 3260783) (lf 3260783))) (node (node (lf 2886000675) (lf 8486511163792654336024) (lf 2886000675) (lf 2886000675)) (node (lf 99135164195684672269221896) (lf 8855419039062914973748) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999)) (node (lf 954848888546885643) (lf 7969849213937586257956) (lf 954848888546885643) (lf 954848888546885643)))))) (node (node (node (node (node (lf 286725) (lf 85768618082315) (lf 7969885242734605287460) (lf 286725)) (node (lf 15235063971) (lf 1035911485635477528) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 1008905281033994292) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503521126143398363182) (lf 8560172030501967134728) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 684626317392527492) (lf 105562176553024) (lf 7969930293024530235454) (lf 684626317392527492)) (node (lf 792726454291169416) (lf 1080949679992897564) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1531272257522516036) (lf 8855446067257749012544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 972854491231813644) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 837768498751226002) (lf 8486457129393218813992) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558297154224275482) (lf 8855446078252865290324) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 7969885233938512265236) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507017) (lf 774702705502683160) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 1008900881242652716) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 5682272789415183171592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3482023) (lf 972862187813208090) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 92365687947275) (lf 7305793449980110340134) (lf 1597575)) (node (lf 6641602578041397330052) (lf 7822194192156302082076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 102263037689914) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 5534689831825006821388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81000834017446539126980612) (lf 1080969471201902603) (lf 8560262135479863541828) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 7084360464600666636328) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 963886874261880904) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 8560081960708442816524) (lf 3277079) (lf 3277079))) (node (node (lf 99516071190675) (lf 1035951068658057312) (lf 99516071190675) (lf 99516071190675)) (node (lf 974871) (lf 1008898683964227624) (lf 974871) (lf 974871)) (node (lf 1843357) (lf 1008923972731666518) (lf 1843357) (lf 1843357)) (node (lf 3457357) (lf 1044917583901622294) (lf 3457357) (lf 3457357))) (node (node (lf 8043492070650799079562) (lf 837753102030815256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 864790089333997620) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7674539163777948139528) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506559) (lf 8560172040397571784730) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630814725) (lf 1035922481355735084) (lf 8560289140584953397286) (lf 4630814725)) (node (lf 126455045701766) (lf 864776895194464284) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 963875879145504832) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 5682272791614206427148) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 126452897726536) (lf 8560262142076933308496) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8264979106917989695528) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 1035951066443415624) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326241) (lf 8191291194421656813580) (lf 3326241) (lf 3326241))) (node (node (lf 7822230220957683957892) (lf 131949851967499) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414162721943142426) (lf 864785691287486508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373654) (lf 1035951066443448416) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490135) (lf 7305766419586253045782) (lf 3490135) (lf 3490135))) (node (node (lf 1302559) (lf 83569595187224) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1035926877187407924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273269289) (lf 7453223270889304653832) (lf 57731273269289) (lf 57731273269289)) (node (lf 918817891967762443) (lf 882809985133166624) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 1122439) (lf 1035926879402246196) (lf 7305793455477668479024) (lf 1122439)) (node (lf 7046766629) (lf 954848889621086236) (lf 7046766629) (lf 7046766629)) (node (lf 131955422757008) (lf 8486457142587358347328) (lf 131955422757008) (lf 131955422757008)) (node (lf 2015448) (lf 7231817308207136849932) (lf 2015448) (lf 2015448))) (node (node (lf 5436088337) (lf 112159246762060) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 981877083783888936) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106505241) (lf 1035940071327170636) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309873) (lf 855765297221861396) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768329) (lf 756688305114120216) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935583390) (lf 8486421102795223040044) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958062288) (lf 7231754255613330292744) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391845) (lf 7674755344256643710998) (lf 3391845) (lf 3391845))) (node (node (lf 35736342732825) (lf 8265105198911463276568) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852101) (lf 8855392017465150701620) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973761226) (lf 7305703361494888349704) (lf 15973761226) (lf 15973761226)) (node (lf 83571944439832) (lf 1044953867785797664) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 548875) (lf 774711497837576203) (lf 8560289139485441769508) (lf 548875)) (node (lf 12013887651) (lf 756690504137375772) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 8855473082258443518004) (lf 14698520779) (lf 14698520779)) (node (lf 16108085478) (lf 8191246156226359771144) (lf 16108085478) (lf 16108085478))) (node (node (lf 1138699) (lf 963875882433953856) (lf 8781650082664010203198) (lf 1138699)) (node (lf 1044931881915957384) (lf 1080949680932519964) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1531272257522401300) (lf 105561572802624) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 1080981567373705302) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 8265105207707556298792) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070875) (lf 116556689080404) (lf 14967070875) (lf 14967070875)) (node (lf 3211591) (lf 7969930269934786052116) (lf 3211591) (lf 3211591))) (node (node (lf 118757524684948) (lf 7527082313574408159256) (lf 118757524684948) (lf 118757524684948)) (node (lf 14161584323) (lf 1080958476085919788) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 7010438362724686807048) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473779) (lf 8560036932408750424090) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 1080956277062172683) (lf 8191237165519779430438) (lf 1335443)) (node (lf 810742502000967812) (lf 810733699665920028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758931085) (lf 963872583295090746) (lf 13758931085) (lf 13758931085)) (node (lf 132506722107568) (lf 6124985642184786214924) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 112711552835717) (lf 105562445430848) (lf 8191264204709729747014) (lf 112711552835717)) (node (lf 96768634470564) (lf 7896017203845363302440) (lf 96768634470564) (lf 96768634470564)) (node (lf 103367511405016791359471638) (lf 116556688949320) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 8191210129628363997196) (lf 3277083) (lf 3277083))) (node (node (lf 86321931657349) (lf 123154363039840) (lf 86321931657349) (lf 86321931657349)) (node (lf 434217) (lf 1035920281728499752) (lf 434217) (lf 434217)) (node (lf 1008926177527169180) (lf 8855473100950141190230) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3293521) (lf 8191093041535610290198) (lf 3293521) (lf 3293521))) (node (node (lf 18143888236565) (lf 7896071238244798824472) (lf 18143888236565) (lf 18143888236565)) (node (lf 954875284410613892) (lf 8043645206227906461748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 747672307484590088) (lf 135805726941351) (lf 135805726941351)) (node (lf 702645114081869848) (lf 8781650062872800903194) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 13221568645) (lf 98965106786356) (lf 7305793452179133595690) (lf 13221568645)) (node (lf 22542605918217) (lf 864776897073512476) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 1035933474257174592) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 7010438364923710062604) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 8456306699) (lf 8781650096957661364312) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 864783492264230952) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 131948912345160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227943) (lf 7010438369321756573716) (lf 3227943) (lf 3227943))) (node (node (lf 47830836371475) (lf 702645109585575960) (lf 47830836371475) (lf 47830836371475)) (node (lf 104466155454634) (lf 864785693166534700) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610177982622) (lf 1035951068054077536) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473755) (lf 8560145016600784257046) (lf 3473755) (lf 3473755))) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 6375612447) (lf 6375612447)) (node (lf 126458200121478) (lf 7896125296833490157620) (lf 126458200121478) (lf 126458200121478)) (node (lf 108807456308923179341512744) (lf 6494001586253917896712) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 963853888912556043) (lf 999903577189629984) (lf 963853888912556043) (lf 963853888912556043)))) (node (node (node (lf 1122313) (lf 864793387331960843) (lf 7969885249331675054128) (lf 1122313)) (node (lf 57727649128457) (lf 8043744272225569259548) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 8265105220901695832128) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 7969687071156861091852) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 981901273039798283) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564863632) (lf 1080956277062434856) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332287234073) (lf 8043744303011894837332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522869) (lf 1044916484389994516) (lf 3522869) (lf 3522869))) (node (node (lf 48929945346057) (lf 8043537104443686584344) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819316894) (lf 8043735273822407524396) (lf 12819316894) (lf 12819316894)) (node (lf 6913024035) (lf 7969624018563054534664) (lf 6913024035) (lf 6913024035)) (node (lf 3424615) (lf 8191327228716233981974) (lf 3424615) (lf 3424615))) (node (node (lf 53330676293657) (lf 963853891597418520) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166948361) (lf 963869283015376948) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857051963562) (lf 8781442887394336833544) (lf 130857051963562) (lf 130857051963562)) (node (lf 810733698323546123) (lf 7305658340891777351716) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864783491727163403) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 8043537106642709839900) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 7822284280641524072506) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 8560199052099731406856) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 1008911878707740736) (lf 8560181070686570725444) (lf 614411)) (node (lf 10994466657705893576714) (lf 7527046293573482151976) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564368581) (lf 954875276826345544) (lf 14564368581) (lf 14564368581)) (node (lf 3244303) (lf 7969741114352389636108) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 119853479051271) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148048020) (lf 963862687690440744) (lf 12148048020) (lf 12148048020)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342663) (lf 747680004065984534) (lf 3342663) (lf 3342663))) (node (node (lf 50031738724379) (lf 810731502521712664) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 1080958477025542188) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 7969669054559328321544) (lf 131407277777123) (lf 131407277777123)) (node (lf 3187075) (lf 7674638252865355120666) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 810742494416699403) (lf 8191246172719034187814) (lf 1089541)) (node (lf 6912548903) (lf 810733701544968220) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 8486511182484352008250) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 117656804573256) (lf 8191327255104513048646) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 8486313014205142695976) (lf 3288719403) (lf 3288719403)) (node (lf 119311441748119) (lf 1035945568885194824) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440925) (lf 8560172032700990390284) (lf 3440925) (lf 3440925))) (node (node (lf 117110136316053) (lf 131950455947364) (lf 117110136316053) (lf 117110136316053)) (node (lf 335897) (lf 7822230229749414133804) (lf 335897) (lf 335897)) (node (lf 53332690001999) (lf 8486511200076538052698) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424597) (lf 7305658333195195957270) (lf 3424597) (lf 3424597))) (node (node (lf 1279039888305635348) (lf 8486367048604578218008) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 116561924366468) (lf 8855301945472603127860) (lf 116561924366468) (lf 116561924366468)) (node (lf 8781695141208057757862) (lf 936823494652723208) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 774702707851493400) (lf 891803990382395424) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 11074183301) (lf 954862086109429812) (lf 7969885246033140170794) (lf 11074183301)) (node (lf 57727649128487) (lf 963856087936204828) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553310987325458780586000) (lf 7896125303430559924288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 8191029985643268849676) (lf 974951) (lf 974951))) (node (node (lf 1140957193) (lf 963882476215304203) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766697) (lf 8265006128515753967656) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061472918) (lf 7896161338824648720460) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162411) (lf 6125012668180596998164) (lf 3162411) (lf 3162411))) (node (node (lf 711652314142883974) (lf 702645111464624152) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855786745484361882) (lf 94564711465004) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 131949851967588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 7674728322658879438870) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 8855355973274968883224) (lf 6375858207) (lf 6375858207)) (node (lf 57729259987013) (lf 8486421107193269551156) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 7674593206973476683784) (lf 132506789404841) (lf 132506789404841)) (node (lf 1008889885857349639) (lf 1044942872669356064) (lf 1008889885857349639) (lf 1008889885857349639)))) (node (node (node (lf 79791760605864921497911300) (lf 963872580610506763) (lf 7674728344649111994430) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 8265123215508996046876) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698602707) (lf 963875881829974080) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 738667307118886924) (lf 3187075) (lf 3187075))) (node (node (lf 936845489248239752) (lf 1035944471588290644) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959857203) (lf 8043699242826365239336) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 8855401042256591503444) (lf 14564384921) (lf 14564384921)) (node (lf 3227961) (lf 8560081965106489327636) (lf 3227961) (lf 3227961))) (node (node (lf 1677893641) (lf 8855193843688383250456) (lf 1677893641) (lf 1677893641)) (node (lf 35738356162593) (lf 8043744281021662281772) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 666607513789169672) (lf 1859779) (lf 1859779)) (node (lf 3309929) (lf 738675003700281370) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 8855419023669752184856) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 8265123228703135580212) (lf 57729796874249) (lf 57729796874249)) (node (lf 827469) (lf 7969849198544423469064) (lf 827469) (lf 827469)) (node (lf 85766739034123) (lf 8560036937906308562980) (lf 85766739034123) (lf 85766739034123))))) (node (node (node (node (lf 1335429) (lf 1008898684568207400) (lf 7969849215037097885734) (lf 1335429)) (node (lf 99517413499043) (lf 8855193845887406506012) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 8486367067296275890234) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488242360368) (lf 8191327221019652587528) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1663115) (lf 1035933476472012864) (lf 7969930296323065118788) (lf 1663115)) (node (lf 837764100167843978) (lf 8264916056523206393896) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972894631594852500) (lf 112156897542216) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195157) (lf 7305676342096147333132) (lf 3195157) (lf 3195157))) (node (node (lf 46732801187861) (lf 119855828156506) (lf 46732801187861) (lf 46732801187861)) (node (lf 516135) (lf 981877086199955496) (lf 516135) (lf 516135)) (node (lf 1794253) (lf 981902374967394390) (lf 1794253) (lf 1794253)) (node (lf 3195211) (lf 891795194289324054) (lf 3195211) (lf 3195211))) (node (node (lf 102815008792731) (lf 7084387477402337886232) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 7822257255745224917044) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 693629111553441800) (lf 131407277777095) (lf 131407277777095)) (node (lf 3383707) (lf 7453340374375221149722) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 954857688062918700) (lf 8191291208715307974694) (lf 4630585349)) (node (lf 127004935774371) (lf 7084387479601361141788) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731147) (lf 1035930177333149754) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 123154362794056) (lf 8781650087062056714310) (lf 253963)) (node (lf 3154468903) (lf 837761894499958824) (lf 3154468903) (lf 3154468903)) (node (lf 119311441649815) (lf 119853479051336) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211553) (lf 8781541968785162420236) (lf 3211553) (lf 3211553))) (node (node (lf 6641530511650192507012) (lf 1080990363466727526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 810742497637990444) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1080983764853358682) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359063) (lf 8560036930209727168534) (lf 3359063) (lf 3359063))) (node (node (lf 10537361557) (lf 954846689523990552) (lf 10537361557) (lf 10537361557)) (node (lf 98530627489893313900199942) (lf 963869282075738164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 6125057697579801018376) (lf 62129454243941) (lf 62129454243941)) (node (lf 864774700399067160) (lf 891809487940616224) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 73735) (lf 963869285632622644) (lf 7674701315354766327856) (lf 73735)) (node (lf 3288670245) (lf 1035913683047874588) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 7896161332227578953792) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 112156897542155) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 864783495888109608) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603593) (lf 981896875664425036) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178801) (lf 7969687075554907602964) (lf 3178801) (lf 3178801))) (node (node (lf 963857191810515078) (lf 6346436649659320827928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523358271) (lf 7896125292435443646508) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401054597152) (lf 5682227753418909384712) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440993) (lf 7674737329858134196246) (lf 3440993) (lf 3440993))) (node (node (lf 12819095703) (lf 8486457120597125791768) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 8043735278220454035508) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878283) (lf 8781397851398063046664) (lf 16040878283) (lf 16040878283)) (node (lf 83571944226840) (lf 1044943972181000224) (lf 83571944226840) (lf 83571944226840)))) (node (node (node (lf 92918464454789) (lf 102261292744715) (lf 7674737351848366751806) (lf 92918464454789)) (node (lf 97318121808009) (lf 8486511165991677591580) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698569875) (lf 8855419045659984740416) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 116556688949259) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 7896161319033439420456) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905638552) (lf 8855419056655101018196) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440955) (lf 7969876226739257507860) (lf 3440955) (lf 3440955))) (node (node (lf 5972959257) (lf 774702703623634968) (lf 5972959257) (lf 5972959257)) (node (lf 1581246) (lf 963864886713696300) (lf 1581246) (lf 1581246)) (node (lf 57731139018789) (lf 7674512142180183867400) (lf 57731139018789) (lf 57731139018789)) (node (lf 3285391) (lf 882790193923620890) (lf 3285391) (lf 3285391))) (node (node (lf 6644129827) (lf 8855446045267516456984) (lf 6644129827) (lf 6644129827)) (node (lf 99135754527523827993837576) (lf 981883683269722164) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826572574823) (lf 7453367386077380771848) (lf 69826572574823) (lf 69826572574823)) (node (lf 963856087935844363) (lf 8191210142822503530532) (lf 963856087935844363) (lf 963856087935844363)))))) (node (node (node (node (node (lf 548869) (lf 1035913685262712860) (lf 8191246171619522560036) (lf 548869)) (node (lf 11476983971) (lf 1080947481909264408) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500821782538) (lf 1035926877187637300) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 110621361578709332299202606) (lf 8781532959386884407304) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 756683911430455428) (lf 918839882200645643) (lf 8191291221909447508030) (lf 756683911430455428)) (node (lf 1044931881915957412) (lf 85770363502620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1531272257522515988) (lf 1008911878103760960) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 1044912086343483404) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 117656804687958) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8855392010868080934952) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 1008922873220038740) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178821) (lf 8191246162823429537812) (lf 3178821) (lf 3178821))) (node (node (lf 119307280490633) (lf 8855211858086892765208) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033746499) (lf 8855446056262632734764) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 675614713043927048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359091) (lf 1044919782924877850) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 1035920282332479528) (lf 7453367402570055188518) (lf 1204363)) (node (lf 810742502202319010) (lf 7895981168451274506268) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027432133) (lf 8855355991966666555450) (lf 14027432133) (lf 14027432133)) (node (lf 132507124957392) (lf 5682263784414951669772) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 81000834017453136398098442) (lf 1080969473014235200) (lf 8781623064364780814404) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 810740296735686696) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1008922871206674504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 7305766414088694906892) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235091) (lf 1035951066443415563) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228177943) (lf 1035920280117870632) (lf 4228177943) (lf 4228177943)) (node (lf 1745101) (lf 1035945568885309526) (lf 1745101) (lf 1745101)) (node (lf 3178833) (lf 6125057705276382412822) (lf 3178833) (lf 3178833))) (node (node (lf 8043618171440365453450) (lf 864774696171208728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 7527136372163099492404) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 7969687068957837836296) (lf 131407143526567) (lf 131407143526567)) (node (lf 9060286475) (lf 7969930273233320935450) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 9463472261) (lf 94566456066059) (lf 8781650069469870669862) (lf 9463472261)) (node (lf 1384489) (lf 7822284264148849655836) (lf 1384489) (lf 1384489)) (node (lf 53331750412361) (lf 981890277923422272) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 675616912067182604) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 126450682888203) (lf 8781623070961850581072) (lf 1187979)) (node (lf 7449600047) (lf 837761896379007016) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 1080987063388209224) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309861) (lf 8560226075896518934540) (lf 3309861) (lf 3309861))) (node (node (lf 7822230220957885309060) (lf 6198808653873847435288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911276715) (lf 7527136367765052981292) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973726) (lf 1080987063388242016) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359067) (lf 7453340372176197894166) (lf 3359067) (lf 3359067))) (node (node (lf 2214846491) (lf 1035911484024619032) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1080962874132201524) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 7674584199774221926408) (lf 62129454227529) (lf 62129454227529)) (node (lf 954846692946640920) (lf 891817184522125344) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1237127) (lf 1080962874132037643) (lf 7674728336952530599984) (lf 1237127)) (node (lf 57727112224777) (lf 8486457122796149047324) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429430928) (lf 8855392024062220468288) (lf 131956429430928) (lf 131956429430928)) (node (lf 16510681304) (lf 7305604284502109274124) (lf 16510681304) (lf 16510681304))) (node (node (lf 5436219409) (lf 112158642372619) (lf 5436219409) (lf 5436219409)) (node (lf 864788446778294416) (lf 1008898681950765096) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53332287332425) (lf 1080976068271964236) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326257) (lf 882786895388737556) (lf 3326257) (lf 3326257))) (node (node (lf 2214797335) (lf 7527028270378879615000) (lf 2214797335) (lf 2214797335)) (node (lf 12886466746) (lf 8855355984270085161004) (lf 12886466746) (lf 12886466746)) (node (lf 1859683) (lf 7305541231908302716936) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 7969930271034297679894) (lf 3457381) (lf 3457381))) (node (node (lf 53328528777241) (lf 963853889852588056) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874309) (lf 954862085505450036) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973761194) (lf 7674638242969750470664) (lf 15973761194) (lf 15973761194)) (node (lf 83571339624459) (lf 6494001601647080685604) (lf 83571339624459) (lf 83571339624459))))) (node (node (node (node (lf 286739) (lf 810740300963545128) (lf 7231916401692590342182) (lf 286739)) (node (lf 15235113123) (lf 7527028272577902870556) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 1035926878798266420) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 106507) (lf 963875879145439243) (lf 7674737355146901635140) (lf 106507)) (node (lf 1044931881915941000) (lf 6641602578033813061672) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14564368595) (lf 8855473088855513284672) (lf 14564368595) (lf 14564368595)) (node (lf 3260685) (lf 8191093036038052151308) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 117656804900950) (lf 14161240211) (lf 14161240211)) (node (lf 12148162724) (lf 963862685945610280) (lf 12148162724) (lf 12148162724)) (node (lf 14698504347) (lf 8855473099850629562452) (lf 14698504347) (lf 14698504347)) (node (lf 3227975) (lf 8191291198819703324692) (lf 3227975) (lf 3227975))) (node (node (lf 118757524684936) (lf 7822230218754297856024) (lf 118757524684936) (lf 118757524684936)) (node (lf 15235326147) (lf 94566456524844) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 7231799291609604079624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506547) (lf 7010528444612839030810) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 1080956278874701864) (lf 7453376409769309945894) (lf 1597587)) (node (lf 810742502202318980) (lf 7527082315773431414812) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 936861435992506508) (lf 981886980059775034) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 6272559594774731063308) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 112155286896647) (lf 7969930297422576746566) (lf 112711552966797)) (node (lf 96768634470540) (lf 8043591156435308150824) (lf 96768634470540) (lf 96768634470540)) (node (lf 103367511432038939215052822) (lf 981902372551442504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326235) (lf 7674728317161321299980) (lf 3326235) (lf 3326235))) (node (node (lf 99516339658901) (lf 123153758814219) (lf 99516339658901) (lf 99516339658901)) (node (lf 434201) (lf 1080956278002286632) (lf 434201) (lf 434201)) (node (lf 1826911) (lf 1035945570495938646) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 8560027923010472411158) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236557) (lf 8043645190834743672856) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163408068740) (lf 8265006135112823734324) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143297191) (lf 855758700152094728) (lf 131407143297191) (lf 131407143297191)) (node (lf 756688309341978648) (lf 747687700647411744) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 10000375941) (lf 98960878764043) (lf 7674728333653995716650) (lf 10000375941)) (node (lf 57727112241189) (lf 864776898818342940) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 1080969471201968192) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 7231799293808627335180) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302663) (lf 954875280248963148) (lf 8781695136252470034526) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 7822284270745919422504) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8191327264458147414166) (lf 8456536136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260711) (lf 7305586274501646270484) (lf 3260711) (lf 3260711))) (node (node (lf 84023517438318590189256710) (lf 7895909108658213191704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454618) (lf 8855301941074556616748) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 1080987064327864416) (lf 1843297) (lf 1843297)) (node (lf 3490139) (lf 8781505945485701529622) (lf 3490139) (lf 3490139))) (node (node (lf 2080595991) (lf 8265060162915189489688) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 8043699249423435006004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960348811304) (lf 7010510420318724866056) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 981868290710913048) (lf 891820483057057824) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 40134926082057) (lf 102259413696523) (lf 7969930285327948841008) (lf 40134926082057)) (node (lf 7046766601) (lf 963856088875843612) (lf 7046766601) (lf 7046766601)) (node (lf 5704933395) (lf 963875880085143616) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884563640382) (lf 8191048000041778364428) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564830864) (lf 92367433039912) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709622509781) (lf 8265105231896812109908) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424567) (lf 7305658332095684329492) (lf 3424567) (lf 3424567))) (node (node (lf 5972893719) (lf 8264898033328603856920) (lf 5972893719) (lf 5972893719)) (node (lf 1581121) (lf 8486457131592242069548) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 8559919828922833928200) (lf 1892579) (lf 1892579)) (node (lf 3457383) (lf 8560262110191096102934) (lf 3457383) (lf 3457383))) (node (node (lf 87045020344130017658339344) (lf 8265123213309972791320) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 8486466143189543338036) (lf 57729259970569) (lf 57729259970569)) (node (lf 925797) (lf 7231979435594699227144) (lf 925797) (lf 925797)) (node (lf 837755296490422283) (lf 7674593222366639472676) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 1106053) (lf 92368037019688) (lf 7231979452087373643814) (lf 1106053)) (node (lf 55528894341157) (lf 8264898035527627112476) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 7896071256936496496698) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161873) (lf 7969930263337716285448) (lf 7584161873) (lf 7584161873))) (node (node (lf 1155211) (lf 1008911876090232843) (lf 8781541999571487998020) (lf 1155211)) (node (lf 10994520702000933650442) (lf 7822194198753371848744) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14564368533) (lf 963882476215304264) (lf 14564368533) (lf 14564368533)) (node (lf 3260687) (lf 8191102043237306908684) (lf 3260687) (lf 3260687))) (node (node (lf 29139004497941) (lf 119853479051275) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 8265123222106065813544) (lf 516147) (lf 516147)) (node (lf 999919527894007962) (lf 981902373222563926) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408201) (lf 792716001010778134) (lf 3408201) (lf 3408201))) (node (node (lf 50031738740763) (lf 8486313005409049673752) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 7084387492795500675124) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 8191029983444245594120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3219847) (lf 8191147086930162090010) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 864785690750451723) (lf 8560181054193896308774) (lf 872488965)) (node (lf 6912532515) (lf 8486313007608072929308) (lf 6912532515) (lf 6912532515)) (node (lf 7449747535) (lf 8855446063959214129210) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 119855827861576) (lf 8560262136579375169606) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 8855247895680004816936) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881991) (lf 1080981565829988424) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490077) (lf 7453376395475658784780) (lf 3490077) (lf 3490077))) (node (node (lf 99516339626117) (lf 131948912345099) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557105689) (lf 7896017206044386557996) (lf 3557105689) (lf 3557105689)) (node (lf 69825498701911) (lf 8855446081551400173658) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473749) (lf 7453232285785140805654) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305635340) (lf 8855301930079440338968) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 864790092957876276) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 972852292208558088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 774702701744422923) (lf 972868784883023904) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 13221666949) (lf 954862082686615563) (lf 7969930282029413957674) (lf 13221666949)) (node (lf 2751782921) (lf 981870486714122268) (lf 2751782921) (lf 2751782921)) (node (lf 101553901283135817486237712) (lf 8043699256020504772672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974935) (lf 8781325796003048243212) (lf 974935) (lf 974935))) (node (node (lf 2214731789) (lf 981896874993221643) (lf 2214731789) (lf 2214731789)) (node (lf 97318390276241) (lf 864783494143279144) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 8486457149184428113996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195179) (lf 7010456383720266088468) (lf 3195179) (lf 3195179))) (node (node (lf 7895918115861830975622) (lf 8486204919017992585240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 1035922479140896812) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1080990362862747750) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342687) (lf 8191237156723686408214) (lf 3342687) (lf 3342687))) (node (node (lf 10671579287) (lf 7896161310237346398232) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 8855355988668131672116) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 7969741112153366380552) (lf 15638257833) (lf 15638257833)) (node (lf 1008889888475185176) (lf 1071964470836232224) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 79791760605869319544422404) (lf 981886979388424203) (lf 7969876249829001691198) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 8486484144393913319452) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134467) (lf 8265123235300205346880) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 747674506507845644) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 1035944469373550603) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 8265060171711282511912) (lf 483379) (lf 483379)) (node (lf 15101272277) (lf 963886876946251860) (lf 15101272277) (lf 15101272277)) (node (lf 3277113) (lf 7305766418486741418004) (lf 3277113) (lf 3277113))) (node (node (lf 5972893717) (lf 756688308737998872) (lf 5972893717) (lf 5972893717)) (node (lf 4362477601) (lf 963864884968865836) (lf 4362477601) (lf 4362477601)) (node (lf 1859747) (lf 7010429355525432049672) (lf 1859747) (lf 1859747)) (node (lf 3162479) (lf 747682203089240090) (lf 3162479) (lf 3162479))) (node (node (lf 2617548835) (lf 981868290106933272) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 981883681524891700) (lf 57730333745161) (lf 57730333745161)) (node (lf 827437) (lf 8191210127429340741640) (lf 827437) (lf 827437)) (node (lf 918820090991050763) (lf 8560081973902582349860) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 1597573) (lf 1008898681950502923) (lf 8191210143922015158310) (lf 1597573)) (node (lf 99517413531813) (lf 756690507761254428) (lf 99517413531813) (lf 99517413531813)) (node (lf 12248998395249496195084) (lf 981886979388538938) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192074449) (lf 8560262102494514708488) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 8191291225207982391364) (lf 42334217805837)) (node (lf 1417261) (lf 774711501595705384) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1035940071326974024) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7453250294686092181516) (lf 3227925) (lf 3227925))) (node (node (lf 46732801122309) (lf 119855223881739) (lf 46732801122309) (lf 46732801122309)) (node (lf 516119) (lf 1008898682219397160) (lf 516119) (lf 516119)) (node (lf 1794205) (lf 1008923970986836054) (lf 1794205) (lf 1794205)) (node (lf 3244363) (lf 936831191234117654) (lf 3244363) (lf 3244363))) (node (node (lf 102814874558611) (lf 7822257240352062128152) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021443) (lf 7896044232040197341236) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 6051225685288554807304) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408255) (lf 7674701303260138422298) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 963864887317676076) (lf 8560226090190170095654) (lf 1409392645)) (node (lf 92370185240710) (lf 7822257242551085383708) (lf 92370185240710) (lf 92370185240710)) (node (lf 6375989319) (lf 1080966173606936634) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191020978444014092300) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 123151745351691) (lf 8191291228506517274698) (lf 385055)) (node (lf 4228243499) (lf 7527109343968265453608) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415255) (lf 1080983764853276744) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244321) (lf 7674755338759085572108) (lf 3244321) (lf 3244321))) (node (node (lf 7822122132367603810436) (lf 126452897923174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814629418) (lf 8486313016404165951532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105784551419033653416149022) (lf 119855223963738) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408215) (lf 8781397859094644441110) (lf 3408215) (lf 3408215))) (node (node (lf 10537361549) (lf 963853888912949272) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 981883680853655604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 6493992579054663139336) (lf 57731273498697) (lf 57731273498697)) (node (lf 864774695634010123) (lf 972874282441244704) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 188423) (lf 981883680853491723) (lf 7969849220534656024624) (lf 188423)) (node (lf 26940786647049) (lf 1080949679992668188) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353681) (lf 8043735284817523802176) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577798361) (lf 6272586616372495335436) (lf 16577798361) (lf 16577798361))) (node (node (lf 3288473609) (lf 1035940071326973963) (lf 3288473609) (lf 3288473609)) (node (lf 106114751733905) (lf 918826688061177896) (lf 106114751733905) (lf 106114751733905)) (node (lf 48934106603545) (lf 8855419052257054507084) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211569) (lf 8559982885914686996500) (lf 3211569) (lf 3211569))) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 8043699245025388494892) (lf 8523341883) (lf 8523341883)) (node (lf 15101321433) (lf 630578716770140168) (lf 15101321433) (lf 15101321433)) (node (lf 3490145) (lf 7969885235038023893014) (lf 3490145) (lf 3490145))) (node (node (lf 14966579351) (lf 8855392002071987912728) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 8265096207105371308084) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040878251) (lf 7305676339897124077576) (lf 16040878251) (lf 16040878251)) (node (lf 1035911486239457304) (lf 999913472794427424) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 92919001325701) (lf 1080966172666970123) (lf 7969885257028256448574) (lf 92919001325701)) (node (lf 128104984289445) (lf 8855446047466539712540) (lf 128104984289445) (lf 128104984289445)) (node (lf 8043744303020015894674) (lf 981890280339488832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3482023) (lf 891789696731185164) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 981902375571374166) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8043735271623384268840) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 981901275455766612) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 8191237155624174780436) (lf 3506491) (lf 3506491))) (node (node (lf 5972893705) (lf 7527046284777389129752) (lf 5972893705) (lf 5972893705)) (node (lf 1581232) (lf 981879283478380588) (lf 1581232) (lf 1581232)) (node (lf 6778560549) (lf 7969660047360073564168) (lf 6778560549) (lf 6778560549)) (node (lf 3309935) (lf 891797393312579610) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 1008889887871205400) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485861384) (lf 1008905279289163828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856897071) (lf 7674728314962298044424) (lf 62129856897071) (lf 62129856897071)) (node (lf 981870486713761799) (lf 7305793448880598712356) (lf 981870486713761799) (lf 981870486713761799)))))))
set_option maxRecDepth 524288 in
private def p32191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cba3aac7550efd1dd63aa87748d8f1d5436347538efa1d4a37bc77d0ded1b063be86c0802b1e5c00a463b8f1e18ea3c3c78d0c7519de3c3863a802b19dc00a46738ce600528c3c0dd00ba461a8a7c65b229d48160788466816f025c05b40b5812e02d286dc06921b508fe034823e848b01a4122424180d20902121c06904850a7604d829ca1bb026c86e43cb80d60f2a0aac06702a9056e033815a82bb019c0ae408b80ca022a059c097016502c604b80b082b3019c0ac415780ce055a86cc09921b1069604c81a4834702640d141a78132069a1e6c06b0799198632c8660a4070e441e4520181e243b286ac06921a946ae02380e901091b5636a8294a30f46ac038501b8aae0fcc8c34f478aea00ca1bac2b901c60dd41654f379e6e3d1a36cc03104591ab604886ac879f01ac1e746ad83360a5c36c86ac9e8f406c1908f469e6f0c7418f8f36a3ff061433247218e061c82886c04b2219020e0248082a3fb00bc00d83b0a3f703bc043c065010d43be02590eea3f300c41d951f783fe08a28fac0ef04ee47c603491f1047d47ce02690de8d2f183c23340c58d2e03128f8c01d010d47be07780d0a3db03cc0684a3d86ba28f28f5c283010d47a614186250bb5020e0c080828d23017434880c4a2df185422b469180ba1a443ca868122dd479e1ba81eea2df45bc03851e58e161a0233dc05d012a19ec8e851e381e6477a8f0c70d0e3b1e5c38e51df813603428bbc05d018a1a443ca868100ea0014117470f818a45dc0a74695818a1a4434a87950f221a043878073000e0ef2277c4ef0759477603480d0a3b70fa422a445d88ba03428c3c079230e07ca8ecc54f08b1475e06980d0a3ab008c06851c981be10e48e451d1886201741c391d0a3a701748e8c3dd077d47368e680c4a39f1c9c22b51cd8d2a1a0c03a469b8d3603128e5c05d02ca053a875c55521d5472613683e30cf3017433c51c785420b2a8e2c35f149d470e34880c4a38303143488795237f1b741bb82d0845f08bc11d47898f321e2431d51bd8c4a0bba8ddc05d049a00ec03851b98d061b828dbc37505a146d62aa8458a2c703148b181f28d571a8c35546db8eaa1b6a8d9c06703be12e40ab47098f221c228d8c22b04020aba38ac7030e2946be10082248d271a4c06250eb818a11648758690a35b03ac17351aba30e07ba8d4c0cb05cd0cf6341868c85270cf414951a788e214c428251a58a6235228d1c093052546863cf86fb8f321bea36cc77d0db1467e0ec8368a2eb025c07582a922e945ee06580cf22f546761ab837ca33714148ccc79f0e931e643a446998d320312882c7450ec21e92399c7990e651b5636a91050595465e32785370ce146560ee836ca32707641b6519184fe198a8c7c2f706be0d028c6c7010e0a1d44282518b80920222364c0e90d91455e06580cd22ad46263ca86d4a217012c88546cd8f221b328c3c6bf0d071e4434151858dba0b4237cc79d0df11a2e3cb868aa2fb4574166517580a202c236bc7970dad1b46030917c8d93025c02380b08cfb28a451b8217150519ee38a80c50cfa1a6a33ac6c90da219d433d86810e2645d28c1c695018919e606286910d2a19d433c86810e1e45d68ba8074a3031e44387517f8da21d54389517d83f608ea876c04b21d945ee0248082a2f3027406846a38f221a8a8bbc6a30f221a52372c67b0dc945d600383be8d431e54350517380be00ec06e816522b701c4062915b0d0145c63be86aca2df091c11f408580ca02128b6c377059545ae3ca86c8a2d3019404146a98f2e1aa2385c7950e15459e06286a90f2e1a4a8b2c1ef018a458e8ad86ba8d3b07bc09086bd0f2e1a728b0c67b0da108be36880c50cf61a62113c227003a08ba0d4c099020e06a28afc2cb22bb031436e915b8f2a1a428acc27f06fd455e02780b08f0701a40ff823e81130194044467f8cfe1e0a8aac04d21c5454e07782eaa2a302640d4514f89e219928a6c209041619228a5c5d70cc545260f3855a836b06540da46e98f321ba28a3c653077612a28a2c1e106d5450e39a8486a283196c27a8664a27f0144114513d8ca219c289dc12f22730bec18851378ab244d639987990eb544ce17d9131826a0c42897c46d090d44b623584868f171e2c31d512b8d6a1cd63c987348e8f1d1c3ce86b0a253174c893c6590cc544963a787610dfd448e39891218f3a1d1a330c5d30cc1447e254911d8e621cf63ce873ca2370b9406851198cae138c88bc14b0955445626e911388d61212888c01b005e0eb2101c20304020d4a887c4c709820442886c06501de09f4041510b80ca0a04044510987221042883d1071c2e0f6c7055107a206386c1ef8e08a20b1e5436e510387e20f6470746a58efa1a92880c3cb0b2e168432450ff85f60c3a87ec203040a19221e4c06b079143ee32d8544a1f3196433350f7805e0e341c78145061a192287ac0ff027d43ce2ed90f18cb21992877c06501de09f404350ed80ca0a0404350eb8f2a1c9a26ac125043a00ca208c09d0821133e26a863f099d43a623390e781961522210c09d07161082872c06b07120f2a871c06501e2021a870c0650795437e03280f1010910862108410a1bb081c14e47658f321d9286dc5af21a91e6e3ce879aa1b3043c0d250d785ee0d6419f50d5840e0912869c53108e2140a868c3bb07f1) (ReplayFast.packedGroup 6 0xcf62d7824481430cf405052a581f203f471352a3821a4542387c05f0e1d4a8616d80a9055d0a5615a81f905420a5294fc4410b0a0efa94ec01d010d4a6630a82d0a52b075c083815ca4eb12dc1e6436583b20d2c1b2511781d602d279cc4fb0cd125062b289338a461192493d19d113d246618f8f38921711ac26d8486913f11ac44f48f789b614dc8cb88df8ab6231e3af87a4913f136c8cb848710131cd43d047e1825e0c423b1c6410621051e08081a28283051c00d8140883f1d8c20f86b7011e237c4048091036e06e43af87450e72250426c889f124e079c3f084f909ea231c47b489f91be202427b84fb11ee04643f04763a52a23dc3d2841f11be2024048808f09b21d8c49384fb09e61f84485811908d606e489584868ec7237c40489410122023c3b192690372227c08c87e109ea4a723b1c4d911be20244a086b50d721cd43a087631232079c3f084f5118f231c485853708d6445493a855892331ae43b186b50e6a136446f88091282156c29b890b09ea1f8446381191266123246fc41f0a3e24644a08091012a237c44f9117124e4a043a787a5253223dc278929d92164a6e8ce9196a533250426c809501224a043a5873508da121449988c6a4eb13644a0864f09520f4446351178a3e246446f889f1282024404a84f309ee242c47b864f0a7a499c3a787a5233a19c246fc4d91282024404a88df124e13ec27984f70fc2242c47b864f08d614f4933874b0e82445a46fc94109b2024404a853325021d2c3a487350e821d6c2ad855903da1f8427c84f511ee231c485846d222a193c1e884a8876b0e441e543ab8756007c1da4725884a1182391c0ed0169107e463929511ee107c49392750a461d2c46f873507424a6220fc091012a023c39292671232147446f844b0742107c391873525334454485874d8cb61992392c095011e1d3439292991232147446f844b0742107a94cc74b0e6a139c236848512670e9449952978c7e199294ac9330a4e17d446f52938a66156a948c2fb06a5142e29e850aa51f11ac3998484a51b0d6c1a1528b85f60c4a944c29906a54a1e39a86fca50b1ccc29b92838eb61562940c5330a0d49fe048809524ce49f62369143a2861d2a1a2c639068949ee170837ea4f304740dc52758122025428c852124e949de16e837ea4eb246493388f6a4e70a642f3527185320d32937c29924db0bec1a6526b85aa0dea934c091011e07ac0db445f88be0342933c46d0a11464e1a59192a4cb0184389918122c2460c005823aa4c7025421e8760a4c3006c11247878ede1e1a35ec1ef0d7a028292fc05301653a8e07080d501be3a8a92ec26d24b70e1c1f19259877e495e8f28074a4ab00f406f826d07de01d2929c56f0bc9494601e83d7077e493e8f28072a0cb493c83683ed20c9493e1eb83e120d1493602380b2a1b3075c08381a28a23144486c524b8c22161430241f181421af40f85247821a0bec0d1520d81de013492350bf82aa057425c8190a15b089c11482fd06213d1e02b920c8aef15dc7a350aba15a10d421f90aaa15b42fc21990ac8b4b16942d58648a4930e541c98648a48f0a0c04351bd81e646f2922c4350ec1490e01b83e9083a01cc19e80a2a483077c0aa523f83ba0daa8b4c01b22d148f6032923b81a248e600c8086a46f16741e552358c4a119a919c36301a148c62f58645040a48be188822aa45b14ac05a522b827e051c081830ea4531834913c56f0bd548960778084a44703fc0ae52218b060f2a35ec68b0d79487e0258086a43b0e341d8521b8036021234fc23b00260efa346c3890791048605081210d3e1a3290cc33b06d9485e01883aea4271d8434d86810e2a484a90ac3f300f1484e03a80070779473e3b091cea423127c2a3520f87120f3a906c4990761482e0ee806701a14826263815ca40f00b411651eb8d0601d28edc383077d474e0ee91cb81fe05528e4c7450c75470e0748086a36f0cec1b78364a36b1a0c03c4039838e06b401c9186a2ff0e241d846d583c203421c7c093054207e436a438d871e0e34324517382f2461a883c75f0ab1440e0258084a20345fc1df469180d21a4280dc05d20351b5615a86d48db3007c36c422f80c208ba87bc06b22011e7602b90f68f3301240424797812a472233dc4390cf519d603186748f2b07248b944d582621352149c09305251e4e07091da8f2310d48da478f857246da3c6c5bb220d1e2e03591ea8f0b01ac8f647818392472a3bfc43323a51df61f9910280eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c40a5811e029214ac093052906660488198833702440cd43c180c60f021dfc063077d028604780a0880b025420243bd80c60ef21e2c06307890f0e03183c28477018411d414f80be053a201c0950805101e04a84068147023c05140a7811e029a14bc093052d102604a84088107019c04147778f261e2a3b6c7930ed91d063c987408ddf1e4c37746b38f321aca3b9c7910ee51bd63c886f48d3f1e4434f47618f2a470a339c7950ce51c6e3ca87768e0b1e5438d47018e0a1c02376c7050dd91ae638286b88ebf1d843af474f8ec21d3a3a2c7610e891ce63b087388d6f1d8435b476f8f0a1dba392c7850e491c663c287188ecf1e143b346778f3a19da3b4c79d0ed11c0e38187808eaf1c0c3ab472f8e06)) (q (ReplayFast.packedGroup 6 0x133c9a2934b206a4c6c79d534580ce01ac267806504ae383485e83d911694d069a0865b268949461c1925088e7196c239534b80d601a403283d907e6374a9a4d34909b6139c45a5349917a13744815341a6924d142399340a6931f5c9a287c108e6139c3e35345a68a4d2448184ed11694d2627184e511794d163eb87c109c21f2a239c06b00ce11cc2695341a68213ac27488bca68323bc27688b2a67b206c11a8908a66f033c32d854aa65b249411a881ca46b4cf43d750bd80d6019c0328e1d1b2e12947064ded9bda01a40338065219642f46cb83211bb142f66f692350cc93dce0358067219a42f42528f72a637129445a52359bda432c033806b099e032432c8669246a4cb42ec846726354cb640d8817104e0eec9a35235819201a412b8269207a48d480950cb819e1d342a54fb382de361a6f6cded21963eca993cecb264e05cc995c1671ae14c9e0338ecb00ca4bb66c381631ae93b2e0bc817502d63b2a865c0cf21961522867c0c92655432e064932b1e3d3ece7d98ded01924cdc033806521953ece6f6815f09fa196c331806700d6135c0348643219e032478f92ed08ce18942dc85d906fe3ecc12b806700ca365c0b38db8a19f01a403380651bb205ac79d504780d601a42c1860d219e411481a8585208d433e86790bb0b0e42f2867c5890b16433a865cf6902d638626f6d345268213640348067004a005c6f684f509e21f5c3f287c10f8e19342ac87590f3619c433685fd0fc617643d787dd076208d41d2831f1e6537b69a29341019e01ac03480650a96432c2ec8ded207a376481a8625202609a49964deda6824d14067854b219617642c185bb09b24d24976862526964c9c6f684f90f5d4d2e2c184d9266a13e46f6534980d6019470c90b104ae4cb2865c583019201ac03484670c1a40f4858858b21954d169a093450fbe174c9985345a682033c27c84f50a9603240348067004a005c98d84670ba6231447a893107620e9481683211ead4c6e034806726354d069a09127019e13d42a584d900d2019c9a3934506d63d2c9a5934d0caa0eec9a4534d91960d74442534b913a0d7449f5345819e13d42a5934709b2198c32c934506f94d26067854b00d2243c48189090ab21d643cd866d0b161614822534586ae4d249a583bb121e4d14481534b927e4d14492534991964d1445e534780d601a40338f61064240d29a2c64b2687441c338534189b21f5c3f2934306fa0d5c9a053438fae1f9426c87bd06ba4d0689e9107a20e1e9299fc8bd0f8207b4442533d846a1f7a3fcc2a305cd1fae3f587f8a67712ac99cd11d09094cde2938462a66b1f7c3e083bb0f953f5e09f8314901f203c3d7832d0f71203e1978335101d3ece0128017076201ac034881d102e2064411882710260e940f68fd71f66162c7e753338eee1d7278fc06700ca3c7c6c981671b693c7e0bc816b1e3d4cc63f185ef0fb94cbe03580690b8a0eec81b532d90360eec40b532b8a3a118a994c3bb264b0e948124ded804a005c1d88065264a37b447a8931104e0e9412882571bc537b603293290b160eec40d825104ae37b2994d32710362064411846b074a451c1fc87190e854c9e035806504a2095c6f2532580d6019440b88c504a2095c6f6858b1bc94c8e46493218bde230298fc5ef1261472632991c9228d4c7623591470ab21cf43ac531ba07a0c847b452ed81924bb298cc50f08214c5e141808aa62b1a1438883dd077a001c03953138bc2178c2d95311856e08ba33ac67504754c3e25e818502ad4c360fb930b858a08ea984c1430a5204f28f5d1eb0e554c1e0268088a60b168c9605303871610428b2c1cb06e64592980d14d047d4bfe1b8826b05a148b691680b0a5fb14040cd52fb80be074c34c52f988ee0e661cc864890ab215497c89550236299297cc117023a276a42ac995146a04645f047f98f521f1c08e87b88fd721543f5811b0ff1215608c811710a91d1e0348241005203420dbc747036d4bde2998502a44f027404d9226a5eb13e43324fe9863e3fa279fcf4f063a3cfa811c32120454bce04e809b0c7a17aa978c11925b13cae79583211fd54bbe9778e53082a393a977c41708323d527a5cf4b0642407a976c61f08cd4bae72a83211d2d4ba62eb8244a5cf0334972c36d06f94b8e279874c8c7718ec39c8484a5c31ce431d52df8bf619ba375c7670dd54b7677081af1c554b6e274912ea5b311ac26f8486a5af195c0a584df023212ac88e84868ddb1bb439d52d5806e01c22cac5950c9122b61ac835f1159496e21c925aa597087c1584ed79dae4b2c77281b11cf53b5e76b8f7aa5a743bc1bf52d18a661412967cfa11f9606bc75552cd8eee1e8276bced70366398a965c1ad035e38ca742c1b11d094b2601380cd02aa45040ae48798a6621e2963c20704814b160ff827104814b0e5818af107462b82107c62f0c6a12a2106c20d041e1922960c1ff04ea09028f0c439070e0f148f08408a57f162c1e152bd81fa1c3a95dc09508761d8210cc24d03ee086295cc13106294ade07582a501694ad6326866ea5670a8c958c201053937ae9588deb04ae4052958c26b04a209a46ed52a980ce4aa2957d2ad11620e9446d52ad874e0e8446052ab882e105471a524fa49e0ef20b6ce3d02da3892954c06b099d495e21983dd24ae0f0a953c3dd0785) (ReplayFast.packedGroup 6 0x724071870e8d7b035c35e52bd836606b473652af83a64ab6253814ea4b30e9426e9090a46b48d41f483ef216548d684783f521290eb601280170a3a12541d650bd9b6236d41e88db2a08f01ac03290471bf638241f38e0ea08f16dc70283d11c353dfe03380651b1e3dce1e88d928b6f0f6c2db4f718bfa16327b0c5fd06ba4ad26f6c6470c82135a6cdc3bb206535e61ef83eb1bf535d66ba909107ee42526bac3ed07de42da6b9c3d707c60f848524d5f87c20f741f190c4926b07ec11746d1857a1b42498ce0f07a6381247cc249262123c624c935a919f384c20c8d6a91934abc46783a311e1083e107858c918b23141f983f5216d231685783f721651c4638891810d4a460c004814e8b6f0f546ff45b58b6e18f42da48b18392389241cc00d078912262448f7f036239fa244c1b3035a399a237c40d0bc90ece0e792bc847308e46ba8d59035e35ca11cc2391abe06c46ce4239836606b46ae405b89120ecc02d8f731bda08e42eb85d908de0ccc6bc84f909ea20e422890ca9073009400b83b100d601a403388f9126a24f448683a507763d44190902488df225422888a28473016c237805b1ee608e427c8838847312241d9805b1ee637b40358069004a005c11c8331112a1ef4444845109ea228c44685d3113a0ec444c83bb046a4c9211cc48907663dcc26c8ded0f5e207440c84f50472208c40d8827074a11ac99c914689130ecc02d8885091220f6198881690731ef419887ae89131764991446f86660cd440943b3a6960ecc244816b08de016c1d9815f267e033c033854b1e451f0e009800524b1122603287c3091236e23e1c46f00b60ecc0af933e89134cdc33143b388de016c7b980cf00d2019c1b588cb110a1f041ae84f50a963d2a02dc05b1ee637b41d984f90fae1f0422585270f8511be6f68663266e4d4a1d9c05b1bda11bc3318659266e4d4c41c88c5268e122407090470c1e4d4c0348025002e10cc41e88b1208a09bc03c86890e5e115c20983b29163019c2c4884586423dc241ed0a90b1240b241cd3531166231482393470c1e10cc24480e1007a01cc344872f255a115a244c06900ca4d546ec446f9bda016c0348065004a005c1d890bd08de1f1c6bc8d9b0f821f743f183a51ba2174c91a446f80b611bc0898ded1ee642f42448025002e0ec4067806b00ca13d441c85d3119223e449a844b074a238428e85471c060f7484948399ee613d402d846f022642f424484d9107223044988907116223c241cd0bd107a232493b85f7107120f62378f7309ea044c6f690bd004a005c1d8806b00ca008c42288f511d223e41dd85d924ee2064114883d04263ffc1f48dc2908b3dcc26c8f61074a1234398873d24ee21142fb883f264311ac8a348458bee2112244cf7309b21f5c45e88ef124224a427a83a50ba6240c492846b228e447424450bd9bda42f4865c5ef124142f622893209ec324a449e890d116311ac8a3911d121511be033806508de062402d8ded1af21ebc12b88b09b3735e43d7806b00d2009400b87c107ba0fa41d88257204935e62ec90cb0f8122c66f6806b00d2009400b87c107ba0fa41d8902488df016c033806508de06243e0446f80b637b4035806900ca009400b846f0f8e432c2ec85d30f5e1f7c1d887dd074a37ec6e882510b16378c3108e0688df3dcc27a846f019e019401280170a960ec4701446f9bda033c035806507a2152c706439f80d60e7c1ee83e91df10e7e03580651af60f446bc42f980ce0194993405b9ee637b4035806700b60be41cf83dd07d205d40b58ecf09323d421cfc05b1ec237b445e93590bb22324227852711610be6034806700ca4d7c7b9805b09e20be41cf88b485f33dcc02d84f11ec237b417c845108de0e7e0a5839e88df24342ec85d326790e7e7b984f1019e019c032854b1b2d0be6035806700ca240c0a583351b2220741dd85d71249016e7b0806700ca009400b935700b60ec41cf88bd11de0be4490439f804a005c6f683b1066a08e41cf8817118a1764035806700ca0c846c8860d0b16366a1cfc06700ca11441cf85d910320be4411439f80ce019447c893505f30e941908d8e8473175c2e990bc846f363c0f1c1671b61016e6f680e11ec24d5c7b984d926c61e9c45e88b311824d6412385d70bb223144648655047208dc2b4844926c2016c01e839f00ea1a043b0867303c60be423793330ab54d8e1f49361804a005c1d8816b00d6019c7a883dd26b2175c2ec88c50c1a162c7ad53579bda01a40339357093e4d849b1816b26b63cca9b1c03d07d20384035806900ce05ac19a8f3500ea10cc1c186810e160ef29b0c06900ca019c9afcd8b26bb059c6d6535b804a005c1d85359866a205a9abcf7302be13f29aac06700ca4d361908d969ec33d849a6535380d601949a890bb07ea38327b0cded00ca198c99b8f6126a30f741ed8e229ec301ac03380651c1a05ac7b0534d80d601a4033934d0cc6196499b88c51e763d842c48f70a69f0cbc426534d829622d49a5c65b0cc54d1608d848ca1971f5c22887e29ee73dcc034806721964c6e7b68321208142f640b845110553dce035806726363dcc40e90cb099e206c27088169ee737b4865866500ce01ac26786590cd217643069345217a3dcc1f988c9118a17f44655345916a0f649a3531b9bda01ac03480672196))) (q (q (ReplayFast.packedGroup 6 0xcac56e54778a56147c20853d58a664f52a28c35d28a113aea3c947709d613744f6547999ee27842728cac89bf51e426f84eb09ba26b2a3ccc5d188613944d544df934e137c62254779972137c4e5498f8656263aa3ac32b17b5363e7aa8d8f07ba3d42a39c4d324821332a38c0cb06d551be3208664a8db0a3488182869a3711b42358d1aa8ab5154187546b88da11ac635546998d20cac5f3546788724942a32c64f0c7219b2394c71d0e51518e3b78742a5c311c4970546189f6199289fc201227d517e2fb8b34a8bb0c7c89e53658cba19242b89364a8b71cc42435459806208a231cd1050955141631c85048d8b1cbc36254578e664b6a796cff306423cb2a2ac21b044200caa29c1730ab551462998177233244f2a27c0e70c2a0aec8be52e18cae4b82692c6510cae3492970c14b25c151361d383a51941500e1d3944ca5c3500c282448ba5c2122aa26c3a51935512e2788666a8930cbc4ff519b8c9e11c429e919b0ce1511e29e850b288b46648e15443865e280a3bbc2f30cae1ddaa20d12917f1237e46f8670a87f136c9e4543d8a6614dc68d52e9850a4ba4147543b8a6614dc4f1540b8a66502aa09c32b282550e619a8988a807500c255543786562ee2a1ac32b15a932962708bba89db13b465284e3137950bea178cb109be270aa19c657095550c60b0855aa5b71d6c3cf92daa85f137427589e489db138427689d6a85b139c9429114a857198c334865b09f94f561d0844b09ce44dc99c52db8c9e14dc9ea52d18a6e4eb2383c3a1222919ce08d92da875319cc38383a882ef11b4968416f82de05daa14d4150699509e22784511771509617d81390621508ea118bfd0a622fcaa11c5370a662fa2a10d1971821507e07582eaa83b4a540c44351869e0d4404d9414a837026404d8350a833506484385571f9950662a985511f91505e7e590850aaa422aa0ac301060600caa09c32f065a258aa08c32d15a9503e195832f1361503627c8668a50714c494190d2a81714dc63553778a7a4dda9dfc471277d502627a94078bae43e29cdc46d2735452629b9148a80b12a4a01c7410e95500684f90b107ae38629dec53327794ffe1ae9196a7fb0cac64353fb809e03ac05853f98a7a347a9fbc64506994fd62ec82e1050d4fce1d09398a7e306fc15853d58cda4f542ac53ef89ce0e9424253ed8cb619229f5c11913354fa604f92eaa7cf129c71f53e58eea1c4a9f1c8f91c594f8629b866ca7bf0bcc32a8676a73f0b8c316437b85c20dea39cc75f0e8a1ce4327846b0a6e4e7a9eec73d063e12aa9edc4f50cb6199a28ac5150c914f6608d894ca7af446c1bf53d5888a17ec31353d38c82198a1ccc39707314f462ec866285cf03cc17353cf80a202ca375c6eb06154f3607680b2a753174c9d453cb85b218b29e4c3a722250d1e1a38648a78f047493f53c58cb216e29e1c1eb03ca27e29e0c65d0b714efe29e8502a70b4e1452653bd8a6e345a941c74925054eee00f822aa7730b5415953b788ee00ca9dac65106ba19ba9d9c74f0f4a19b29d8d12524cd4ebe0eb81070349448e869912312154bde273927da4fa4bda9d6c64d0bfa19b29d5c2d506fd4ea632c85b2a74f0dac1a753a586560cb456d53a38cb208fc2dc4ced8a6614dc676495b823a046c4ad536389d24d8a9d0c15509ad4bde23692f6a73f121425483d10ab14e7601983031abf11e4324478d8f1a357a9ccc46d2732499a9cdd2f72733448c2424d218a7a34829cbc05907614e563e1818ea72704744855391874a44529c7c3c90b714cde26d811d03d64cdc485538d8bfa4ad29c5ca7b0bde29fa9c4cbff270f17bc601538583ce26ca9c1c4e709b631129c0c4e709b62ef29bfc10102894d8e27384db137d4c568d0866ea4bb10e492e41f181ae07c285fc1df217d406e070901a9ee319347b852ff81c24c5297ec2b925fd4a660739298a4af038492b516d81c645b2925c441249535d607887988cf7038433d48c5888a23122dbc3e30b6d35ce6b98d74a5af074497e42198076086295fc441257d490e23592d68a1711c4285417181b6490a01cc17100710a4e15f82928f2303943c8478f81c61e3a9abc43126c54cfe0ed9356a667076c99951c386ba44f23c5c0ef0f15414e2cc933e88e713c42394047808e470a288c1db0a21413e02c83ae9bc3414c82783d71bc14df6028822ca6f7162c33a5379889e15629bbc64f0cd94dd62eb9126a6e700b400d822a8d2b1a54000800d249d4dc60ff8240a57b037c33a4f8585f60d3a742c2710f051f0e0ad922303210dd615083748ceb1f0c33a4d7f83c215226b8d2bd1d0a3e120bbcecb1b2a058c6bf416f9d9605bc0bb8d70a6df03cc2b248c587ba48d23c6c8c50f194db607782ee9abf231470d877d1c3d23166af88c4a6d7047444f524d874e0e9456f4eb59d6a3814050c037014103a6074924ca6d3012407f8181027d4d9e1008228a6cb15cc0195363870a1054201536186a60db2050c0d5014201c29afc10f0a2a45429acc17901ba01c2022c04507ce15f41d453578a2615229aac575081617929a9c1ff04894d1e14c82aca67f18f43218279229a0902355c6ab0335014e02980b0a62f03bc98b530b8b164c2a7bfc0671efe0f5c1ee8f54a67b0f4470c533988da121299bc7330eb6157247cc1f711f14cce28981a4a64f) (ReplayFast.packedGroup 6 0x440671a8e2d1c6e11040fb838307a64402776c02f02b93b7e7768e41035e3b7a7c3c1b303623e1aa7fc03b29fd543e1368078aa1b00ec039550b82ce05e40be8d94aa13094c00243b980c60ee43b05507805a04f2789c3e107c63c4aa82c59f0481540e27f81a4aa03083414e51b9a3720b2aa7fc25f00e12d562f985ef16a953f60658464a9f7042c0ae54f3803653caa7cc2f7068153de0ef815aa65705cc765932a8f530be43d44e5f8126024472f54f58d9a4c328aec2bb22ba4a62a79c02f075d53c6077837ea2bf024c15a82a122bd53be15a82d0a9db0c747934861864221827fcc0f101153bde77b8ff894bb29742e38a88a9d7264c4c8853713353bde7e38ef729ca3a9aa74ca6114b214cc52b541986620cb45d75417a832505aa73c207047d45ee07f917b02a9539618481730366252a90dc15b02b2032c90d54e387220f3aa70d265077e537e0068013045d53762f98604a9b7110c30454d9a3560a12a6bc0ff02b153560ee815aa9a704d418a54d18a62156a8fcc05923f208b222bc43108ad4f4e9e9830ea8f333e4019812506214b369668670a717191c32084d0a6bb1904187532fa65e285a3c3c7870b194cbe525927b27154cb63b787a2a57b0adc95e5329a8f20cb41988bb6a2df039c8b75325837606928e6c05d2399432e1398782a03310e41c383bc9e9f041c9994f3f81e215842314f3b8ad224a6329863a924b08d42c947178e661c5a478c56f24e521a6251805b11de0eb44348663124a016c47f84a310b2247449488f1066e206c86785d91e762432494c021002e24a2492c2f9124921a649284a300b614dc19788689e77114478f492580b6248448e89250042005c47f892989f2147c0a249259242019c03281889243128c478805a923b0eb433248a98946016c32d88a90a6e2232487c44103ee4402481c46b09510eb632d84a3075a216402d853710d1218618f9018875b218432d84a300b6240c32f88ff09460eb447748c987ae42821d6c06b00ca0eb428e90cf208e232491a88c50b6e428247fc4a3123a14dc29988fe9207033c032832f272a23c63f285370f9523be45a8537119522f6035806900ce3d3c798858b1e89218632d84a300d601a4033805b0cb20cbc430893f11961f9448783bb09c213e4819889586423d7a430c5370a66146c47f481d863e0c7479d47d7823a1232251c81d00b614bc0348065117a21842518903255213d43eb816b26b9218640e806b00d2019c0328d8b1e6a0f8c8658f3c8947207402d806b00d2019425384a32066374c0b587d709f223bc45e806b00d2009400b892107624c9240ec3211252218440e88950fae4ca40348065051a033c064806b00ce0c74478846705c2188c1b585b51e7e3d342c2892491e322f4994806b00ca009400b878d11e23dfa494c861103a22543eb932900d2019414680cf00d6019c7b1831d1e8a0dac9ba82e1117a24942e18928a653218440e80c900d6019c0328025002e176486588bd08ce3d746c883e907e63d447af88f189f20ec244ac861103a0324035806700ca22542ec88bd08ce432c7ae8d9107d205d41f98f511d9e23c47af50cb90c220742ec80c908ce22f42eb8925004a005c7bf83bb076211cc481489590c220740348065051a2484199889505c217bc4944861848e01ac0348335065a1f5c4309141117a240c86586410cb244c4492932d11de0eec99793490cbe40ca865c3350fae450448190cb117a091c0358069004a005c33192f50ba623bc1d88925265a4ca449054c98642129c81250cba19624a29fbd27305324fda94cc2bb25314bfe32d94c8a15714bc8555231854648c2388c05f0e214bf615c86990dca4bf2880c58b22024c2a002c6cf0d0a01c4002823aa49f059497f83dd0d4a1e040088003249d0ece04883b2a99f060ca5354cd85b2087c14754cb85b60342888c057222204faa64c4f30ccd531e10f830ea98b0bfc18854c3843e43faa60c46d0232121c89581b4a97f07ac2ad54bd8a6644f2a5dc5e721ba16e2a4dcd731c02526c70f54b98c7e19040884fbf9f7e417c1bb8fcaa83b50740e154b78b5a19221a8c0c908c5067e019819f06a152d603783fca967182c2f346338c6619c26afc65d1abd52c604c809b06a5528e04e94a2a95f152499f94ad83c20d3aa55c35b068152a60658462a94f075c0838154a94b07648a85261805a4982a51c38b006500260a780090ec142ae21d90aaa9430e5c208549f80ce077408593b702b95276065854ca0d7129c1d95067863a41026f3cde720ce0f5c835549b87aa382aa4ccae1113e2b9aa4bcacb06b22b72a4ac10b0c91524e0658368a9230a742f5548f825200ca67cc2fd05fe00ca5c4c1df031d2e0e25f84b50c912df65c48b830a622df255dc35d06be2aea676c44b0ab924b66768cf886870d6c33891a106852476496891d0a62243a9c0c8fb09b6243a652d381194a2f6aa46c4710a7a451aa45c187038552260978314a62b0d6c98a83429f7f0dc41b98fbea90f0d6c19f543b86b2269267cccef0a7a33e29b1d43b13de14f44f244eda6c613b2a42c9f7290714c44f64fc19f820dc41bb8fcc9f8341841b98fc08d2b018c34a548186be3052a3fc50123c151f6669844b19d51bbe37787a09bd737ac137826b04b23732552d413154a0ccc4af547b8206041432454799572)) (q (ReplayFast.packedGroup 6 0x17d45b4497f8bea25fa0f8c1af008215540f84c1d983a0d6461e4fb3991a0d6461d44c586ba0d7c60d44bb86ba3072259c4bb09661922260c4c1098a4532790d43b137126064c08242944b28946db816b1e4128960bf8fb294430d7c60c4981a6a60a3a4bcc95b13c125264a48979144a046c5104979822e046459a49499302252408e89789e1705e40b58f1a8833450c78584191c75450e20e84151c71411e07091eb08ad3fd61328ae89ed710cc2ab83d908b13d6612b80789e97015c0a24457882a115a77bc04d010d3b2e221879499a30e2c1d84cb5996a3fd41378dbc996b098c1328dda903b20747a54a6786a607641a6495792ae299c08d8a3692b7256c9f58a3a985b327c6164ca98c8a177c9b047778eee198a281c46d2286140a64fcc9f03da079c5054c9f95aa079450b4c2d92de258c0f58946834704340d1477d8bee2d123bbc777208e1df252acc2906b231a2528cc2d06b231d23bec65b21f6152c28e94a88eef19a42af877d0c4e182c2fd852f2696152c2a281e10a3a146c26c84fd1d962944326866d0f3e1ccc3bb8ca71962334488947778c9a19b43cf87330eee0df452a4b518bea2d4252acc451882312c9e48c428eef193433687a50ebe1e7ca5f877694a332a465a8c9f074e332a3bbc64d0cda1e8432687770a3e296a3bbc56914a21ddc28f8a528eef11ac3bb4a518a3e29523bbc7330f12121417883a7192e29443f0877717713b2e65185f5199d3346a018cc29013202499c4cc59d964cac9764cb5998a32d46688ca90f5311aca2b84848efb18b43348f590efa03bc026956901091df63348f59092a189c3058ef70efa3dac3d483db07c63d64aaf83211ba93dae91a86270c163bdc3be8f6b07c60f6c6c94f6ba46a189c3058ef70efa3dac1ee8d98a46b19a40ef84b924691ea63d486270c5a182c77b877d0cd23d64aa98f6b07ba0c7c6fc86d505ca51c27b5c6691eb2554c3d486630cb63dac06592358abe152a7b5c0d10daa077c7b54f598c4e182c77b877d1eb216dc84190a107ae386a841c3dd07a238127acc62d0c4e182c77b877d0cd21ea4077866321064bcc04286d5030a3d62841c62d01de006406886d503be3d668418f6b07a23d6418f907a9ed7422418f8f6aa1070f541ed9075063e3d5277bd275079a1314333477d8c4e182c77b92410f1a383c91a877d09f613e427a955f0a9640dc0ef83211ec51df677b87a90c4e18b4920878d1c1e48d4aa98fdd21661df430585fb0a5e420c06882e32aa2557c33190370cb605e412b955aaaa7006401595530761420e77b81df03c2420a920cef7216618b4077956701160214170801b228a4904841d083063e3d8aab3d567212a19a4ab4d5692ac9559e1f290b7030a13ec27a95639ec6152c0f0831f21053bde31687a92a8e558c07780d10daa077c0ed8ef72ad6559cab4c66909f25582ab3d56907ce559c8395569aad241f2ab5d5650cd13bde07790ef010a012402686630c820c4c8d581c31dee559c1f39569863e3d72ab3c31f1ea1559627d84f50a89558e313860b0f1a558c70483e71bf612542af955f1ba655842a48d7f03be37c41938d90aac7189c305923507ea12542af955f206255842a48d7f03be41f41938f5caac314741d5555f848a557600e80310761556e4b9896912d625dc326846b0cda44148a354b39c320f8c85850478ac219a23d4c663208e148c82386690ac618f4012955b082217ac82392ff002e18b495b8659019e01ac010801709ee13eca598525027e0be43d493350911556e28c904780d6009400b84a300b6198c32c865b2ab623bc1a883af208e48d4aae84a71efd557648488d30896241c1d185bf2141556e02d865b0a3a23fa965c46d0232121a76ec09701364b2a6b8cd711db9556628d80270032147c09f5557a24a1422aaad29125cd4b7632086450b653dd604e809b24f648a42f44ee18b760f8c91a4ed3a5ba3b4a73ace751eea06c47705553819a554628d84f709e2151aaa7c5891c213b6e0d88e768913122476d554d8cd2061c3b1c7630cc5552e715857d1c69552628c854aa473031c91c55478b764bcc3315545813a026c2f5554385620bb2948c09b01324a42aa0c4750a2d54fe0b38db2860b00c40178304aa7b087ca44553b856203ac0595539a1fe44e402a9520aa6f16e490185e4aa6b34a42fb8b7aaa6717bc69555318bee2a3aa97c5ef182154b62fb8978aa5715540e681f2aa532fc42288bbc931b26542fa898caa4f17bc4ef552585060dfa03bd1e500ed497e214925ea90b09141424cdb8bde17c466d49d7823a29ca4a7c991129e04744eb5363a6c652144ff515d81ce4572a91c56f0bcd548614c829b0451547e16b82b2aa3b08fc104830eaa3712dc9015217803a485aa8cc2fd061d52b60ed94acaa2f11d4a50551580ba017c0318d90aa27073c0e38d86a37353fc12f91b88c73193c31c8670aa2311ac32791970a6e136c31c54b38a3214940d2511fa22611ac88f45158a2a0d4a9bdc56f296540560d981ad1cb93fde2c494e0983b32441af8c1c9dd711049bd4ee99dd209ac13282591fcd3ba6774824b04ba4052774cff704a23fd2771c5d90cd139f677181b1035a39f2771ce6503663df276dcedb1c6d3b5676a8e2c9dbb38f476e81af1dd53b6676c81af1dcd3b6e77481af1db53b5676a81af1dc5) (q (ReplayFast.packedGroup 6 0x24c02e80f31c76034c06583dd249e129ca86849f1c7e1a0434487610e5e0b04721860d0c1e47642a5559580620f2aac9c431086610d471c8e371c7e1304a71559182be05948dbc1551c49468e15a82a1237246dc8d1558fa1b6435471b85830b3e0f0cac6c3e31c81562e2638e3ea1d710d4875558983c25526aa4854c8d470c84716400f801e08ea004c72b0e4e1a8c00455878b460f2a8f7c06523dd56162aa8cb0ab07072c15c8760a3cb0f8c13783bf23ca01e29d7c093057e460a8f1c2b7057a38c48f18e2ea62315842a551f7a2f238e28b7d3331c4d1c7e1e483cd003e501c04342cf80c610c404a80e50e3e0f441ec93111c6a38f471f804d241a38c4a82921123061d8434991810d761b7438e916f2afa11441bb82d1059e094412e829f1c5a47dc7155211838a07240e38e251c4e061425c810702ad1c7e072838700c610c404a95831c625414908871f2306072c0e681c9038e38cc71f8e25275e389a8d9ce3d030a46ca9d7c431081213fc9d785251afd560eac18e3f241a4aac71a80ef050603941c384312b0a0efc38691810e3a1cac9ab845508ae13fc2a7860f05de35fc1be5585888a1004906842f255603bc141858321da021c56f8e2b003a092c1208e2cab07483495580e50862155422a872b2302406425384a11c4a38f40c29316a42310c41c39181077e160c0728063012a54149088e3f039a1d8439387912b03183c30a957f8c1a390a908d1812032127c90881c927c7071c71292951c4d4846a828431070e46041df85832032127c0728063012a1d8434986bb0dba1c749088e2b221643b4abe80cb0a9e0ddcabb85471c5a13fc1288403089e0b42908d50500c6025421880e50ec21b741c39181077e160c1bb825d22ba0b44abf8e42a2df10c404a86dd221638ac9f18e371c5256048b7854f260e022c71a80cb07a24d5c80c84ff24214f8e93a85830b464f8aac0d10b1c5610c404a87270dba45bc9838e3525560f4422a516faa0a091c13d916f1c5a390c1bb958111f14c4604a83db1c820f4471a920d1c62541471480e50866018c0e687612621541615a82b7057638bc7168e43040e09eca8253119c5215540e6809507a238d41ed8e41241a38c402680e508661aec36e957d0112442c123827b22de38ac7168e4303ee0ddc15b93112b030b442c1957f8c1e1832abec15f2af70ddc0f952c79c4a061471e40e79c62097c07382bb0b9e185496382cd054238ba36dc6db08b1478625391e0a4b7099c01d925aaaf307fc715929d041700c410582092af2081c10880f101de38c415582071c5e0a8471e8e3b1c52155c01883c9079613042d185651c82098454e557989660f229f3c6d527cd55de0ff8273048150ee124859b0b161c4c8b0930ca807038403a53e581ce186c22c516fa80650ec6ac46db87ba11043bf91d107861b6c71c853922de38fa94fc5851c6a552c1ea929f27ca1732abac1671c5124d60498934aae707140e681c91c7e38942b095718972152aab5d1df1c5d537612a824904a639047158d590ef2480471d477984a2185407382c50b161104ab5956f0dc21de4a6e82ccaadf162c22091810d9a0efc009930aaad7492c720956b1ab20a0402583d9011255b671e81852aa155ae07382c504a655a61ee8eea8017038c0e6800aa453078403280f123be1b5404e95471c82187c914556781c638a2aafce290392389426392948017184c2c38255056e557c005823b0da61c0c302555f856e018434c87550c09556e0e68e28aaa7131c901555186423892a7ac3271c493d3e0e481c71c4a389c2958f4ea2df10ccaa887790e36460439383bf22de0e0c20994f51c69554615d861508661812a7ad3030a26513e71391cf838e38a236dc3871c720e0c71a8011001a0e0415d861501ce10cc031869b018a1a648e7872f0e0645c436d841308b2153c30285830b1638b4a7a8e3f26064cfc27f8e27209e066c715833b052a38bc86e92c7053e091ca2754f58c2a1e44714545784be38aa925c26b0c2a0aec073924b059a161421994570ef25372a2bc6150576039c92582cd0b0a0f6c3b985f70b9947de13991f6a4970aec36e871b2495173e7188615048e039c1ee943b1c82173c3898687253e001c03a45cf8b0a1dd42e7543b8576039c12383dd1dd638b430a843304ea38ac01d80750d0e1a24372872f059a17e48b754038576185412380e704f60a047168e2b0b164c3436686e126570b443bdc3771c510ee60ee83b902b6055425c801b1c7a0f641f08e3b21be35621dcc09103ba019c3bd8d59030a38f471483d907a60f7c0e38e3b1c6a3904078920122aa48348ef8e2b048e09ec7188e2f054238b415b80e322da1b441dc86dc8ef7077403683e107ae0f7471e8e351c7612e42b090bf0a8e006c01787538a3a0eba2a0ce4301e20f24870849f098e12f42c18e3f08864cac71982c70cd60754303877b0ea615042a7866108cd4cae0ee80f100ce4cac9f5ce412793551c068532b9c860774078806723be38bc16083c9098e38fc22190e10b06168c9008e2d1c56181412594f50ef14bb6aa386110c2638ec3c28e30a483501c1e5459b8b160e0c22083c48b2b166c2ca5235a46a38041ee909ca46b0f441eb8e16a3d7015409f4c3b9876280a8a1c985187b17e44e84b698bee2da261dca871a1a30eca608d3e96d3) (ReplayFast.packedGroup 6 0x5341608d5904e609ec11e815f23e638d40be8e3d02ce38940ee8e331c560a542be8e36858305e411e42958b5e09c625e83cc847b05340e282951c6209dc6ac823d25f601741388e331c7e1a1434186c11c5203741b981f30e1a54ac2a78e251c76075c71380910596188c72182c10886460a165c0cb08cd0a56ab382ca847b47c4350814d038a07740ec92ad1c4a4a9471b823d029e390c14a833c85971dec8f886a1029a071416586e10dc61a0c36082711ab209ec7148e4103e6181c2e68e368c0f153c71482c9038a032c9568e3306f21c6c71f85550c0e1a5c71d471b83be562a303c0631c5210fc2a992fd1c7a1efc18f81851c4917362a7814d04f639048f8871b2a1a160c2d785cd1c8608f471281dd03be38cc71f866b08860aec30342cb8592053498893af059638dc8f28e2b051e168c86a8e2f056a471a8f2c1ff04ea0cf472087951c850b2e9d78d5904e21a0c02e91f10d42053498881c5255a38cc15c82cb28fe09d49a98e410b064bec71f843f230600348f2547f85720b248f8871b029a38ac14782a1063e38bc71290d503be160c2cf8e3f1c8619aca6d53afa3e21a840a6931104f609cc7148e411c561e54721916d1c5e436c71b8063255a38cc2f08e39012a10e4ac152ad838a07740ec81e11c4a4a949568e3ea3e3053498881c50d021aec36e82711ab209dc1398e291c6238ac1bb80e303e6153c8f890d51c5e45b615a82a122d947c6988814d04f6390413b8e311c520ddc07187951c86160c2d785ad1c6e17343c794ef1c6638bc0ee81d903c24c4c7128e271c7e38e4253947e8b9b032c307861b0b991e5615d879484e305341388e4104f209d47188e2b01be53fa138c14d262247c471882711c5600ec92ad3591c5147c60a680df24aa543ca7f8e3507ee0f8c7158e3d1c6e4d4c2d7868d1c8612f411e8e24852738d48728e36829b05348f88d58829b38a40bc959b029a38a406e805d03be38fc0eb8e2703ba38cc98881c5019601c434086870d064624372823f29ce07d40ff8e2f1c560dd49d782931c62110c21a829f05d6390c3118e3aab3700ec3c18e2a829b08fc065801d010e38a47128d59262203740b2814d1c8608fc0ff8e2b007601c434086a10e1a07140ec8295254a053a0a6d311029947c606591f0a623091c11f801d0196021c988551b84d638c29f3c4411c854c466ac823f03fe567a97dc1df03c21c34712529d82fa38a28ecce3d02f638a28eac16b1c493b2e2208443087a38dc33dce3f2a3638e21d9c4a7078508f6123870d03b207847148e271c7e08f404881650cf6356211ec1d903c2389c71f80910cf6356416083b3047a3b2a33dc44304f609dc7208e310576184c071837725f61b9416843b383c238fc22181d91c4e02440e28d5901ba0b0483583b31c6d0b0615d867b2b350536065823f29ce090c0ff8e2f1c56024c160870d047a05346ac4ecb83fe38aa3cac61305a11c3618f8e328cf7356405c82c7057638cc71881dd03b207847148e25254a38fc0b28e851c5600ec13380710d021a843c092af093e38dc0c4868d1c6a552c1f789c4876702441d98691093e00f43468e3480ef16141f18077078508f60f08e291d9638fa0a6c23d253900561038e2f012607fc7158e252b42129c71f81e1093e07d42c1806d052a390c220814d0cf638e400a8e3b01e638a4718825f0f2919ee103820903c252742899360829b00a48ea4015870e018c01d91d10cf61c340a68014852b081c71781ff1c5600a401191d90b5e0a549f38e36a3b3081c71781ff1c56127c018802900460f3c71b84a7094a38fc71e86d503c2476498880f4ab43081c71781ff1c56127c018802900460b04721949f0daa38fc2538e370b5e0f3aa4fc2c11c860ad4718829523b10d1e1f180c3017201a4aa38387068e160c12190d5048a4d4c1238e2f005a38ac15a803b1c6201d4340870b077a127c92d8e25094e476492ec6d51c7d496e0ee815c868f02e41a38e311d0a496c715434787c60e1c06183bf0e2a1a2405c9547056a4974a878e2f006a081c86a85ad0b4e05ac7129195293e0d1aacfc2631c5554ae07081792a5556762cf860cab37390413c8e30a53f38d41c1929eab3309dc13d8e3124963902acbd1f51c6115f6714837306ae390413283d50afa2ba4625827706f1562e18f8e24a1c3562c870559589b219a2ac5c01f010d52561da8e388eeb0f2c1c48e348b9b119c71d4295812616bc71b80630b3e390406980cb018e0a546ac80f123de38ec7148e310866186c15a82a104c245f416681cd0dce38fc39792111ed638f214ac5af1c6e167c72080d300760f8c13380750d0246242e682951c6117360798e3b0b9a10cc21b8e370b5e390a2e6ce2901e638ec06980cb0076160c04985cd1c6e0f7492b9403093e1a143608775017e0afc1608e331c86169c2d693e31c4a05942538e3f228a152c1b7854f03e54f8e0ae810929291dd602e879527c61d822e6ce2901e638ec069803b00ba024c2d785a31c86390416083f50f2a1d84a018e25039a562c2c182110d021a1c8b587752b2638b42d785a31c86390413383f50c221734346954aab2707e415e824d0475554e0798e3b086210cc21a8e391c6e554c71f51d981e638ec1908e2d23b2564c12251d9864238b48ec8e372a1b565412251d99c5203bc6ac81650392))))) (q (q (q (ReplayFast.packedGroup 6 0x53406880d30b6a38cc05f8e2d020e389c05c80f7087243dc71f91cf07730184048869929c245841dc50f780c202440e880c522e20db419d92d68b2b009c05f8e2d0216042401791011c82165487b8e368b2b009c0a680bf1c5a165472194dd1c6247bc8eb45958212042c01380bf1c5a440472085950c1a18841288e30a3af095c6ac5101829a095412d8e3123de356233cc021004e05348eb45b5817e16c618e8e2c8b530424083802f0886110471f8e37221e0f222ccc441048e56646ac85cf07ba09e433c85851c8102fe0858109005a091405f8e37081316a42d88648858f390c2208063076e091c04885b504f638a47188e41038e0ddc07186990dca1e5205fc10b021200b4122853f1c8608fc0108027029a034405f8d592b3203c471d40bf804e00840a680d101a6042c084802d048a14fc721844100c608fc1238583020e389c04880b9017e473c33c915b07c600ec72082751c5502fe29f8e430882160c048814d02be056c32e86490b3239041f1867903a238fc25c91d8817300b420482c71c86091405c8e250212042c29f40b9804e00840a682c71c8600b4204824501a2167c720860b047e478c71b80bf01ee02e40618d5902d61d4e0a692af029e38fc24f84a50a9638f42b080f50d4f0b7c88040c384ee03c40408e291c6238ec0b3861b07b6272205cc027004205341638e43005a102412280d10b3e39042c191e31c6e030c05c802f00361a9c35287150d0a48ec1ed83bf07660f0c1c18e3f093e38d43a9854ca47738ec07980f11c5238c46ac816507c6543a8f1c4092476390c163c2c723c638ca91dc02d0679478e0138021029a0344204802d057638c411f82df28e11d5e7428e2a8a7f169ca5b44099c5a0af471782c31c6648ec1a5802f004e008400d9415058a390c01685df081238fcac48479273a132408844099c5a0af471782c51c86178471c82c31c6648ec1a58e270676008471491e31c76030c05f80f7005e155428092d70d5e1c843ab84090a7e0e1c24f83c91c6d48ee71682b71c62053401382c31c66008406882bd1c5e00b414e82db06d1478e0a691e2a45318f42f251f18bc238ba8f2c1c91c511e1621b8441087a38ec71b8e39013a1e1280dc03b048e15040a682791c82551c1fa807523ba1a1416f86c120364404712501b9c5205e42a0814d28e238cc0e583732a56406c0f98e3f1c7a153cab85101863e23e6a388e328e4f38a471e8557088a1e2c718852f039a159421a85410e4e0e441da92370b0616bc7208e2d07e222fc47c4727888a38e43938e2d0b5e0f2c1c48e35085e4aac1f28c9a8e4f025421a854100c20adc47c92bb0b061c9c1e583891c6a4aac1f284548f1705348f780192a8e1e2c72046cfaa8e39021efce2d03ee38dc98586cf0da61b348b086a50e2a0f7c8808e3f0942129c96351019c5a057c1558e3b2ada15047168e3703ee4c2c369872f1c5244047b586150c2238c49068e4087bf1104162858b02be0184714859b078a0f0c71a800d002201341ef8e3f055638ec2a083d90d32484471e43df82be38a40e692af2306389406980e3030a021c7188e3d05060f7c72051c781e60a0c0a6923ca30b03740bd80728b6b0a0c13b85b4a2db05342c1916d1c5a45f613c8746a2db160c2c5957ea1bf0534141923923dd22be4578f3f84ba38aa457d2c104a238b238fc6a31c491c2604e8697829a0342155c0451c6e38a407882ab1c7a48442b084670d2e48043128e2b1c62097471486251c62038c30f8e43057611049008e2b0c1e03c40318065029a477c7178093054245f234bc0f1058301940a693ea855703c4032814d27d603c4032814d055638c4141923a8557480471580f1008a38dc1559155048e09ec71682c11c5207dc032814d26161b3437085cda2da55aa155c0451c6e38d41e982c9240238ac0788065029a09742e691df04f638bc15582a11525173671691010583390c91482c0808b05342e6801f008a390420c80f121be1a5c38f818c8833007c3c58e312a0a38a407183911c7202541c48e35005e053471d842f083210c43848e3d0aae0f9422a88af0e4e1d840e492091c491c26a828e2901c649d4908859d0b46390c716861500c21d841bb8251230901162e683911c7202541c48e35070200ac714814d1e7e38ec217841908620f9c4dd8045242247bc4578e3b0a820194718861b04d64bf456f8e3301021b52022ce3b07ce15042dd8e291c7a155c22a872b0e12011471590ef1c62186c3168ca09e7f053407886971e7e389438fc4c70e3d3cfe2e6814d0d2e03c400f80850dc705240c64697896e158479f851d0a8d173671483cb0792127c25b84c71c7a38942e68e2d0b5e168c7218e412a8e1c6c34b86e31c751a5e21b86968e37053415d86068dc73904aa3814d01e2477234bc1c900be15042ab861107e2002422c4607a3de38c2127c24f04aa38ac8778e308b9b0f2426395508afb127c1e4454181ca38a214ac2570ce905360a682951c4905360a68e2d03ba0b0618e8e32852b0534351423d8c46119a0a6ce29047a05340e282c11ab209ec13b81671c8238c4712837701c607740eb81df1c660de47138e3f01220a5471d84350c364bf431688a0852b08f40a682c11ab2059c71282771c6209ec720827302be4c4406591f3010a007c14a8e430c264a7c2a08e36852b) (ReplayFast.packedGroup 6 0x117412e90cb1c5511761bf8acc83df38a41678e39076e07bc8c091f51c62130471a845d0b0622bc1c244c180ca01cc02694a303fe3cfc1c2445d88660f448ed41ef88ba38a41678e392b2e1afc71481851c4a07240af843300c6150403982bb06ee55f48c181ef0aaa02440d5916f1c7d1176acc8433262e022422f8e31003a1c4c15d861504821d542c18604870b38dc714845d1c5a1de42c58e2b261a1b34370838488bb492c7208e29059e38e404e86150576019421980630a820534acc845d0dc21b948c0845f030a38940e483770d3220b49eb881488bf10cc98380891c6a00741e883830482160c1df445d9c520e161bb9298817711640a6845d22fa1b3a03ac07501760f3a03ac03100ea091c1204075871238d401e83911c7249d471e83f30a820e1403a445d829a477422cd2c51c5603cc71d901b0485108685f8e3e881307d48d18e2e880b00ec8c28e2882db094cab38073029a1a0c03c815f02aa05b21dcc3892ace4f9422c8e410c2a48dc72143b39c6a00f41f982532b02411ca4a43858d021c1421890e51c6a4aac1c28404870f0e542f2429387c20fb414942bf876a179213bc59f0e8d066e720861f2b3a38b41908e25033601cc0a6827709ea057213bc073029a05520cdc61f033603c4ace8e2d00e605340c88321236d066e30f81108317019caa8414f81e60446232852308cd043e02e90d526a638bc7158093057e00ec8ad40f7a2a2389a05cc1cd257501de05c8077017f00ac04e95471c72390421c92371c6d02e603486a280ef1c347148d59064238b40a680b90a9601dc99f8e39087238dc2d780bb8982091203bc14d254a389c90c8076817338a46ac8165029205342b0845d08be38f40c5860d0b5e16b42cf8e371e2610e425289bf1c72545c26940778182152c6bf849f09fe1aac3c04073829a009c010802f017638dc0888e2700e610fc21c84331c7e38e471d85130822117499f4073817e389435181111c4e043c086802d017201cc07b8679017638dc05f8e2500ee35649278e2880e702fc712814b01ee0444713810f021a00b40398d5900ee02e6721853f048901de05d8e37005a566411f4073817638dc05f8e25093e03dc33c80b9005a01cc8f2814e80e702ec71b83dd00ee38fc0888e27005e053404a80011c7201cc28984110d12151c209872f0a9e11520a7c05f0d361a4438a8007048a160c3bf40f780ee38fc33c81111c4e02ec71b80bf1c4a017c05c802f0042009c016814d1c7638a406881c901e235640b280f7093e129471e85610a8e13fc2898e39012a0e1c34986910e3a00f401d84031c6a38ac209904e81ef01dc71f81111c4e02ec71b80bf1c4a02e407b870f0d2a02541eb8e391c6a144c21040778222389c087810d017638dc05f8e25005a129c0a78e2d048a08fc29f82471c86066cab38e311d0a09e413b8e2b1c82356401d816b00ed066e0888e270336464c7178093017e38940e980bb1c6e129c05c80f72aea1c3a163c5831071096e2c594dd039f4994a6f83c4822302fc71286a3022200b41224111805a08fc12d8e31032619e405f8e25039e024405d8e3700be02e41d98e4302220b1c22082751ab21d84715868102d653fa1d9c3b31c7619e405f8e25039e02ec71b80f70042009c0a6859f1c820344714923b01e21a046ac86a102ca1d4a1d9c24704b638c40cd86790b0602fc71281cf012202ec71b805f017210cc2cc86990d36390c37287150b3e39041ed861b07660b4471f836f2289096e016825b1c7608fc74282771c56406c6ac425b8042009c0a691ec822352e496e85b30c8604420cdc3b91c6502ee05f8e2500be02ec2d0814f1c5a066c71381cf0172024433c86990eaa168c72085af1c86160c0a692ed0c09066e086810f0811053e05f95508177053c05d8d590042009c0a680d101e2011471d84351c7d053e71480bf02ce389205dc0bf1c4a053c0b580ba829f16840168247029a08fc716825b04a63904718859d0f0a390a05dc57d017603042d08583017e389405c80f7005e01e41e4849f029e1a940028e2d0b5e168c7218e411d96066a2bec02f01ee030405f8e250d021a842be814e8b4302fc712802d048a1a8a2cac04502d238a21dcc0bf2b15066e1fb8e3c821745dc8e68583007a1dd205fce290b4a390c2d481071c4e071c0cd8e37005e488405f8e2d00c2041c71380910172009c010814d01a2034c34c8755033638dc3548e390b4a390c2ca810b021200bc49a8e2f0bc6181432492ed09963904117c5a1079d066e2d28e430b2a009c010814d01a2034c2da8e33017e38b403081071c4e024405c80f70b16110471481c7018a1a641dc9265045e45c43aa8e3f00260f14304853d2432066a354c5a51c8610f40138021029a034406985b51c6602fc7168061020e389c0488109017203dc3548e370dbe443c1b68e3f067607448b392d68dbf1694721843d004e00840a680d101a616d471980bf1c5a041c71380b901ee43dcaa48e3e8d53169472180bf1c5a162c8e745a5829a16d47198107021604242d28ca90c9116962d2860d0c1e053408381090b6a38cc8eb8e390b2a009c01080d101a6389c05c80f706da0dac19d836f223638c416886df0d524b5c71f84c92b1116960a681070212042c2da8e3323ae38e42c185a5239e38da8ebc5e126c1473e2ca80270042)) (q (ReplayFast.packedGroup 6 0x98471481f50e5a1b943c78e332ace0adc168836f28e105f606180091c821e2c718804501e238ec30d95771c5a0adc12a81f50e5a1b940be41f581860024720878b1c6201140788e3b0c36559c10683ca81870024720800b1c861e2c718804501e238ec30d95672a8e019403985830b5e38b415b825501861b8437386cd0e5e08ec0fa81f71c56012c019820d87120e4471a8e3907ce115a061c00b1c861e2c71880091c8216bc7168255056e01140788e3b0c3605f2005c0091c82002c2c185871c5a030cabb8e2a81870024720800b0b0a38dc2c38e2d0b060044061820b84160902061c0091c82004400585830b0a438471b408185420b32005c0811c760024720800b1c6e00448aa8e3507aa00448aa80f10012390490f8e2b2a963fd2040c00b1c6e0024720924b1c6203bc308801121de3bdc7158265253d002e0048e410016546c00580091c82551c0a680ef23ba093c716400b8022002c7169579002208fa005c0811c7e110c0048e412a8e38a40a6800b0c0d02067148081038e557c713408180123904aa3871b010238c4ab3861302fa01840048e412a8e019403986e10dba1b34931823b261a38e40fa8e2b0722012c0194011802238c4040c0091c82551c22e404580120b02008c0111c76053403280f100124faa008d567048e002472095471c5201940088e2d06ee083471281c902ce011471b831f0492030c719855501024972022c0091c82186cab38e29008a07cc36186e529de1e5471790db1c8501167148555008a38fa061c0111c5a38a41068e2502ce07241bb956700123904aa3806507b60c7c71982490aaa38fc36a80c324f6269a124c3db086607cc36293e4841b01cc0a6815509de38a40088e2d06ee09cc71580091c82186cab3824702be061471e83f1041a38dc7b5872b0e5a1bd43b986e50672174410b82d2841b00247208e3d07e2111471480451c7e159421a81cd0e4e22fc45d915d1c8500460048e410c36091c7148073029a0adc0088e2509de05a471b817d0dce1cbc9878e3d07e21e449048e3e83df12f40ab417daace4caa0b4c2b708660f6c2c493e50e564604366869e80230adcab382470012390471481c9002238dc21983db1fed004671481c9056e01840048e410c36559c123801102d238f48e08431086a19ea0b4c0111c52072415b80610012390430d956707e243ac2ca8e3e8023024471380931c5e0c9c8c98e32801305f471283df041a38ec2a08e2902fa38940e4805f097e38c4a8280091c86004471b859d246e0ed400f84191c72022471f92bb0aaa1aecabe40119c5205f47128167041a38ec71482cf1c7205f47128073029a004424f84a71c7e05a40488e272666144c292854682d30044714817d1c4a083471d8541097e38c4a8284330392017c8c1918103de05a44b2845f221638b41248e2a82d312fc718950502fa389402f8e290392083471d854108661d8435d8011094e38fc24f814d02d107be1068e3b0a8210cc0be8e2500be38a40e484bf1c6254143b086bb094e38fc24f814d07a238d49838169aafa153c2a540119c5205f4712820d1c76150425f8e312a0a10cc0e4871102d24c9c00883c50b06090c3514169841a38ec71480091c860b3c2608e38801312fc7189505041a38ec2a08e2902fa38940e4805f086e18541558e3703de38f40b48f6b094a00220f7ce37041a38ec0f78e2d29ba0e12155c20d1c7610dc25f8e312a0a1504714817d1c4a072402f816706ee011471f85550aae1b0c35d86e50ec24a6404982511c5e539c716420d841a471c718420d82fa389410682ab07bf09ec35142ab82fa03c4043801f2b0e1c7a106d5052ace16ec0cd8e4302fa38947148167055638fc22181c91c6e0f7c253801d009a1c4471a859b070638b41e2827b0b0609020bec5bb077a127c1068e3b2402066c7158e4302fa38f40c284bd262e3fe48f98e371c6209ec71a943b1c5905f61068e3b077a03c42648e3f099648047158e2900ca05340be8553238e38c412e85570d861b942e64557aace55ea1efc5bb0336390c9008e2b01e20214043824704f60f7a264ce29055612e426444cb9c52073471f9211055613260be8e3c841b0ef47148073029a08340e681cb038e38fc7198e27098e132471b82cf1c723d3c289841122a20d2497c420d841a437c71844bfa47211760a691ee877b01cc0a6815c841b13bca828e290a821114039814d041a38dc1bb83bd02be06140228e3f0aca10d40ae8e2906ee057c0f986bb2a0a0b2426584c308ba1d840308e2d04f64c0222ec0930122225c7178e2723260de21dece290a821114039814d02ae12f42638e3d1c7e15940be84350fb21f548b1420d9c520b3c71c807308ba38d4032804d294610cc0318541029a0ddc1de83d91c7a0614885930702ae38ac12384bf096a457c1068e2e877b38a41bb843300c613bca82854100e605341de800d0ec21aec0f9815f02a913be71480730aaa155c8d98e3e877b38a41bb82cf1c7201cc22e8e35009a0e2c21980632a0a05342779181077a14fe24f815c89df1504039814d0d7e1cac8c181f308aa22fc0af817d0826055c2778e3c88bb01cc0a6845d030a055222ec3d11c520b3c71c843300c654142a08e3d0aae05f41bb845d03e638b435f86bb04a255bc3b08e430983024c8f8445d87a238a41bb82c904f6) (ReplayFast.packedGroup 6 0x38dc25e80091ab238c40088e2d02da1afc009c3bd001a38dc2638e3f097a38f471880091ab238a40bd81cd0aa6155a006ce31002238b415b80091ab2094c1de849f008a1a04385916b001a02ec0ab823b00260f0205dc00901ea002a006c0450d0238c40088e2d056e0ef424f80091ab20f741f08e3b1c7a055c25c800d1c7d01160048d591c6200447168253077a127c00580d3008a38fc25c8e3d07c24a7403c4045856e00246ac8253087e556c00580d30012356402e81cf02ae38ec1ee8044802301cc0a6801102a901169098001008900461de80090022020671b84bd032100460af8e310016034c0048d5900221a04a7f8e2b03fe08fc12382752b1a01e2008c70b077a057c718849f001235640088e3f087e020415d82b51c86563c71740818012356471882692312002c069814d010238cc006858313024b0486a8245081238aa006c43f0e16002c06980091ab201741e2800d2ab61d82040c43f0e16002c06980091ab201740ea8761058e043a008c00900e642fa005c0111c5a55441de80c11c76020471b806b0012356400580111c5a094cab3814d23be38bc05f85830da245ac34080bb097a38f40bf9214817f042c0608e3b010238dc0048d590016004471680bf1c4a074c71f84b71c7a43941d940bf818238ec05f80811c6e0044716800b2ace00246ac84bd098e38f471f83f30aa20ed40b68e390e5611541dc92aa8183020471b806b029a03049e4819a8183020471b80c10b0605f2060c0c11c72390c0408e37029a01ac08591df1c5e004471681fb017e002c15b80091ab2094c03986d10d961b4c36b871d0e060a5c302833b0c1e1194209840709fe065c07b410b810238dc05f806b0016004471682b7001235641299567029a042c49a956a8217002c0088e2d056e559c0608e39012a00246ac805d017e020471b82530216160c87283cd052638d471e803d097a47548ad40c1829a020471b806b22f102fe0a680811c6e01ac05f8e43087a47da05fc0c11c7e004471681ef29ea38cc0408e3700d602fc36a40c1810238dc035814d018107be0408e3700d601cc0a6815d098e38fc060c43b23ed0206039814d010203040f74081802238b40408e3b02ae00246ac800b04a60adc0fa95670cea0f8471e95731c5107d6039814d03df02ec29f81ee82af162c0ab41ef8176019c0f784390e1238e20f7c0811c76002c0088e2d056e00246ac82532ace073c12d81578b12066c72140bb80221c7a040c00b002238b415b80091ab2094cab3814d07ba10cc0408e2f013603440338e2523ca1e9c02e876124261a040a580788103020471980bb23ca38949058099289d039e28681a4817700447168093086600246ac83dd00160adc129956700ba01cc0a6876124261a0424f807902be052c0ab8e24810316c4008c069029a45e471c80111c7601a40a6840123be0344aa3819b0bd10046034814d27d6002c16480091ab2004471b80810b06167c72185cf0576185405d82692ace00246ac8045006a001c01d877f1c561c4c0ff86e504520a7c16640bb8c2a10cc0048d5907ba559c34086890e161cbc36d4081802238dc00582c9258238ac0048d5904be00ec02286870dca039c72195672b3a183c04090d51c5d020615a80808023168ca86400b80123564718800b1c8207d40088e2d0b4602ea008c0091ab2095c71881f500d605348fb81f71c6200440f781f500d6002c720814d0802034441485970b3a17b20fbce3103ea01ac0a691de83df07dc71d8e3103ea01ac008800b1c8200246ac814d048e09fc13c8e2b1c5a07bc340916b2b2655aa0f7c0091ab200ec2a08073029a500c8dd83f302be05ac0f78e3c83ef38c400581f71c8107d60058e4103ea07de312811083eb38dc008814d1c7607d471c81f71c5e026c8ef91dd1c5a00246ac91d10e2a1a241ee854105f23d620fbc29103ea38e471b8e3b001639040a681f71c5a09e482982770bd907de00880091ab24744389916104ae1b420face3b029a02748ee8e2d1c6e00440fa8e4323e210cc0048d5907ba150415e829483eb00246ac82c504ae00246ac85412ad1062e29083aa82d3002492a8d58808b0f74a0140118b0605340088169008a38da0b4c00b02d20b840c541ef83de3892008c0111c5a160c0058e41029a07d43108e43008a162c71b41f5801639040b4827f029a07d471b806b23be550a0fac00b031745b47204169802238b42c1800b1c8205a43108e430b1638dc0bec14d008905a600585830bb63902061c6c70d0d011603580d100560f2a008c5830016390413c814d0e8d002e0058069031638b2005d5470d2d002602280091c8203bc718826b02fa002c72181691c5a16b42d380091c8203bc71880f11c76030c71b83db0866160c0a680111c4a13bc9f2872b23020f0c24f93e2802305f40b48e2d01e238ec0778e3101a6160c0618e37002200247208e2903ea0ad4a738e2e83eb07241ed843300c607d43858761001a0efa0fac61b237d05a60618e37001239040788e3b07b610cc0778e3101a605f42c195471c52440415b81f502d105f60618e3700123904aa38e2902fa38b42c4804501a603bc07891011c6238ec0b482b708660f6c0fac4ef116253820bec0110485030e0088045018605f471581f5041638b20fac0091c821e2c718804501e238ec30d817d1c56))) (q (q (ReplayFast.packedGroup 6 0x3eca22bcba306b62ec20d3c10924b5043608681a688ab11c429e84a888870d7c8cb444186be44f221ec4dd0e710a56196829484db1764136443b8c9e4f8221cc3db210508f6079823c88630a94a0f4421854e44fa20cc1870f31105e16e82ac830306048bd4409811e397a0d4c1d70351101e076925e880b10fc83544038cb24e3a1efccaf198214dc65d43c5887610542aa93570e521e4a1e1c1d923bd039e0ed8101037a039a03bc077246a0f841ec83d31bfd01de03b83c307da0f9470443c3a11e0fcc6fd407780ee42420cdc63d0c8a066a1e0c53726850efe32d944a870b17141c243bd918e52fa1dcc5c90cae0eec2b482350b210ea62b4856d07510ece16f837e82ef06540bb43898a664d0a1c2c657077624921bad11d09590d1e2e28235206d01de03b90ae8683350c0ca8a8c86774cb47b842f58c1a1792169c4ed285e329c4ec84e519dd0b3e26980ff28e50b3617a830a858f51bc18742c189ee19a215dc5670c5e4b7c2f342b586b6465a155d1b1044d0a5e2bb85ea82ff0dcc6d8417d82fe05f214ac33128710a4ea268cab0746336213bc433249d05960b281c9230d09ce25c94f684db0b6431442678b3e090a107c6530e7a1da410742618f3e1bec3a485050681097e6ff84171bf908369778f5283ff07fc1068af884b70cd419889a6808700dc02080431b81095692483c8849f0074016813e84932f0c11dcbb9074e2eea106d2c303fe0e84574420b80ae48720ffd24d258507ee4ab81fb023204744cb41fb93ba045c5f141f98546012c13e92b3227246ba0fbc43f094e0f120fac35906be31420f7c105276d075608081a483a7013c9e641cf85fe05620cdd249079d06662fc85f516fd065ea948bea82ff096465a417d996a095c1258dca82f700c414e416d830e35d20b4c02d003608a20abc04b0111053614c82b0821f36ec2aa8e228217182c47840f799f20c4a07ac02f003e04f206dc0db0232046c51c40db94d2045c5f240c181823b440ba8d928183058c0b58d7c817f14c469840bb9a3214dc69a40b39a6e50f46a140a381463c8c0b58db8814705e40b38d9681030eec2c94077a46a0fa4705407581e6119a039d50b144901160f0854a802b0a642f54013844604ec1894011861e0c54081804f038202cc293813e801f0404992400d9e420d741af899c800f10d406d84170a02066435791710e421a3c20180070145002e0ec81c2801303949224003801a389438680bb1c5a00347128003001600247428e2b293e38bc35394e6801302ec71680091ab2000c0058e3101ea0aec15a800f1c8638bc71b819b21aa0d1c2dd85ad262638e2007c003056a38bc15d8e43056e436c7164003800601d471880091ab2094c00a8e2c800700440048075001603d40098e391c5201dc71b800d1c4a35640398e2d00061a04350916b24060ed424f8583001e1e02009c00d1c4a002421e843b0089000e71480731c5a003471280091ab2059403a800b1c62004403b8e3701a601c400980031c6a43943468583093e5424352878080e7003471280091ab2059403a8e31002201dc71b800b01a601cc71581ff260a0cf47208e431d96020471e86e107ee46d2039c00d1c4a00246ac816500ea38c400580d3029a53fc340868723121b9405f8e2f06ea01cc71940bf8d0e1b9403a8e31002201dc71b800b01a6435486d85a31c86390430987950f1e0dbc47c401580ea38c400880091ab20054a2b407580220034712800b01e638ec35180771c6e00246ac8435086e38fc72185af00e9020600580d30ef61e5203bc00d1c4a00242198441087e38ec022ce4300ee38fa00ac1ff001235641238241002a38c41368e41260a167c9f38e36802b002c0a680f30f0a38ec72184330b5e38da008c011017638b40228247001a389400580d30012356411f82430f0638ac12f82671c62390407985a31c7638a471b8015249d01160068e25001235640b5800d1c4a4794022407383f2468a022c011017638b403980811c62002c06980091ab201748ad8035007a00ec0228e3480e701cc0a68093012a02447178e391c4e0d2c287915081770034aa84081801a38940058e29039203cc71d80d30012356402e876122b61a04001803d00f21c3c71a83dd093e1a3471b40459c5607fc00580c9018e00246ac8073048a08fc2c1803329460e2471c82751c6e1e5c72040138012356401e8168802338ccac5800d801235647148179001a0ef400580091ab2004471684590cba004a008c14d00e605541de800901020044385800b001a38a40798e3b077a127c06980091ab201cc1ee8433257e40647218e390bc238bc15e8695039a1082009c14d00e60554008870b001600340798e3b077a127c0048d5908b23a142c18e2b0076004c98084c31c6e554c9534013801600246ac800d08b2160c0798e3b077a127c123925701010046005800d1c5203cc71d83bd01a600246ac8073029a1a040088e2d08b219740098e3d097a12d471b914d07ba08fcac8824700f1004e00580091ab200340088e2d0d0203cc71d83f3080a1d5a008c6810012356412b800b001a38a40798e3b077a034c0048d59002238f425e8e3707ba05e403c401187e605ec03c400d877a003471b84bd1c7a38c40088e2d056e00246ac82530016034c02280131c520a4c360817b0b060012022c3bd001a) (ReplayFast.packedGroup 6 0xcd440d86a90d49008e36f80cf0e361b2c03580670042005c251805b0a5e1c5411b935b0e3a196c26b86e708d20c44089813f06a21b5c01187090e4e1cac243872902ce1b343ee472b8f8e23d419a937510311ca636587330eb61b3467688da8e4f1b7c38d8021019e1c5411b801700b614bc9ad871d0dce0c44295813e8e13008c38d80cf0e2a15ac38485830e4345642ed40238e36033c38a8237002e15ac9ad871d0cb6008c9e8927704510d4629583508e3b016c035806509fa01dc86788fe8e1350ac11bc4730e1208dc3e5471580b614bc25180cf00d6019c45a865b09ae11d445b853311951b7e38d86df0dc34d3c3e046df8e36033c36992e308e6005c010814326b6032436f84670dae0e7c0b193308da71f2c1978858819f019c369806500e61b4c067849f09ee128c02d8709046e23ba369c49f0e36248429080cf819e127c38e40cf8da615ac38d80cf0e2a0df417d836c8da7127c38d88690d9e14949ad80170e3600840a180c90fd60e7c37086d302211b3e24f833790d21f044268337102e1b3c991471f87ae40a238ec05b094614dc47f88ef219e23ec0358069004a005c1d889390dae0e94a64471b8da2016c251914111fe1c6c29b89390bea1474472471ba2821b4402d88ff120e17d428e88d28d97136436584a300b614bc954891d0e361a649c08537269223a238dc4d926811b2e26c856b0cca190433486cb0e2a4564407471586221484361471380760592388c16b1e4d1c3e6cc81791e49173e2e794ed1e5108de033806500e60be424c823700d6019478f86d707a20fa4a9f470d82d6059c6dd40d5858a03521c1c383121d1c2629383508d9b1b342fa88e08daf01ac03380651efe363c36b8f5c873f01ac032839f1e063bec1eb8d7c8e0b15ac06788690e0743fc97246ef84c6095c7f946ed9bb2092c6e446e780d6019c6f646e1802e008c11546af84d21aba36fc3ad10d24f4436dd141101d1aa62b5806900ca0b5435446d787d23642369d27b0ad51b4627d86ca8d9f15ac06480691dc60b842ec84fb28d91b362f785f111b51b161ae88f68d53087c14246a5907e17dc483456b8ad6033c352836b0d8a174c2ec86cd06ba1aa2366c6cd107a0cc419988270f5e0eec8a0881a8d8b4c8c2b586a50d8a0cc42eb88230bde20aa366c06b00d2019c36346c5819e0dac2b586cf06ba1b14199806b00d21834366893d0fc622f4190886107c20eec80e84f512191b362b5835d263e01a436646cf928617bc49c46cd8bfa408c45e46cb80ce01940c746c38042005c292813e8d530cc441846a5819e0dac2b5806b00d2019c36186a90d4a1b141f186c790c23d12362c06900ce01946e783211b191aa6035806900ce0194354831f063a362c1f18f348d87230436188cb06ba19a433186410cb622d41958333109a1f043f084f909f61fcc36288b28d8719a433186410cb2196c3618909127e0d74195833310ca1f7c3f084f909f6201c47a86c5894607ac47b46c38b7e1aa435246af84a23752355c2511b7d08de03380651e1608da2b5c8990ad617bc45146a980d2019c353c31f063a3cf2352c06900ce17362e690208d4311ac31d456b819e01ac0348067110a15ac971888d0d4219641b5889d07761a8e4308f45063a3cd2350c56b25c62234442806b00ca009400b86650cc613ec27b85d30bb21ef444483b111322274409806f074a0eec6fd456b910a009400b88a90cca198c2e985d911322274409856b11120ec41d2806b00d208d419a90250f7a0eec27a888c8ad713e419a87bc875315ac1d4469f971a17e4673469b8c1a179a21cc4391c3623248594699a262190497a45c9aa0217aa21cc8c50872383a126c5690b920932349c6931da51a5e2f78be48d2b3f547d281ad1e0109261248be107422f4a349ce75036606b472d4607a846181c5fa409f813e000a348cd352672340a347c7d7023a0c2a344c08f012a39a2341c0cd25220da233dd0af0c2a41b233cc093011e025474f44058122101233ac66b192519762388c5e8c870dcc1bb8f4088fb11f423d8032824300fc090420da5de0834728841d1ec90ca637783288c67098c9ac424d8ece1c643b7858107fa09342c8462f9a8e34a429b8d548c3f0eec244461baa2636740e48d848c2743542f3461185320aba304c21f06290d2613d95870b4600c412041a383b20d240d144ed87ba4af20a7c625029d035606a8eea899713b42658a428c0f301429e8bea8c0b4fe46a445d18a6614c465c45cf86423fa22e6c3211e99048e09181c28b6b18f42f345b3a2720d9a2d8c575081e17b22d6c04b215916a606d8959023a26622d3c367282a4e9a0d8c1dd06fa46a2090c0fb036204822d0c5a1038516960e1851f2949168628f81a88b37024c0478e9c8b33137488a871707f116563ac85588afb13842388531239115b60f384e92981155e1e584d68aa34494940454786ba30922a0cf871d0e06b4738453f87da0f4c6bd44c78ea21d3c38087a5098d144e4ad897914d6045c5f34505832a11b48c694f889a74424a5084d289df01648bf44ed947a132e1ac91c48993035496a44c78c6652aa052c0d7014913162f78bd689872be42f78afa898307ac543445b88b618b21dec3bd238512fe1958c0a88cb27442f789d488bf178c324445d929a29140f68a5886171bb41854459898a)) (q (ReplayFast.packedGroup 6 0xce445986f1006e1c2c7248e8d03ee3a3a39ccfed07ba3fba2e8c03b04c613221efc73907be174466448a382d6363a44ec5f514011bde66388a314bd0af66e883d11ba500166f0889d0e3e234c15e83390dee001244ecdd51b263694704889d1c31236e18881a70311234e12b871f8e3e0fa41ee90248e3f1c7c81848cf9aca35ac1e88d6691972bbca4c8ae28e07091414645b791621c0a21cc5b70871132619c86f70d0a4d642648e47064239da464c16b03c723146c740e183c6363a038c3390dee1a1403884c901c23ae41eb8eae918b0fa41eb8f5c91670ce437b868526b2132445948c181ae07ca45ec05700b20c5245dc2c7030e0c52381c2cb06fe09fc38148b7807a3a2a45acd5b0642358a459ce8307ba39fa2b9cd87064236b22b8cd7312611246881808502760c520abd18b02ae0c5205fd29105f644e42b88490816702fc05945718c8a15c42b947698ed21cc2458c37f09f60b1c8778816915f044c89c48a98a6e2a32059cd231a9e14f405948a39846334c1308cbe817f50f405f80b2913b0af42024899861e0c4402a90f4911b05740c4488980ae3d1c017813e89231244324482d905a0c522ccc44d0b3122161bf837d0f2e0db22ccc3a107761662434c35f27190abe04d8097018e0bbc1574839808e483415942a1854220e2432c5ef18cd1976a35865c81ef087407b41d586a6299c0ea48618dae0c3a2d4c44b17ad036e2d480db13bd21662288ce08e370b6441f46c38d861c6c516484d82120c4241fc2ad05664354a6c483190624f0c9c28c8080cf0bec03344558c9e115213bc0dd04ed18ce01d86328d130244344483d80ba456a0e8c0e32b0500260e68008800f0744003483981be46e2382d41b0e0920c6526895503da29ea416c057245520aea6b94c502b102a6054951e8f7b0e941d189cd029633523dac7b506f515ce2b987bc9053119c217465d8cba317202dc6d700b5209e295941d076602d202dc6e1005a016a411c1e106d9206e1549116903353541be406780ce44e240bc37d10274e540ee818e901f088495c4807a22629ca0d0d3bd0c09005e0d080168eeb0bec3ba9138897712ec60e47f39daa405476d8f76817702ec2998d208fd70b843f2c28f26a60a320a3c1a303b2051c18847e38fbe088410d87dc836306c41be81e109ad1f7e1878315026e1b5a267c1e103ba133a3eec6d700460c423eac30f062205a60b491ea88fb0bf423e436386c649b23e7c02f0dc10d061a08c3e8b6f3b842db8dfb07ce38223e5c0ed279d1f1e69f85311a551f0636b87bd82560c423dcd33917f51ed693d83668dab0d8c36a47afa8f604fa3d3c53d223d1e5e06582ea8f2b0b649a34017802e145a3c9c5f716ad1e46018801f045118163028d328f17032c2a5478583d6284a3c0d28f0f3d04ae09d812a8e5b0ab439682ae8157006c05585a48eff158c313477b82925442095c12b00651de62f98b8a861711ac08e830b090d1dd626a830e8ee711dc38a4757881e0052130c35f297a14cc0ca82608eab17dc5ad45618a3a15823a9d27b025e0c5493b85ad03211d1e20785e48e730f7c299853d1961151e29194fc83eb151c0fa8c128a8f0d642a3472f892e0c42396c051045506de0db85088e570b7c068441d85ae034220acae90bde2bb2106c20d02d6008601088cf082a10746b447278e4e2a9a394c32b0666262a393c21715251c760ee84d6850f0a2c9128286860b0c1412a471b8d864f6223ec24f0625005e00b847c8b4f005c2d343c3802e0f0a14bc017052d03de00b80f683df005c0f74715802e4d92384c01722f11c1600b94288dcf005ca6546e1802e51e20cfc017033d1b7e00b94a28db7005c91946d7802e33e236ac01727ad1b4e00b91de8da3005c36a46cf802e446a26ac01709a9034600b80d08067005c01946cd8bea2ee2365c5f513751b0e08e8119131508de11b8c4a8d5311cc62546a580d249ca2bbc5ef196d15ae2358f3a8ac317dc5a844a38bde312a239c5f518810eb61348dd0873f17dc59843518bee2d4a19bc56f29750be60ca92cb250e53e212fc25f0bde17dc5ac425f96aa333211bc5ef189d03260648143994217bc64e40cfa152426c2808fa4819317c42fa8ccc80d703ac1764069802e15da033c12500b50196253958480b7005ca2a402581de022a011c017026e523a010c25f1ac9005e00b8023062a009416384f70da21b0a00bc02525c6009401080170da201ac03284f700b615840a1935b073e14943f5406580d614bc01286d1004615ac03480650f9614843e3846b00ce4fd44074067804a1b4403287e50f720bcc33286590fbe192c3f193ad0f3e1e242b487dc80cb019c032807280d70094064801700421b440678525027a1484033806502de1f1c3f5865900d61b4c367933509ba3c12067c0250da2008c03480650cbe0a2c40740c9804a1b44011806900ca008400b866509ee050c17c87b90f96032406787af0dde36041848dc8819f009436880230ad601ac0348065050a4dd416a93350fba1ed410b90068193009436887e50a7a14643e7405b804a1b4419b402580b614bc0118025061e1b9c3824025875a198c01180c900d2019c0128021002e033c2ec846710d211cc8a0814307621b841cf86d702c61f1c3dc87dd074a0c2479540cf8db621a2011c71b019e1b7c01192e30f96) (q (ReplayFast.packedGroup 6 0x20ac93b8791079e123c3328077080a43ec1ef80a30861123e28d85270cbe123c24b91390622191420885c8817f02fc26ac00503ef198c0fb866888f714dc57740bf800a02fc2ed849521e110c64be89bb27d2253205fc0050d3220ac29085db0a4e15bc32c90f1017e146c3c184972a6e1674230814f0dee33142f88464829f053c19082bc829f363c462814e880b45d41bf40e1a17a1014070417184c6095c3888170880b059c0a7cf731b21051e3868147029d100e312837e8703031c1754339857a09444698de51bce0f446f1421980de05c20fbc6410e5d07c6225845113a9001600281f1061e0c54320864500921ce43d741f1a5a600120d1c09d0816016a021c3b1071600bc2ba80430bd503f66e983d31ba1010e14e813f227100161bf800500860b8416a80fd08fa0c3c87f8645053a4dd434d4169859608f4384925281fb00149ba8221008609fc3318641062204fc01783cf2856148c1d582d505c203f42cf414f9182374c2c28ddc828f1c340bc816b1e3a162478a40fd800a09fc02180fc816f328c64c853d192d010e00280b721fe1ed400280b7061e0bf497480b727a602dc16380b7062a060c002827905aa203c16f80b121fe0c3c17e829d2aaa1b5c0af8247060e16dc9ba88b106fa068c1e6860d0085019636f85ea80870dbc9aa85b1075601140a383df25d6010c264934d00c9051e15e85d10672233c85e89210c3615540a1c3211b2502de002821b016e0b842ec8146816f001410d80b70286051e9ba87028287001410f825f1162001440780b72aaa016c0a186630c7a4dd44598cd105e9050e230823d26a902de8ac8004800f001c1ef931a800f1c7c00380b71b4e382c6b68de91b2a387406c82b7080902de1ee8894800f41bc70b8f67215e3e9c86182b71d461012002c00502ae1ce4002c37f000a0b7405b800711ed03f6a1580c38ac619a205bc007016e11f4002927706fe0c3c87f862100e30a7403840b7800e001493b837f0c4205a489c8311256601c632285e6800f001c9e9800506fa0d5c1bf82e5000e1d8c18681250262044c3bb88b10cc61e0c45d863d25e601c431180fd0daa4acc2f58cd10872232c48488fe814f388c12b904480e3189c48385e4800f001c0024021881e14b2003c007061e43fc32282fd06fe49dc310829d0bcd001e1bf88db24ee188402a812526ce157a002c00527a6001c41685db062a48ac0278035003e0b1c27e8523061e1914323865f09b220ac87f847d06de0c1c1be837f047e0d5c201859d029e14642088021008208340a14041938a17bc4e44021857a01c4378802104962afc57a8a0f15e20be44b34007800a0c3c32086630bb6001418786410cc6191400392030b3a1792003c583000a0c54163837d06fe0c3c17e823f21fe051c1ab818311621904331813102260bfc322864702be16e40a7804506da221406681c5053e00cc1c080b70bd6145c218852d0826010446583df0dde001a020c30f05fa0c5411f818302be0dbc1838040814b030c10c404183ee001c19c86f30d1615cc45a80a501ae010405381af1b3d001e37681f1049637146c48d9f1b5635840038dc683e336f46d68d631b4207c46ea40b78bc2102ca9d4005816e00141e2c2fb2272015409f81012a420d4a07ec90d0799001e07e81af000d02de0029291227201540928069016e449ca9c869a86c727240f1c5f312f902de00282fb06de0c1c2ed85830ade196489c95390c92044c02a947b041649b41b1835329f614443d781a506ae1e0c28e815f1162135427f851508f602dc230837f07920bac06981e311960f140108c95192e328c44f8c9a878b095c1e2902d206a519c81c43c5a15619e49288fb520620f148174679a04a3ccc8f0902683c719e415e81e3119e42f449086bb123a07fa490ce03267a383248ed515039a42ac11983210d7e15546c946bb9b1e37ec8f08dfc83c70af40388037007a0c847274005800a078a2cfc43904bd157e2f385e9013a01a20f1c663224e18f41bf92b30d3500262f5840b0dad00161bf90f3123a20ac27e88850a46153c32f837d028e4acc8ba836f060e088c2b185db0756157c2c1856f2a461ebc2cf859d06da33140e286cb2a2a102415e81e3119e42f406b861b03e6001419c86bb064208cc0048d96923b0dfc87992b30cbe236c2ed830d0ade192444284d58ade489c26a83970bd52466852909d07ea3802487c05707611b2e36589c491b7236c1be490d879216ac924490984de0964032cdad1ba6362c6ea80651bb123fe47f8257207e40dc8228fb91e7a129c13b49078846118a47fcddb06423662460c5872a9d1bd621383aa83c70af419081e28d7f035c8b1461b8c361bd435f88c10ae523ee47d8dd507b2374a47dc3e107e640c2134c26904a2095c6f442699bae09a480848e591ca375a47cc8f906420c747a448f99232407238fcdd720660f7481d470f879a0e6a386c70d0e1d0af638f82bc91ef198c32087d491eb51641d848ef805e007c09f48e9a4560c52472d02b07ae40ca470c5650a32527245dd25b06f922dea78808691670f3421c48a382ae1ce696988ba8e1709a413182571fcd05c613182571f5e3a247f78feb1f1206bc0b846f19b86371c1e88dc08ba3234c4598037007622da15ec2bd1ba901c646981ff114601c2201d301080507de2e8873904ae) (ReplayFast.packedGroup 6 0x4b4ca444023aaaa1f8c00f85110021001600892d30022001418a830f009219043229141229e1eba008c0110a4a008c93b955500220014011934b00de00d4017801f08ee176c38a83c705f6196c1bf837d25ca0b6c368871c80df1f7c10e82230fb900d600887e3043e0b5401892e880470dfc002934b006a555403782e10f22004405483110046081409b936700e102a6002934b00de0bec32386412a021914038c6210bcd01be01a806f1d0a00440028071062204dc054822911ea01d4102874d170612cc0a7825e8153001413f934a80e300d417f82fb061a01c417e822900a200442d2837c80e319048c8406f8a52004201ad5550022001487f830f0fbe191c3208645006a01bc1c885c880df0b840d84035a1fe2214008830f2aaa43fc3ef82fd053a19149ba8035072218342f6403580220c3c3208005291243fc18a864706fa474c26b81e125c9004600292e3002100ae46480e0802316c4002802b0cb6198c8a080350bb601bc10f93b901520042037c0050cb6198c01585db000a196c331806f22b243fa037c0050cb6198c8a7914106fe09fc306830f08fa01c2015c005229e45041e2802b06220c3c1278223045d00ae01a8005078a147432d866326ea16ec3a684d9229e45041b7864705e2191417d810d260200ac11188bd015a0c5415882b302260a4416d8169085e10042f093c5076e12f425b837d06ae01bc0b8834105f230e452181e713490be617c83f7067e27dc0f38a78867f44bc39886f9067d0fde4f081e714d50d065848acb164a25dc58e856d143d05c60b8834107ee132493e89a103ce2902264c99f03ce28fa1a0c2f90682132493e8a5703ce2702264d2f709920cd44a844c983ce10564fa83b18bde27c21a0c6cf0a66028ca9389da85f30d041d88a5919760be44e143b1867e1bf439a848d225e0e946994341866a27620b8c60b06820ec40b88ac487634bdc4b681e714290d064b48543014505c64b7932f162e0be4580406f89b201bc61d83b102e210546148c25068230e220acc3b082a13241a086f70cf229821a0c451074a0d047be406f80de182c37b868b0d6d01be26c85a30d6e05c430d857b0a661b3c2288d3d00de27d2367ccfb0d7717bc67e46b78dde36e22bdc6510ba215ec69989ef00df0e940378db08af744bc23687310e76448435c8509036a15ec4a9806f1b55174668285ef1a01168e32885a315822b1497b8ac28b47168c46f85d10a85168e2d18b008d1753a433c8c210a66307a33cc33f0dfe1adc0da85ef1979186e1fb853308a230c22bdd12f08da065439b87310cee254c53d87190af652d22e8c5a30a662c6c2f78b188b4725bc99794c1162d150e580853315fd13262f78d12882b27fc5408d07298234e21fbc33513450ec65848acb12ee2c74a608a1e805700148a0865b0c8a0f148a787af07ee00ac1d8821887ef1b5c18a9375081648c41bf43c5a6ea453c8a087d505f62212117d2270b3d086604b809d018e20a20d8c2dd03621b3a01ac5b1000a196c33183c5006a08642ed80050e9a196c33183f7078e0bec1be888506da088c06686d6843316c41e28679006b00143a684bd0cb6198c8a79141062a48ac00f83cb26ea168c01a837e82e3174413182571fdd00d6002914121fe453c18a922b00322214373804f006a20b41b7830706fa076410c841508c205c42e8833508610866230822f0432174419a81f0845f11840ff822f1bfe3c2c26443c58b62186c3458005229e45041e280050cb6453c3a69141110a088c29684750d76135c2a192e48d7711d4a5392c90972226428b840f0dad1a2e30d8679800a196c8ac86628c37001432d86630b6219e42ed830f0c8a45048a7847d27460dfc18a914f228248ac0278019061e191c87f865b110a1b9c29682b10a86178430d4679a29e4504187864508fa43fc9ba92e905aa0a7434d461b89ae529c28b45b78b6e135a24cc43909321e32305cabd141a2b9c577826115c917466e3824b1ba916e694887748b6f060c26645b1800a196c9e89129229e45041bf82dd0faa555432382ff0b62007c3c88fd68b630b7436783cb0361165e0de834e8a2b28041d289de89331264888449181f61a721fbc5970965016602c88f487e3140470a43eb8a2a12441fb83eb07e237fa2b8d49b1ae635e42b840bf8b6202fc1eb83e920f916c683a8def07ba41ca2cfc56f0b0b357c3b980328ae74c0c17a443f887e10d47044515892214541f683e51c35145670283f3214108be117844b08a22bea117cb23089a2bda002c005045e4b4c18a4005845e00140978137231614461d9808488ff149427e422f800a1494002847f045e14a427e422f8cd20b1c11790f10e4111ee23d8ae689ab0e94a164491923212441f383e91c3d124670b83ef218908be1178005091f14a429583aa845f001423f85290a4a13f4117447f825e236a117c6691dc6100c16380050ea61494295851f0a5204a409b837d06fe49dc17286250f2208a423f802921fa08bc2a2807707be1b2c90580a2866f182c19b4431939226ec22789c2817f37c41e88df2800b001434c80bf09220ecc0ab44059fca059c7b740bf817e13520f8c1f113fa11344e740bf800a10148ac80bf000a101618a8497058d02fe00280bf09361254201d46f062102fe00281f7000a1a6405f85270a42100c28d912926e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e0109291000e203c03380050cb6039a0f7c77d1895068e02d8007101e068a073d291227200c40f782fb0b6e01bea5680e7274d016e003806f029e016a081d4ad0ac901be0109291000e019c899805b27a218fc31e865b0cb20eac105405b82060086003880f004201bc76e805b298e19049e89355041b4dd430641538bde347a037c0070042087c037810589f60b1a037c007101e008410f81050c12531c32386410c8a534c76e805b00de43549e8800506ce0eac2308229041a199c30685e5081e0e440a980e904330a0c1594153848e0a1416b80770da6054c2a283df1ffa420483c908d0706407a0a9c15309a50836a6386450c8e13d4105c52d081e1c3a037c5d7280e50240c383ab051601bc90190db0bc90416a9d82ac8043001c0108105029f13ec771410582fe0082080ca55016f0d74a4040ad848a0a2a010c0ad000e008405b821b044204040d193d10c7a524205bc315061e04c432386410c8a02da010c0070042041410d82210dc24bcc09fd3d1021904ee1ef8cc3199e312c1de8a5a804302b40104105862a0c3c09281310c8a0bf4aa28032804315d4018802129210406110821b03465244322863d0aea0c4410582190dc102de0d185c8815b1a6400340998bee30f203eca030bde281a015c405015a3f8c0b38f6c800f001c015802301de01f4078809911d2087c140862d02fd010629183aa8057001c002804105f643fc89c822100563b8c290813f02024e9c06594ad128100ae003937525c6010417d9139050e43fc11094c7000a13dc09f88ef121e04041e793a706a652b48ab80b70bb2148c3bf85190ac61784015843912fa17e44dd40b780820bec002913921fe088400384f7027e04049d394c722ae52b41a9937525c623bc1e7890f0436091414382f10fca197ca3d85e30ac61464291802b029e0d8a015c0a3041a00ac05b410385f6531c08640418082040c10f82c6820701040038ee302fd010604c813b0c12087c915801f105a0414002800725c64dd4a6b83cf0082040a158c465045f17c444e422988b217bc2fa8ceb06be309a09dc00702760c4432093d102ff148c086413b813222240038523000e4dd497194d7000a02641b3810d27a219041878221027e00bc1e7804103ea05ac365410386ce0af204cc521000d025e8428df507ba41fa020c563067d001e0028007018e4a4434180230082556496480cd0a92025c0b580a3115a21ec43c8882812f1f6c3f487bb0f5a09843e94041a592025c04c8cc5001a3b5c3d64007800a001ca63821f0c12191c320864505fe0bec0fb8105020648ac416801f009e0ac415982d7027605fc039804100e600341b386410c8e501c1e59473067e0b4c114851d08c105fea6b9241059d04ee0028367027605fc9ba8467045e0af60fa816b008108be21783b5067d05fe27e8461045e0cfc25b817f0bae48dc15f417f88c208bc19f828b21b605fa117c46106ce07d40b589bb137a10c44e283a720e905fe230836702fe00340f8907521120fbc6f9417f86ce028c386817f02d705ac0bc81671b1905ae78c816b1b5d05fe22c85c705263c2c0bf86751c0d04ee27e800506ce12e425e91cb059608bc28e942b04f20af409d422fa3960b2c27e84bd06ce0be486a822f057a0ccc35442bd86ce02fc18e82bc85f3472c16584fd097a12e4a5383670bae4c4c24c9541027707d4020833d0666304c6248c5104c2311a082c21f0e361754a664103800e531c17d864705fa182409d87c10a36087c32081f7000a0d9c17f8645020604140ac854500e6501c3339363107e09e440e41f7804646ac0bdc0ef056504161678391078e0bd2081c007092e1822003c1f7078a001a021c4fd0cb64f42003c10304420fdc0bd831103ee04fc080851d005e226410d8043000a0d04a038105274e0d3c12280cb295a0b2c1789157066e440c1e582d300e6001a082d407044204fc082802f000a0d9c1e5845d05a60edc6ba82f888bb196c1674341827e0414080851d005e13f432d859f06820f2c26b90e921ce440c19f825e82f70bec36b817b00110fde0fb810d078b1764a1543b785a6088410d8043000a0d9c1db81f51e923f2c0b38040876f501c10d80770502199c14e860d0b690d069d394ad0aad0cfe1b380bf0056003219ed4e908ba3f3219bc5a70796133a0fbc24f0bb207da17cc073001a08a2178c0cb05d906960d293a6850f529c8e9834e849f149c0864103861e19049e88102825737d41eb907e820704ac41683152456012400290ff06ce040ca6b84fd05a601cc00690771f963d2441882290a3a11843de8431210908a62a293632115040e09583152456012400290ff061e0bf432286410c8e040c11480cb053a05541278286845f003411742878a92179c26b860d067a175c145424f8a3a0432117c0bf008108a617692e882570c3c18a90ff05fa04ac28d813b0c8a190432382290b92102c8848337048a17641434229861e0c5487f82fd02760a7408680098c8a0022102cd2b0363469469f40ad815a02ca0b8c6410c8e078438e4169881617aa086c10d0be617c42f78b62821b1a7c2fa85f716cd02b605680e10b7a4ef43e340e1817635042988d2e815b02a42de8604815302ec6a64071806a261a037d313073500d62f985f71401008e88180850023012418a40058022001445180110046) (ReplayFast.packedGroup 6 0x44ba30fd293226a44ba143c287089e327230dc5370c1711442ea4609879a42d2302c64d11bd180e2f98b3c8ab717cc5c7444789ce14dc21e84c9263a1e9439f874108a6111c21d91970e661d74301890b0ab604748b245ed8a6e17522f5c5f316ed17562ac88c72759172621e87a48b6f25242f980da8b6b047449345758896339a263ca871816047468642158aea0852156c25120e108563ab82ac82ef0d6c2998177032a131a109c21504262cc22d8c4db09ce2b8a2d5c43d0f4a4a6a2d3d19d233516962fa8aa88b47149c167424da722093439b459f959e0e9456645978bee2a722c7cb3709c62cfa2c4c5ef0bee2a8a2c2c5f512cd15ee2998b1484bb097438586ab1b79097612e824b04c637322b6c5ef0165158e2fa83a51795157e1d284e28aaf17bc4fa45438bde3032296ccb7178e334c9b58a5e8a2311441d345038f0210ea276c46b1251138e273864d077614dc88f44cf889650b2264c4e708d614dc8a344c589f2501a261c1ad234d12e62fb897a896f17dc4ae44b38be62cda24cc3a50746314a205c309091900ce205803288cb00c49dd419f88ca067a181c303069d125e2fb8b4288fb15a49ef4477853204e2232c29b0e09117610b82f3061510c62fd9252881f0a6493892a10db5075689c813105f60752202c055240e04f21fbc291290d0f7e2fb8b36841b17bc10643c78bea2f521e2c00717910ede1cb83b6878317dc2fa8b32876f30241dac5f117a5055e003815684a7094c1da41698aea05a21dac43309d90e9e32783c0873717d45eb43978bea13121cac41100290e4614c8a6701a10e362fd93f686832cf42fc8bd2867b0d0419e4099a28602644bf438ba93a4dba1c3c7b917c90e0e1c18b410bf22f5a1c1c5f10be62cca1b1d52503210d4600b81f5077612ea1a0c5f50bee2a5219fc4e322910cf654f85f915f10cde2b795368263001ca9c4125824a04c401940f781ee00ca17fc05110350bf610685f119c10be62f885ef18b10b5e2f985ef153d0906003824126e25462167c2cf165217c457c42cf8bea130a15fc3bb068d07de19889ae81ab03540fb42bd8bee2dc2156c29903a90a2689592f081c303841444287889a2162114c64f0c9a349a110d28721ad087e73e8ed90005086e2f385e90aea1042106cd470bea338a0f8c1f10861082e2af809b00d21d1c01942058ad2163a0fbcd470be62e12038c5fb26a900d601a8070834b06942f985f7191506965a785ef1699016e02d835d1441068e2fa85f716c1059e0cc8cdc82c717d42fb8b46828f147c951413f881a0bd209dd4a7274e07741a74139869a299c1b5412b89f23b8a073c0e71aee05e477240e782ea05cc6d740e1809a47cc9cf808481ab17dc2f78b86819303240b981671d99032677281631e31019e0648067025503268398def07c241da054cb89272900d601a85ef1309028e0ac816e80cf0fb41e98df0805711641d28100804f3f1c1bb905a8047132c0fa80170c3e12ea010cf1906423ec2003c0210a4a001a010c00700464a4417d942521fe44e43f187e10436044c14385750042147c01385e508020e441cc94af0c9600ac12280670bb23b8c2cb86290c4e13641ab827d088a028c9b180a9268627b44f0912313ed02a64ec850313dd028e0a380a9014500ae1c893a8804f001c01182fb298e43fc10d87e122725094002802700ce038407382450192147c2a2828701aa0b4c01540e7a80e03860338023000e0bec3f0942509f903562a2936310390326a3882ed28d9019e01182fb000e4a443f18575017d009e011800705f6531c94887e300424d542ba91390fc20a1c87f8221043650940028247050209d401383ab08c202fc27e82d300ce51c405a83cd0a3e151403b83df25d642d482090cd01aa387205fc47727d9019e14388f8804f501c2c284fc8047001c01187e30136006401380210abd008e003806700424d5401140bb8c821f82011c0070042008c05d8386804700842ba85e508c2008c003838b017e043410f953d03ed02fe21c80c880470e2c01180bf05020b1a05fc46100ee0322011c4610716001c294840f072e001401783670cbe008c11480bf0191008e00382812912008c27e80cb21ce4e8205dc09d07221f8a010c0070a560082033cee327a219043f083110272010a02dcc3906b2321a010c021000e54f43f08641027d005e00b8a508043038400385290086083200bc35f06ba305a003c0212522001c033805b26aa001c010805b2522019c00b82fb249216ac05d8ee30c1902ee17d9249072a12cc9aa85ab0799005e02d852300b60084948800700ce001405d801726aa038677194070c1902ee01782fb0a3a069200bc0212272001c0c1818709b2039c0d1805b022643fc108929100ce00c489994c305f6203c00294ad002e4d542ba85fb041618fc325839b073a196432f824505ea1f9431180ba8153038405440bb857a123439b87310ece1e6c05d8205055a0afc3aa813a857f0afca59420596fa17dc10240bb8cda0f7c0d080bb0b7e15a42c042bd857a32b46888cf71a0e343467f83bb0b7e14c485d42bd925a19b43cf87a50e661d7c15682bd057e0d4409d42bf87ea4d4470642bda16240f42ac85890d210ab6422904484170084948800700ce530c02d81a305f644e48ab838d041610ba142cd130be62dca105d3d10595)) (q (ReplayFast.packedGroup 6 0x7cc0f186c3154e28b417092770fd6116c59891ab013e2ee20f9c32f0a4a0b0413180050cc6192c33484d9224e07cc1348a3317b604641688bf1275612ca168c0050a4a28cc1608141224e0b8493b87eb08b62cdc8d5809f17990ade398879b0e6e1dbc2e185fd0cde0c742c942698a4a0b041319127000a19a426c86630c9607cc197864104d22f9c5f18a310a322f7429e948d25c21d140c981950f4a2e749d6835317ca0ecc86a87eb22064fd2134c32f0a4a098c002912704d20eec51b8c0f248614f414ac51917f109a6235814b0a4a098c002866909b2198c325832f095a1cfc39992f10e0e148c51741f3866a0cbc5048ab50b9a07cc55542638a4a19a416086630cb213643258263000e0ccc19a8a0b15a22b64567868303ae4bc41dd846b06e9098e197833314562e945d48bab176607ce23592f102960eec1ba41d7959a0ccc4b240d981ae03647e140a58b924ffa03cc9990a4601e414a895f27a2266c32d8ee309b226244c994eb077a14ac4a540979dc6149c0214079a4ee54b44ca403d83ae098c35586cb0b7237d43778fcb02f200f4097812904d223e201ec6cb03ae098c355803d0b7237d201ec6cb0dde075c13186ab203a0184052905f056e037c7df8fcb15ba2054505896311f20c8c09a90d91f424b3c0e3803d0d021a1434387610d821b940f982d10a7611249a1403d80da4d6403c8633007a3fec83b840709de025a052c26303ae1aac36583070dde40747e580a511f21aac3658eab21b24b3c050874d053e46a491140a5a2ea4fec7fd829f014a18ca131c6ef0b721c1437786cb0b721c0c0eb8263025e04a4006807304d31d340ac426384d2132c18e8dd704c605e47f8800d22ea063c74a90d9035e3e2a2dcc6cb0dde16e2382cfb704ae36da381d01d04ae37d22dcc18111f1075e89c86cb1f0a075c36586ef11f1075e0eb874d2445085610a85b88d970d9c36590ff22720154a9086cb0da60d9a37ec7f90da51b2ea3886cb0def1d34043808b00360124379d25b03191bc655a832b15b11b2e91f818f0d951bbe87882428d9701cca0986ca8ba3174437886ef24f63182378cb010de21bbc0028c608de30cb45ef46ef86560cc45ef800716011b762aa890283a31e3c0e886dc8ddb038c8f343378c825182105c01f005e00c49aa95230bca082c19b94e722124f02373c32b15551b0e36189bd14a6045c5dd46df94222aac08b89688daf1374990469b88a24a0a2bbd2710532191434d41e783ce15da36ac8092979110e36a8b1f16522c3c29b84430f4a1d7c2ac845115d11b5658f8b0f09b6168c581444388764b442fd8b2711e2110c56346a993ce17bc4f5430186021aa2369c2fb02711b461958acc8d4f00dc01f8d828c3313948a346178a6e441c21d45d593320cac4db45cd8b9a0cb419a89908b9b2ab4197896a8a5b14942314209841204e2286c01d2a0d128e1418668881f1a9c2e643f386fa07847ba872a86030fcc1f0907c850f13fc2a242378a1a15120f1c23703c60a1a12fc32f04bd078e16e81e326ea0cb4180425f865a25920f1c2370dae0b7412f840f03c61e7c3d2875f065e198c32d82970c9619a426c9127138e272c17984a30582270c29b93790a4e26ea251c9bd08d61e242b489c483c7103c12f8237224e0b7419789c713960cb49c6896506ae49ac0f1440f846e0a1e002852d05b9097e11b86630cb60a5c325866909b2449c00282dd281a3ce412f8bc9178a2eec5e085fd08d614dc96894650f3e0c6c3c485691785097e12f823705ba0a1c2f78cce850f3ce4331865b052e190433484d9224e17bc4618cc319960cb429b85d515d20a1c30c861724d60b54207882320e108de16e82370a5a0cac251452d8bde2f0a20bc4fb28c21b443344237846e0cc416e8007060317bc57442dd8da6334c1808cc7082e333416e8a5f22820a5c8cb879f0e6614b4650943f0a5232aa296c2dd0a56297a16ec52d05ba2f1a296c1ab0602331c20b83070daa32ac8a0852c8dab33342fa852719410c061808c4f0daa43c433486d78bb64eac12f46d38602313c00286d3178d1b561808c4f000a2f1c27d86d3865e2722368c6590bb5105e12f8cd306ba313c1ab926b15da001420b457789d2187a20bc32d178d0c0616e832b178d0b76003800515da0cc46274297852e1b445de429799660cb4571832b188a49ec2bb420385320b7420b86110e5a4dcc23280510602080c14b840f26310cdea9194e7066d1b460038ae3000a0cc462246cfa8e20bba365c95f06622622348c25904de373a31bc32b155901e606e80788ae3022c04480cb00360552109c15b02b2032c8b441b184261c9a0d0c1b1034234aa1fbc3cb0ae108b634883d507de36ca100c22d044e1764100805100aa012c29285290cd250ac27a941c845b04c49584201840208b40039366802b4a243228014857718dc1fb82ba860b136c29b846b087651943cf87a50e661d7ca1892d884fb0c141e442258ad216420fcc59d07990496100827d054607e48868125044906c60d081b08d6f032c17746ab9576525a354cdf107b237ca34fc00729ce04e2348cfcf07c636c21ccc3990821167e2cf8ad68d17277c26e89ea8d07052c5684679939628141dd89ec8ceb0a04159466d805a006c116462981b6144c2fe81fa8c47500449083dd07d2424a310c533226e) (ReplayFast.packedGroup 6 0xcb4997405f8bfa11ac26d853725a212dc28185ed28ca1e7c227805f0f121fd41d445938cca18fc293849d29e61d342c2424d874a0932091c6650c821d341be837f031a161494a81dd0036048c29592b726c116261be83570ef606322c2c6f306f915fe2de85bf05b915c62f789b28a770cd419889b68a5b04c495943ad875a378c12b900e875b09441d645058bb24f2a261c60f03c61144270835f074d12de270861a8917149c8fe447b800e05dc11a8241208a208c139840e88b7130ca684391874208b2167c079000e06d2160c035052302642ec825f865a06d212dc5d905b2116a116c30b05ba08b44d3800500f2097c04bc5d9012d08b6394836f000e096c0bb41b5836a05dc552897712e212dc28e896d0a56251c0bb89710f66148c4b7826112c2080c10a4177836a14ac0bb41b58b0a25c20bbc00512ee258c4b881b512d2251c2fa89670bee25741a385230a3a25844b7817712d906d64b88215000a258c0eb8971229e44a44b5897312ee0d740da896f185a14dc27086048443001403c42158bde00220dac5230b09065611682c082070c742c840098b4606545898b0702062c8c0048ab7042a28740da8adb0b6a2cba10acb07032a2c4c16e810316462cbc267852b15f506d6004832b156d06568a08193891625d2004c00515b6064c0ca800915920bec89c8b29042a1622004c009022604d458382dd02062c8c273800515b6065450e81eb16520e9424682cf0e761ae428e81b5163500260818b23000a2b6c16e882f062a0c4432092f5160e139c1678b29074a1624111851d00122c6c14882212671065629582ce83270ccc4ba4103965e0e4456d835d066625d428c819509f62c6c56492e31626466c0c9847b156e0bec7c2830f274e19a44099201020513be0e586ec83cf04640f34125830a15c204dc09b0249133e1d084ce8967001c56843b3811e1afa032d1fd00c9065628c8b1b0a4a28740ca8b2f25c60ecc589447ba74a0e46292882f143a11ec4ba914128c213ec5898641165e1484583851906fe0df458d838b06ae14f428282eb07222b2223dc32f08f5122e199832f15b611ee0028ab683af075c20385f50a562b7a185c60f03c5075e18581d7141a12cc5738aef06162b34245847b077a0cac26c82c7154d075e14b914103ad12ce1858acd09660cac55344b38966259427d848b058d12ce185815f03ad0c2e0028aa7061612cc27d825e89670014553830b09660a5c27a825e89672bbc5738a0d000a2a9c25985b515c112ce1858005154e13e412f430b896613bc8788aeb080e450414b8005154e0bcc5068ae706162b842fa852715bd0c2e2b485b109da15fc18544ef800a097c55344b3880e17d42918ade8917078c2458227154e49dc368448b95de101c2fa848b15be149c570448b800a2b3450684070bea2b7c291851d15ce2b940ea817715790aee1ad82ba88ef1a446fc82572041101e21c8407178510e6003800515d20cc4625440783c60cac1968c4b24f62ba21dfc7cb01da14b21a3c2fb08ed05a6203816908aa49dc6014231892a0eaa102c1952aae4a320b4cbff270e03860709129180103860708bff0b7e2f02070d3890872038417e840705b218b45ff85f517a210ac30840e188720d1c2e88baf180a0d745e084070c9a0d341b383bf156209b416c85fb276a1e7c3d086fb0e661db45ff85f521ae4e4410283a517a20a445f5823120f605a49ed939701c10efe2c18247046a090c810434788720efc1a344398bb20bf21a3cbc117d60eec2c183cd0872264c0958347156111562f78bfe88930cd403c4407967617dc5ff42fda83250d4558420d841a0bf21d9c35f23350dee90f90fe86eb04742e8434d87662e841bd8449080e0d34334837521e5112622483b3800e0eca1a3c243068d0dd62ec8374880f101c5d0845507670ecc5624407880e11560038ba10bb21154334834d06f51156003844997420cac60c443982be030a1d9c005066230621a6d1410766197c1a693d106e90ece61584f90ba200145d08c21224e30d421c8731076510e661585d108d64f7c2b48c32880f0cb456243b3a72230ca1bdc32f13450dd661b85ef18650d365628005065a2e82191c32314ba2a0a191c5bf0b862a12168c33515490b067ee8fd507ae36ea03cc9950bde01e44c640dd81ba36cc0718de481bb037c06e8fbc84d31b0c0fd83bb129d098e96c9345045f0e8414b4051809e014494541f38c9e11ac24540c38132030ca07832f065a449c33189ff12de27ec32089c303e60d5c1af89a3069a0d3c1bd90d5294e27f42e1840e83e7030c1978099281e198c32d89e5224e27ec33489c307761364196896f13fe025c4fe938d0f421d0422a85f113de14744e74097a24e026417087eb0c5a03c404b84628187027c04c899306662ebc89383351562030c3f586630cb62fac0a58c011782486c1e683bb1ec616fc5ff40c38132027c4c98333175e449c6008c030cc6196c5f5814b03c60eec2e18819079a3d8a04fc099000e027c4b78331000a26c204fc00701320ccc19a800515a9026604f85230132027c16081f30a4626ec4e883ab0bde030c4ea41f383e6104c04f82c1075608bc06185f51389030e97f86630cb20f34061862d08720b64012422f813e08ba0f9c09f0bf217d44c2409fa5fe14941608263000a0504893832f066a))) (q (q (ReplayFast.packedGroup 6 0x42e485383d71c410a5614a909707c2381a14ac3d307da384210ac3cf0062091208bd5250cd1026e878809b1dc6045c6a985ef1aad045e3a690f1022e026c7718215052a0e2c2f78b8b1a4e101c935835706e90e2e9d58b9086eb13842884295852a351210ac5f706e9026e04d90f1042a17dc1968b26842b43c41c58aa1164e49dc10a438b865a026a1bac5f31aa10a562f78d4a804b00941bf41fb8cd217643a68123015214641be949d0ded045e08b90f10a4607ec14a8b650bee339214ac5f50bf22e2a0fdc1fb0bea49dc6a841fba4ee33a208bd0f10be217bc2918ce4822b0cb4596409ba1e20014603800521e20f1c00290f10136149c5f1409ba1e21d3404d800517dd026e002805f21e2303c04d874d21e2303c08a8117024602a4334874d0a320df41bf838b05061bda091d0f10cd21d342b2837f23d2205a08bca3700f2490c29b853d052a05a208ac05f0a4a026e493816880bf017c332864102260c44878809b022a30342f78c06822b017c332864102260c44878809b180e17dc93b8b3e8137026c08b805f21e2045466b81230be2343a091c117022a43c402f86690bb2161208ac1fb0cd201f408e809b03f6017c08990f1024615ca04dc11700be43c4295809b0a46045204dd0f100be045c29583750a9e026a1baca8b023a344208ac37514f9026e08b811303f614ac04d805f0cca18f487886690e9a14dc2c985b508d6136c08a85fb027e179c371854521aa419ca8845b58cd243c402f81170a56164c68785ef1a11164e2ec8585023a0cb450d4585865a2c120fdc11700be19943208113062243c40fd852b022e017c878858519ae046c4e94585822e017c332864102260c4487881fb0a4a026c19789dd140a27ec26789c6822f017c332864102260c4431f90f10cd21d34293849d022e17642c9851329e605640b78079065a25ca2b9ca630be22a2208bc6650c7e044c24e851b0a4e18f487885728137017c332864102260c44878874d17de026c679852914e2045c2c989e881371994320811306221d34878805f17de047408d8a71024627a202fc6650c82044c18886690e9a017c04d85850bb216d457e832d17b516d633485850bb2026c332864102260c443a685930b9916163a6809b00be19943208113062219a487880a30a52149c2ed85b10b0a0a0407493b9021916160898191065e1aa2289d20d06fd028e67a85ef19e1026e02f811301363b8c05181e30cca1904188863f21e21d341dd82690a42146c24e81690a8a181c90784e1216909a65f285ef17c1028e04d8ee300be199431e90f105e609a405185270ba2078c1b1c3631a1a15a42be813f19fd0d8e25b8d0b027e15a42be8cfc84d3148c051c32f01363b8c08983630561026e02f86650c82044c188874d04d206ac05185b50dbe2aac17983090c0a06340c892950a460df41bf858501d2144c00d802f0d26026c1a9460583ae17262e88b030ad217d42be8af10a3a2bfa2dac6650c82044c188805f014609a43a6832d066a01e42da85d1194a16f60c88047031a4a546b845b58356044c878874d0b79028e08985b50cca18fc24e85270e9a164ca799307014606d2289d195031909a6134805f0cca190408983110a2616d4504832f0b2606d22dac1130cca1904188832d066a164c03c451394620cb4508426980be19943208113062214a42d1826908922aaa134c32f065a25a208fcb09065a2f9a03ec5d90b45017e08f811b00be19a403e85d9065a168c4bb407d823e046c08e805f0cca1904089831104d2048c03e426989022a342f784c6823f017c332864102260c443a68bf3023e05a41348ab9090711ac5e48c0b07721da49f7411f80be1994320811306221d3424090f10a4a28ec2898191031a4a5408f8ab904d33b8c608825f8bde302a02fc6650c82044c188805f04d2097c24184490e9a16d22dec191031a4a5408f44838a4a19943208113062219a43a68a09023206d40c8818d252a148c1bf80e9241a35c4241821e84bf09a412f805f0a4a1994320811306221d3477185b9023201e40c8818d27564a543648d7109ba078a2dcca390bde28d2134c25f08d6017c29284810cca190408983110cd216ec32590f10e9a0bcc08e811b065a16e4771836312aa18a413485690f0d0d8e1b186688b731d340da85b5832214641be837f07161bda12fc05f0a4a1d342da811d04be1d3477183048b6b017c29286650c82044c18890f10cd21d34519811900f206440c69295023e5494556411f848e08d429180e904861fca02fc4810cca190408983110cd218f4878874d00be047c0b485b5155a08d4652829717da0e942dc85bd04ce184a2ded02b20820eac28e85448b732fb4a1185f50a3a2f322dac74d1dc616c65f883a98bde2fb208fc05f02261d3408e811b023e3b8c3548123060b29bc2f78a72823f046c08f425f865a284a08fc5a304bd017e089805f023e047408d83050752168e3a6837d102e0dfc07786f68b130cb400443a99dc6048c16e8a7f0abe2a12182c481045a097c77189fd0a2a138a08fc46b0cca1904089831102d2136c29b811f00f244643a0875d28a5047e0898588822b14dc08a405f88d619943208113062217f402f816909b60c1429b8079022b1b8ca32405f82261994325811d022a047c08d805f02460c2c2f784b713f1017e179836f00be) (ReplayFast.packedGroup 6 0x12bc3a0852b0eba0cfc51c4133865e03d49ba8123181a028c0598c090ad2195402f84d9229e078c5f285f5074a2f5c28e8be517f60e1c36a846d0e620c5c33b4123865e017c26c80f526ea02cc2f78c071816078c305853317ee14741da40f5866a03d41978ab30bea14ac55440f5865e0cd45048ab3065e0cd42d28335065e02cc293851d15562abc0f38ab881670cbc19a815f01ea02cc55a9129032617bc55940b3865e05a4971833501ea2ab4059805f09ee2aac23581d709b2195c0a583bb095a1cfc39992f10a4a282207ac15f01860cbc19985d901ea047e5da85ef176103d607a832f022f148c0b440f5865e05a402f84f702be030c07a85d903c616ec971811718122fb45f0859917a5045e197815f018617641cb40f582be030c19785d7180e17642a140dd8ad207ca059c15f05a1027693487ec806702740194085a35605ec042409b9caa129475d40818f1a483c1f5407d8566012c155405f80be001403e874d01022fb493b83de810319a402f80050bb201f40408ab324ee54c2040c00500fa1124334805f000a176403e809b21e21d340fd816924ee089c1218081073e138411a8ff1079a366c0d84081880e08d41dd84e1079a40ca02fc0050e9a017c03e83a90101017e05981e30102026c2fe807d00be01e425b8455023e048c290852f275a1e843a0876d022e1b5c1c28aaa816701f460585ef0101017e04085ef02be01f404d805f21e21d345f6840702960eec27283cd1ebe535c782408180fa02040028c0881030014040807d00be304405981690736149c4938be4816701f4291839a81470014608408180fa1d340028bf080fb028c04085890cd201f4a92811e80fb028c03e8081060e199431f90f10cd21d3416e80dd0a421274293851b0a5204cc23080b30a8a03d41e7862281bb020405182dd0e9a0374197868a81bb020405182dd00fa0c1c02f813f0a4a050406e413f8102028c16e807d060e017c3a6813f0316037606e8efc8317147c0a0413f85ba02cc2a290a301bb0cbc28a40a3814619a42ec832d04f5028e33480a3080e07ec2ec815f01361d3493b832d165620944108b0f153e2c7c17985f915f2149c22385c8814707ec334809b0e9a0cb42ec92770b2e176417985f7014649dc54c40a38bb2075c2b492770bea15f454a851d153501f606e80a300fa19a2051c66901ba028c2ec832f065a25c206ec0a301020c1c04d805f0cca18f4878874d241e101c69483bb02a60374782818b1a8e18bc85a878b21f6119c09f8575215d062e29285211e9503763a68d2909c213746a385211a15028e334832f065a028c2ec85a30369028e179809b0ad20e7402f86690b76028c375858081470204196800905ba0bcc04d8569073a017c332863d21e21d3410b93ab16f62e540f98b710a422e1c29b84e1239204345bd813f08e22e02040c5ef0e9a028c04080dd034204f6291818a81bb146cab04081810204f43a6832f13cd020604d80dd275a1e843b687410bfa183c33485bb0cca192c0f18081077609d47b8427b865e06d206ec0dd027a51243a690f10c1e028c90780dd027a078c04d845104f60cbc4f6427b87761384857842708c1083e18e8300827b1d3409e881682a7122ca79413d8cd2144c05140dd814619a428980dd0a4a1d3487880a3241e0c1c02f811f041e015ca6b813d005a054c7af8321048a40ca107cf0502a70cbc33c411f8e9a205a06ec52501460c1c334874d01ba048c29080a923fa483402681450de60de206ec74d0a4213aa051c60f0136017c33486650c7a18fc878874d01ba054c2fe81e3023e114425b81330146139c31085ef1a2e04fc66d41538cca0374179809b0c7a43c43a695330c1e078c22884e10776054c1e690ae82a70eec270854f079a0b2c23090910a96149c85a83630a620e9428e8d3e823f43c43a6838b0529037e2218b2a81bb183c183809b00be19a4332864b0c7e1d3419681e3065e037415080df023e04cc2e8815307760adc107413386fe4c5c24e837f02660a0c8fd420f89ba44b208fc3070cd243c4332809b0c1e0cb419782a101be03740f1805f0b76192c3a685250a42047c091852f275a1e843a0876d0be2083c1dd80810b1a09d619086350961083e3a681170a462bca08fc32f0c1e078c1838141036a486c1e6827b023e0eec354411f9dde0c8476740df81ba183c0f1866901be09d408b809b00be19a42dd874d036a2c5408f812307761374235852f041e516a150c3070cd2026c307832d065e03740f1874d0bfa037c13a82a10a4a0b0408b8b15023e287c26e85bc85830cbc0da91ab05024ee416042a18092045c45b42758bde352206fc52106fe0a0c59240dd8c1e078c04d805f21e219a43a6838b052a17fc2fe83cd03c60a5415080dd01fa0c742c5806724b603fc77c853f1e0903761b790d50bb609d413c80df078e370c6f28ddf01ba0e3a1e3c67903220de407f925a81bf09e413a83c720ca0f841eb80df20a20e3c80143c784ea09e483280df078e0fb4826838f1ffd0f1e82a838f20090a860f1836f078e03f486a85850ae6144482a824304ea09e415090048b0b063c33c45739af6091400e802d031e4c22288d0d507da0f84826824304ea09e47ff82a1854241921e3c3210b163d7c6c883ed1ea103f647280fd07da0f84812438ba1e2183214ac3cd052a)) (q (ReplayFast.packedGroup 6 0x7ec0498fbb015e41242aa80ec80d7023c04981fb233e3a6a015c003053a00c4a3b4001805617840018091011e00047378fad01da02bc7d4814d00d63e5c30a814a800300ac00190dd0122023c05f8001053a03cc173801d05da44a42ec841f017a397473985871ce102f62128722800306ac048808f015e39747308e5903860004736855301d9000600080bd0122023c0b68d5d06ee09448b940bf8006024404780bf1cd605340358f951f0602441bb836710da22ac1af8f9e829b18ac31385d9235903b600180ec817f00ac2f1800301da02440478555017e052c31586270bb246b472c414b8a3e06c205fc44f0be620ec423846f0a662102015c091012610247c980bf029600ac7c8408d811a210a015c003005603b20a5c4250a3e086a015c091012600aa076c8430bee248a05fc09101263e4c2fd8409000602440498f79013615547c880af884a03b4231409b8122024c44b892f069a210c98a864d083e44a4046c5f3125500ae2aa8f78800702bc0158689011e02540498e9f011a000c75494930785000e04a802b011e02bc0018ec3011a05340fd8ec0800714ac28f808d015e00ac34481a9029a02540478ec1233e3aa40a5865b229e000c26b847922a252a47408ebf0aaa079c4974003812a023c34481a91ca23b040498e9f0136177c0de83cb00063a0401780bf02c245449c594a909ea3afc2aa87d8829702bc047809500560234344919f1d52147c0d48e51029a3b0411784a71d6e0f3404dc08f012a16bc1938e9080570534046851f015e00ac204808f0126467c74d852b0126023c20481a91c963a84884818b0b36129c117402b829a023428f80af011e1784015865b0cb20d9c20f94e321aa098c0a581a9013500ae046851f0bc200ac1b4826325464d7c22f4263829a02340578091011e39bc7398e6303f719ac0b8c8ab06b22202015c5e10a5600aa04dc17104e900ae0a6808d0a3e02bc0479109260610441cc802f005606a4a52818b04ea08bc0b88ebb1d66026c0fd8263112d07ee0d087590ab20f440fd841b11cd07ee29481fb117105c6117808f02e23af42538e5684eb023c7568ea71c9a129c48289110a662402015c14d011a147c0578091011e39bc7398e65005605c41b38e6282e319ac117892f0a62247a015c091011e453c0b88e63005607d20a6c51f015e024404790fb029a032c0ed81df0d1214ac0e18e591c8a44247338545093e134c20c89071aba09dc735414d8a3e1522046c52b04ea0a6428f80af081206741b5808d029a184414c93f724de10242ee819d072a10742324275815e023c04a809305323a7a131c35d125d08be447891106b621d20bdc5f511ad02be0578091012a14a428f822f02f6236444388d7250214cca22417b8bea248c0bd889a845f239c2fa893a83f7024404a92810a661d3c3d281fb088221b20fdc091012a4a043a8870101264a34438887327aa21ba0f3c091012a024c44b8913069a17449d8928c8363024404a8093114a251443f891b0aa24a320d0c09101261be40d08893123e4a3443b41a18df24484048809501264a0428483451101062e0d491090cb637b41cc417b812223cca28891682973a5c764858b1d7504fe0518078826719441a1411b90da0cc4408411982661494099805f000a13ec26c813f023601e43f681190a3249fc42f411b80be13cc27d84d90a46052c28c811b0f564f1c3e8411b8122023c08d927f04c6200439d86b924f1052e048808f0fee1f1446a828924f104fe099805f09f613dc00280a30f9104ce099813f000a017c26c80910296062c0bd81a101461f2427887cd045a11c429891a70e961d048a3841f26ea0cb43d841a180be1364048809500f2215c278885b109e11c429891a70e961d0430c841f22521a6c433417b80be136493f817b00f204643f681a10a56214a0d0c05f09b2025404893990742213a0bdc0950122499c3a5873500be13649cc927f0ce604743d5852b02f5062e0a580a30fa1052e0a5805f09f223b445c9141120216ac48f414b80be13e48a0815f09b2024404a808f03161d4435c8193034223ac9cc9279029614ac3fe41a180be13e404881a10b4e23f20d0c53108e2450402f84f903161d4435c874b0e821cd426c8091011e49e40d0841f228e169c46641a1a252078c9f78707100a14ac46e419383161d2c39a885b109e215c23893ef10c5062e048809524ce434c475413f8266244c497805f09b200140b4813f120a13c48a085d10fb2046c93f413f80be136404880950a7a142c970874b0fb21cd427c88bf0ba24e4449141338122023c02f8005026604fc0b487d9228213e448288bf0ba2147c28e880311b249e48958706827f04cc002813f0a3e14740c587ab10161fdc8a087fd099e1fd20c5c51f0a361fea09fc51b0a3a04fc0c588d10bea23ca0c5c05f09b20244047811d24f21ad439a848d1216052e0a5914102f70e443e2414b845e235209fc86b10ae214c03c914110b6133c4274133800a028a091c335103d040e44980f58a32225a059cbe3000e2c12051c0a301ea49ec07a832f01461764aca93d10cb6192c89480b306662ecc5d58bb7029614dc5d283bb095e1d0c3a2876f0f4a2ec433885bf0ad2040a051c32f0666047c0f180b3065e03d49ba8123181a028c0998bf10a6e052c32a8c0900be13642fa83bb17ae) (q (ReplayFast.packedGroup 6 0x11442f785590eba1d04255831f06ea302a04ed14109f6449cab2809d048e090c04d409d865a181a04dc09b04b2092c04e900c81374114132826f04d63fcc6ec90ef20250146196805117ee001404d4051866a0cb404d8221065a026c0028bbf00be450402884f909f62fa45ee81690bde0e945fd84e3288102be000844681370cc405e8331188e02bc1968bad26ba026a057c331188e0cc4057809b017b31f405ac5ef18f1026e19a81f70662518497a8c5f18ee02348948665013613d463c855f18d502be1988c790662311c32c809b0b8215a419a81f70cb619041088331065a31ac5d683b90ed61d942c08311074a04d462f409d814e411487782ac81370cc463d40958bea2bd203ec04700f9024e06382ee812313dc02f408d80a23302019c3bb0ca6023458e8033049a33fa028c08d163a01441968bfc80a3023458e800500a1023669f808d0bde350a046c08d000e2ff4019812b0bb24f6c8948cff1a3a35041d282f30ad5023600380a313ed00ce0198b1d09b2017c028c33118fd00ce0038bfd09b2017c1958c7e80570bcc34740038662047a000c119000600ac0008003065620d40038331101900062f9808d00a200cc0038001065605a4433809d0bb23b8c359914109b221ac96d885a811b00cc003808d011f0cac03c405186560142046c03300d7001c05140518066001c09f800709f63b8c2f9886680670cc42fb8824801f14c486984710ca60eec270940480070144000811901220254047800f0006247c40588ab125e00cc47e926708da1d440db86b903ca49e40dc87e710d6044c19b83108067003c0018521125d000e00780330006014403585d1124617d429388d880d7244c08c8091012a023c240926703ce1d4435c9279037222bc0b4403380a200cc48b80510a4605ea019c003012202540478093006601ac2fa852111e6499c2368751040a1ae443e9279037222bc431406b823201aa019c1190066148c44340338122023c049808d0ea21ae438081b9251a044c048808f0a4600cc43892792272214a046c091012a499c019c5230a422342001c0330e9e000a019c05100022004048809524ce142c3fd914f0ff9000e000800f100604643f880510dfe1e9400193b5053217ec291821a801f0144000811900661fc4405800f100100ce08c80af0066026c455403380a202bc0488095011a49a43589121250200ca046c0510232024404a808f1096224c94087510d7249e44458527011902be02881190122025404780af016a224c94087510d7206e4089913904c221b205ac11900a2000493486b103aa0682057c0510232024404a808f123e22ac93481eb0d6206dc89081a108d211b4238850705f623f4488852f0cb613c497a813b09a1014602880af10d6001c4198119066222aa057c1190122023c05780b5065e0cac3df851b111649e408e86b50e6a242c8a0888e816b13fc08c832b020502be02880011015014602881190a3a0236443806b8bea226a028c0510122024c03592690d621e6c37c928d011a147405a85f5126e02bc43e40b590e2238c057c2990216107c32680af0c8a4a24938850f06ae4b7c2f440afa4e617ec9da408d8be217bc28e88dc80d7000428e806a80a3046407a80510a3217bc491405182320cac046851900a20382046c519125501ae40285f50fed000e00081190122024c3f7928d0fe1000608c85250002147c035803300061d34000806b011a003c04dc32b10d5003e1ae800e811b024404a892f288e2412001c529000500ce195885e801f024404a9281233252f2001c4d90002147c0358003001e00cc27a852b011a026c42085f911ad026e1958192811b024404a89130ba222fc9f988d880671edc29585f90f89003e051800180020bec18880010066067489d82fb02761a7c28f806b001e001c047809300a2026c0f68e791cee391c1a583271cf501460038331103d00ce000913b05f6001c0358003012202540478f8506a64e9ca38829b00a204a409b809b011a3e0472c80330169026e19887b0811b07b4091405180160144916406b800600ae41b85f7113500060008091012a023c1b3802b011a22041ae806a811b0004015836701220254047835900d73e740df8ea88057024404a886d1156225c8c786ff0e9e4a0428f889280030244000852f005601ac436918f23421102035c02b000214bc048809300d6001c099811a80d700ac000852f0122024c1958133109100ae001802b00024cfc4978881108e22ac048836706b217cc4a282011ef607b43f3832b291221aa015c001267e0244049802b115622041b383591f1d00ae000933f005621b4048809306ce0d7c7c7402b80024cfc048809306ce0d747c74001812600ac000808d02e201aa046c09300560004046886d06ce0d74825408d81260004015836706be412a035c36720950006035841f0056000c000937b01190006015806b083e0004047809322520d9c74d87251f761554824400180560004057809a80d700ac000809b015e000405e806b037600ac04983671f763bcc0b991410f7e0cac19882ce817b0004015809b011e024c05783671d3502be1ae835f10d9026e0df88811156023c049919f06b23a6a035c5830056000400194e300d6026c0578911037e166c1dd88cc815f024404985370c9a21d498a888e80d700ac000806b06ce) (ReplayFast.packedGroup 6 0x24e1238ee922a605f2025c03f0642092c12c8051066a0cb4123804b1dd205f4797818126da0c5403c818500bd020e1a585a080970a7c01f8321063a094412c8335065a091c02582a3054e37ac8318f431d4a060406c8ef502423e641bf8364809700fc190831d046a0cd4198832d0096020c03c8bb327b63ce487c8bb7175605a427c8089aa222ea2041c04b007e0c841288259048e020c05f85b31bd606047a14083807e0c741288259048e103c23b90630302443418881850c82199a025c005007e0c8412b825104b2012c7a190ef1b31012e1be81dd066a0cb403c866327b60db4320929506a500fe01f837d009500fe025803f00da37ac65a826f00a20cd4198832d048e3ee43318093011240fc07982eb053e026c1548e99006e020a04dc03f04de01b46f5804b0cc60cb40498089207e03cc32092e529621b6a044c65b01123ee2049c0c31e7200140b440898a9e15540229044810707140ec86bd035e3e32025c03f00da37ac02882470d6e0dac01f806d196a37ac123805105d21adc049826f066a0cb4207847701c201e401f806d08ee09bc20782471bd6014435b82e9012632d419a8331065a4f6c79c80e11756152c0b48bb70a6e411201fc33506620cb40258ddb007e020c03c93db1e722edc5d581690a6e41142a28045081e0614821851b09b62ea2041c03f0096376c12380830112529c9ed9294811300fc0258ddb066a091c7c6808903023ee489c8ef106ce06b4810800d0996061405d8666811300fc0258ddb048e020e207836728e20dea01fc0050096376c19a8331065a091c03c80471d32017c09281871e7a3ee477881c901f2035c0d9803f0d39012e05b805106620cb404f80ed013e0994123804b21fe3ba41b380ef0b9e020c18a404b813e0144198824700964f6c79c81e3243e172c3c58c731926321429b809a8097012c1238088816f32d46f580b708ee0c7c6c5809f2a8e014419a8331065a091c17486b701c203b65da85cb17490386151821d04461b4c00693db1dda1b8205bcdeb00a2091c367809f80a20cb489381e3000a17142e58c0c80a304140028105017a041405b8331066a26cc89489b5137208b411a824101c2453c4d583a5013e199427989b109b20d9c00690170daa0eac28e805081c326d44d683b90ed61ccc2fa93911352149c4d5409f86620cd405b809f020a08b412386410cb6197c18889ad007a137c27085211361027e19a8331016e26cc89489b50b8204144dc809f0cd2198c32d89ad0a6e11ec05ec1310da502de082811b0c8202f433480ed2252046c32d80bd079a041434c8123016e09046f540b7820a0cc4123824302fa03d405f80e108ee02dc0fa40bf86ce51c437e40b7848e090c08280e108ee005c25d8119016d02f608d865b22520f34123810501fa02fc08d865f017a048c34c9129020a0cc4120852309320eac03b8625075903f608d865f020a091c320865b062200f405e87e10d3244a41988241061e03f490f936928e21e2c1e6881d0d46128462e84e718d903f6082811b0c8244a4120865f048e196c188803d017a1a6440983cd00ce0eac213813280cf03f418e80668267083c47d40bd8236197c08286410cb61a641988247188604cc6249383017904ce09183310bea148c6204123820a10e4198811b0cb631bc082869918c619043f0824709ba048c27d80bc824704141988c8d18de320429b843d099e1e9462c913d0a3a075422c411b820a1a64894833128c2199426c84f5023610e46318c6f191a320464484cf0992316439f87410a561ccc3a4875d149a242c28e845b00a1046e33284f509b2041434c946122520cc408d8c83192231c46328c4d0a6e10f4328846b27221e9439893dd2279046e33284f509b2041434c94610662046c14b8c7518ba31b4099940b02460cc40828c5d052e0e9411a91290bee2d2428e834704820eac1b3901682670cc40828c75074a195409193430daa112c02881298a3a3152091c357002e047e098926c8237195433284d928c2041434c8331023631a462185d107720eec29b87710ede1d143d1945d095d046e0829461066217d408c8c4918a231042958a450bee2d1428e834700a20984609411987721da49c84105866a0cb403c8331020a2ec45d2912922822ecc5d583b90ed61ccc2fa8ba72722149c5d44105866a0cb403c800f2252017c8a0809d09f605a493b81050232046c2fb85610b1e2cd208dcc0f17e6120c5f34119865a0cd403c800f2282027402f84fb02d2041493b839f074a517a085c563047504162038c0b17c22fb4267851d17a5040e2e085c5080d03d66288c91057e31d2076c1870621038687f852d24d902fe79c8105240213ec97182c711c2487a05ec03d0621027627c805e801f017c27d84f9013a45042dd84d900a2091c19680bd2252003c14b8bed17de2f6c42e83a50ad21954236863b05ee2e7c10183de801f44a41968169048e003c5e4840710a217d45dc852b145a0e7c13082031731003e32b853108e20cb405f80e1180e08d41dd800f228e10043a1876f070a16442fd85670bc9038632b832d27de0e94398911f0f361cf41dd84ab063e465c60740bf97c22f8c1dc9463228d02f619684f904d2450419684fb02d2078c2d8865700a214c423884d9017a30249f787310f361cf4255831f284102f632b853108e2))))) (q (q (q (ReplayFast.packedGroup 6 0xce083805f006613ec09f811900be00cc27d811f052227d208cc05f006613ec08c832f0761046608380dd8bde2fda019c051020e046404e914101ba046c5ee8be900662fec2288bf709aa0232019cbdd22522fdc5fc83a509c600ca08dc12300a2046406e811b024245040af8d17122a34f48948d3b015e0232091c0510232037408d914100be1364228808d1a2e0dd430b84c30be60d5c2fd8c2f27ee2dfa090c09d19f5046e08c809d02361aec2fb927716d9046e046811901ba01442f783a52282057c001811b0ffe29b450a80af26ea29da08dc5f700be13643eb8731023a023417986510d1e15e433b81f31a3649dc5ba40dd823202748a08051020e05a453a85d11a2a0bcc08e8003162e4dd469a8d33074a03740194119820e028c02f811909e2000c0da80430829046608c811b0119046608381188237046c29b805100be136408f8003036a4dd44f9860b13ea49dc4f885f71305047e08380a28237041c05189ee8233028c4f1410f80062b4a083c119000e041c087800500a20234003810500062b4c8a08b0b0bea029457a8523162d0416003810482331a64087c005000e000c569833302ed041e0018afe820b000c58c40fd80062aba07cc167033217dc5af40f587ca0142077c3e100a103b61f6805081d70fa402840e18006002206cc3dd00a1035e1fa805081a70f8c02840c5874a0142061c31f286501460618050817f14cc06b405180a202fc626805100060cac0eb8007178902fe203805103c649dc3c9405180a202fc628800303ae0cac1e2405183c6014406c840701a6001c28282d9018a0384075852b04b60cac51681691732098428e8bbe81d717d4a1b40c581a6036416c850504220314070c61108560efa062c0d324ee001c5d2826d0bf6101c60981f5256a17d43cf8c410dd214ac19782cd148a08b408e80c481b3101c06980d90006075c93b80e108e5036619580d881c30b64282842b0565036602880d9080e034c003879502d22e642fa8bb90a5614745168261177d036620380d30006075c003825b0d99035e23692cc81a7014420380d70656034a06bc007073d034e00181ef03ae49ec0f140c58256310a061c30b22520b7205fc30b05ba49ec02840bd80ce05a205dc0a3131d02de1998064814f0cbc4ed409f96e217dc685409b8bb20ac2049c3f306fd022e00180a30369022600181b4804f009c1b883731f7901c6038808918e2001c1958bee811302245bc85f71a4d022693b8d2d0bde349a038c00316210196631886518c601942e8912918ca15a40018acf000e3b8c9e88ba909b2196c1798c6918ba14dc62191c90bea197428e8c5280cb019400180a3159e053c4d54065800e000c567400f83960ae427786c1001d014600181d6800300040e8404b800220f2007c001018900363c1951c8007091c0018243048e000ca73912704ce548a001c335065a000c02c8335065a019403c8003001a1464007400d801a0cd4196806500f2000c28e800e801b0cb4032816900a2000c006835700be136403885b1074e012c608407180a20cb4033c1e3284e16a2032c0050007000c006803f817a0d9a006c051048e00fc032800d09f243ca006c06500a2078c1be800d048e0cc420b800300ce324c4538c8b18ce32141d284e711f213d463981a5099e140c04f807118b5019e1be805100ca091c20b8003007e176c198806718d2174487884f518ba130c08f8c1480cf0df40288065048e105c198806700d317bc640406786fa01440f180650006003419885ef09ce323447c84f518de130c08f8c1a80cb0df4028853b066a0cc42b8406181961f8489d814680b34504110404b865a097a006c061000a0184025824700a20cd419880590a76529c0aa81591f0a1adc971800d1362032c028824703c6022c16584510d5e417202cc04b00a2091c02c86b700d2057202cc24700ca0604030805900a20abc04f81e3007e09742ed865900cd01a603281830e99019603083110c8247fc8a0803f00a2091c03080590bb60c44320809b055e012c034809f04161674a30803124de078c34c814906624a540ae86b705960ce41d58065091e10b40498089149e292c52395111491019e0308699048e06040c1812f0f3a0c349248066813f026c430821d0dc1026e11192b8812701841239139062a436421080891dad016602c8183007e014412390f280b3091c030805105d20c543c886990096024c0c884f509f605740f1805905960f2419c4093848e01842d6831481130c743f984ca80c30df4001c051065a000a025c149066a0cc4196810901fe0184189807902a2024c025837d176e2e5c5d5946125ea0d7c044816880970cb401f80510662012a049c1070605018607f8109003600b4123922e8097192c32f865900be2ed45d98bb7172e08d443482f706be0ca201fc051007e0964128831d0096024c030847721de418a030c051007e096402580930642094412380611bd63d0c0c0809b109a498204dc061007e096412883211e8607740aa93db24b50186028803f04b2012c1908257048e0ba43cb838105d647bc06980eb01e636646b780612396060c02f4061807e095c12c8dbb066a0cc41968d830d4e06cc0308da9038e1242030c03f04b2095c70d8dbb064236641198061066a0cc494a8107294e42fc0c880a7021e12f40e6843f0765) (ReplayFast.packedGroup 6 0x1ec02485d1000600f407b8b0c8093001403e8367000e012203dc08900f6032c063818d02ba00b43e740898196553434c865f030e13ec3c58089062213ec0c38007024a1a64023800500fa0d9c3239247260201ac76b881d0d8e000c5098a11142e287c253951080d701f4002800700d502263c58007024a197c02380cb0692480c12a868d0c8e491c019842f000a01f41b38007103a3cdc28080030d5607fc7cd40858286375203ec2fb000a04c409c40558a4a14ac230401f8ba61d341e64013802619a200cc53313c9004e00f85270d32015403e85d90cca18fc0098019075e126c2328839032101f687980550cca18fc00c849b0a52149c0c880e9241a19d202ac699029a14848a7805f00aa01f4143809b0112017c8a780f9029a14842938531035e021433083cd191206c485a408580be118404290c281371a64195800315650226a088168810b04a40c58c5a80fb053429485210a4e453c02f85f703462da40b185f516ba288c2998057835e0ef202ac5270241013e01381b71f7d007e293801f0242013c332863f093a453ca6b918b00a9013e24d801f0cca19041888173049d007e027849b0806007a027d2970031007e293914f0926126c90b80130496007c11582810bb205bc158401f8a4e124c009914f0496126c042816f0136022a00cd14f0a4214a4293801f009e19a4a03801901d20a0410c404f9dc6118200fc527093a14a4009801f03a6453c02f866921c646f415982ab0d32535c02a401f8a421274294804f003d01560398088809f453c027869902ae535c0398104809f199432c8641229e0534143866900be0064876918b019651c40939503069e0822024c06b282d007e1638013229e199432c801923f601f200cc3cd00ed004e2908527003e453c009849d00920f240274013809a126c00c801b0a4e007c332914f00be1904009819102b205bc03c94131dc60ac2027c01f00ae0154027807705661184312866102a1092e29394f302b107860f081a884830364843423b835a1b520d0c4012736068211ac0c3232d08ce299809481bb444c38b80dc845f194c30785fd05ea10040d093bf0a7a4eca116c1b1095103760d880dd03b1088e2eb809c827704ec0848154844336bc06c8fc6843b3eac86485012181086e6be8f1101a63c0a104c06b0411083e70985011c31082e559832b15ad0826a0b82fc840f06c488f40bf8c9a15a405f4203800e028c10193ab006908167838eff03aa3c3a101c5d90131046608c85250122080400393ab24f616da08cc119040313ec02f41fb9c460fc46d441f783ee3f647f080d31b6907de0fb80d903a236ea0fbcdb301ae3f720fac23901a612220f9c1af0c2d027604e811883df323c0718c8a83db51c423341e78656303a081c0dd020600220f2c537035e52fa028c3fb00a1078e1fe805083b30fe402841d787fe01420eac3d100a107461ed80508393114c02841c787b201420e2c3d700a106f61f3805083770f5402841b987de01420dbc3d300a106c61dd8050835f138402841ad89ce01420d4c4ff0a9900ce28b803283431034019419d8a3200ca0ccc475006500f6003803c832b081c104408f8146023a07ec32b01f9064e05185d4831711440284181953217dc587410180a2005c1a8810124b211620bdc003067905de0ca80508103020402841738bb2022a0b8c4f9011505b69e8808a82cf0d741d340e38b7e0142007c0e3001d05864038a6882a30fdc028414d8a3600ca0a5c169056a2f320a3c51f006504de6058007165504d65f08007160504ce1d0805081ef13740284013802603da094c44b00a1048e868805082431764086411f865626ca08dcda30a0237f203bc07700a1043e1918050820f41641bb8fc481f303e463985ef18dd03e607c89ad00062b44095806518de44a403885691dc613649e8864b000e2eac1798051074a18ec32e85f5025103e600184b3014502d600181b506662b5204ac51d00650236a5892e680d7000c355403381f20254019805100d6149463b844b0a56315a035c0f9012a31e405a8c7d012a03e4087808d01f2014404a85d900d6053c9ed812b18ee31ac26a806480d7025407c806b135d02d607c8095016903e608d810701f217c469e4107820e000c08f811b00a2048493d8b170896048a090c12100a2046c209811f08c20e8c00280a30756155c02f91412aca15b484f4123811a000c002805101162bfc8a084d51615048608f811b00a2112c2268d36823f1494019411b823614ac019411b81f2337c2f78cdc8233001404540f9806649dc29580f8820f14a40194105800e000c0bb4095812a041404a832b17ed025601980030a560254019852b0656001c2fa8bce81fb000c19982ce81bb170c02840af8b8e0142052c44d00a100ce05785f701ba17d42f780330006029407e832b18ae31f412d8ad281fb041c00180a517f62f3c12d8aae81bb00cc0838b3906562d2a057c033020e046c5fb40a5820e028c02880dd020e046403c80a517ba04ac07e40a5820e046403c808d02d202bc052914117d1046619580af806603740838bad015e047c4d7812b065a2b4a057c03300ca046401980dd225231ec0468c771122041c5d6815f228201440578c6a823300cc08380a3135d0376083811901ba2fea08cc0330232046e1958c7882330cac01985ef18f9)) (q (ReplayFast.packedGroup 6 0x2341bf837d2282011c15281bf038206240ee81a706a64b92023c05f06fa023401280470306002c295852506fe0b540d58003000a0eac230836f00b1011e0e1818901064fc2012c37f011a0b6c16a837d00be009420c8087008e02ac1a593f080b300240ff802100b10236005852b0219019e8c38165039a3da202ccdff1fa23d5438990008037006c1be9141025a496c0c4400b8a5600340058059012e022a02cc05f09b200148a0820106fa49ec1ab814700062c5457e81ff0daa2c32005d2770015011e023948a8017002c2ec817a8017127c02c927724f644a4121800d044e002c0be833c80170dfc172837d24f6198c320808d00be011c0c3800b01a10166002847f00bd00fe01f800d016a49ec2d8800d012208040b48059016a49ec0339375000a017c26c80a5016e2f5c5e580dd17a902de0068091040205a405280b526ea001402f84d90be22f9460686530362447c29b8c10816b000c02c800d155217d455940a580b20034002810b04910226006808a80b314ac02c800d014a44a460480590112003430140898c1e016401f805f09b200345f68c0b0a4605a40c58089074e185c1ab838c814b0164006800517c2016401f800d17da28d46038c0b045206c408b846b00be136429b89030e7e1d0439987490eba029424340af831617b2052c45b01290276100808a81370804101408997da30242618ba280b3016493d800d012208040b48089018a025401f800d00062ab4298805f09b24ce4398873d08da00340018ab9018608ea048c00d027d022602c8005001a49dca2f40598bde00340088079040205a4002803f00be13645f88be508d6031424287310f36016404a8c1126ee06842184059801a01e41008169000a2f94062808900be136401f8bf108d6121439b876f0e321d9c02c85db181a091c32981b10ad2447c0ec81e30b1a16442c085350a72072401d82c500950226002800d17ca00fc5f8805f09b2449c3318c11181a192c030c537040d016600685bb0afe02bc8938c0c807f00340518058800b017c24a8004803300b433680ac800b017c27c8019000a4c5c1bf40058032024404e85d9000a149c230400580320534111805f000a13e4048914f007e480c0fc819b0bc900fe143803e80330dfc04e93750a52017c00284f90122453c16f82e100c246ac1e6910d0f32149c0a680a3050e11840f88019040a3f7c76294e52015018604e82e100be13e4048914f06fa5354044814d0a4e3314143846103e20182044c09d27564dd4294805f000a13e4286840501590186060801900c101f60dd8e0880d701ac06b81bd03a237ea035c06b1c0a0754707407b80f601f4044809b0372083c6d2409ba13214047d1408981ae06f408d407d80fa035c0de8e0280fb38640dc909e80f707ec06780eb043901ae07580d9212900fe01f804880c3427c86481b91c3101260248e031c3207547064049809203ac06c90928093427c0e290b0807f028c00c40218316029457b4011814600360018007001a00448a081b48023001403e8367001a453c001806b0112001c0af80b7016a13a40248021193e3f2c0088daf01ce05ac0ba94cf096a12f407f815504e6187c11080cb0066241c7e44021800e0014006914f00fa0d9c0358021002200fa024c003000e0ccc56e403f800614ac11881ff1bde05e47e240218e9a003601f800d01361a6401092950292000c03580890022032403d83cd018e060c03094a90a5610ac0244061801a0f34064801100d601846f7907501b241ca030c00d00d601ec04d802103be1a640018089079a001c03081fe809301ac04480071dae01245098a1f2a222842064c09b0d32008406491fd02b90326006920f01361a64010800300d602240ef83ab00c21a6437a4061802202540308df704824202006c00d01361a640108005000601ac04480070b0644a4008807b03be0b2c35b80c901da1a341d5809500c2407c6fb90612102094c84340ed800a000c0358089000e3f14083907520f2155456a40c9804201ec0ef809b22521a640028089000e1adc001859f03fe3f04030809480f701ec010409b8042000c0358007036a535c04d407b82ba488ca624021801a001c001807b036a1a64002806b01120414798802101de00440c48113025e0324692831901d903be003800300f603bc0da41058042001c001807b036a0c9418d80ed01df1364008818e81db0224003800300f606d434c800500d601f40088189022604bc0648b0d15aa2c941a685d108d6121c398879b0df20aec33b40c9800e0324076889f0f0a03e2076c06503d62842064c00715ba07ac50f402180d6008203dc06b00f50036003800c807f001401f40198032520c4ff40198a7a0062044c06b0111031e06380c91be203b483f40c9836e07146fa40c7a0ee37bc077907281134b8c00880050112518432c84fb00fa0d9c0018699000e148c1d581ff20ee37bc07783cd20e5022601f80888137032410980e681134b8c08280890622073c0644089820a4b8ca6b807b802205aa030c00700c215ec5864061800e14c429e8b24807b0b2c4464011800e00f40788010807b055c0038047007a5224097921f00c2070a01ec007007a004690f8011010d00f68a0803c8093001403e8367000e016c76b8003142d00f6065803d0f1606a40ce403d81121a6400380050aca) (ReplayFast.packedGroup 6 0x1941958be517c62f840d88f610ad20cea028c005000e02ec032402180060014010806500870cac09a403f800a0cac0324037800a0034a344021801a0084002806506561a5a012c00528ea0192010c00500ca0034a3a800b801a196c8a0816c800b002c041809b000a009402f8043001a00840518a0080430014041805f01360094021800b0bee00449d58986801717bc00580250106026c006818b0041002e00580250106026c002800d10aa00fc01b805f0086008402f84d90c42004404a82b0807f009401f85ef288500de2f78005004a029c01f402b85e6195406285690d41009604391410122009401580c5006e3554005803f00be13645428d2901424e4a01bc025005603140488083275645042ad85eb00b2017c26c80af0ef100ae048808327564504002803700562dcc2fb8d0c805700140158050806f001404180872756027a012c0832756021c0028025013e001404193ab004a450401b80518be62daa01bc091004a001404193ab010e0a14015c00500b2017c26c80af0be62dba012c09101064eac043914100b2002c02f84d9004a00dc331864b005601445448a7300c22a32028c00b031601442f98a2680a30164005805f09b203742f98a288057009401f805f09b200aa01bc03f00be136401585bb010e450400280590016017c26c8037151201440b0403780b2002c02f84d9031617bc5418a870bda29ba012c09101064eac043914100b2002c01f805f09b2003401280370b7619f420580518e6e1cc438c873d060a11ac32981b103b212a40c588a8806f0094108808700b2002c01f805f09b20c24246808d0e6e030438c806d010a043c0eb4025807e017c26c87d70e6e1c64398811d0122020c9d580872282016402880970c62192c00d8663006e062c0128d54806f16ec1088091010e4504041809b00b2002c02f84d903ae01b402e805300ce062478d8f55006e07a431982cb08c25214340854b04f208f42118f571e663d6c7a982c50171019e04391410106026c02f8183252a3bec10f842b08c1014e04193ab22820164005800d000a47f4aae8f4b290a062416f8279252a496c029806680a3017c26c803f0fae1cdc38c87310f3605240528211016a030403680510122020c9d580872282016405580b68183020c02c800b031200dc05640b780e254d42f7831f271a34aa05ac149007e017c26c87d70e6e19fc38c82110122020c9d580872282016400585bb03ae07640368189006e521416480ab00e254d42f7861d0bfa34aa055c7330eb6017c26c84a70ab1029601f809101064eac0439141031654d41be8357232e2e5410b8d54812f00fc02f84d90fae1cc439e809101064eac0439141014a11ac04b84ac814b54d42f785ea812f016401f805f09b211ac25581b10a6e2e4c10b8d52811b017c0c181852282020c02c8005051602b404682152aba01aa048c0832756020c04d808701a902360c4914100b2023410d8f111afa483c0dc8efa811b020c9d59141010e026c02c800d059600640ae4087a4f6020a042c05f030a061c8a08083010a021c93d86630c96020c9d580050136016402f84d9011a025c048839d241e54d40528d0b1aa218bc10340a5801600fc02f84d9000a02945ca8d13151a085c01540a58cc6192c002805900be136429b80a501c6074488f8d0e814b3c242fb81b11721025e04193ab011a0244a9a805f09b2001404b8d0b1aaa242c050c46b013a1cc204bc6630c96020c9d5800500be136415e890b018a1cc47808ee70e7a074436e40918106026c123800b007e017c26c800506de17449978d471a4611745c3408d8106026c0c580d4810f54940414085810654941bf8083048e021c0c5803f0612002c9d586c901360b8487791f5011a024429b80850d2608dc79640858106091c043800b0316023404885370cc6192c01f8309000a016402f84d9151229a40d88f2d223e49d40de900881070034045800b007e017c26c8005228208040018083161a284c58a8afd023a0214004818b0c4217c404a8af2810b000c8a0808324ee0602041c003000a016402f84d9012e02145828b09015e002493b8082810b025c001800b010a1cc439e87370ede11ac04b86570006016401f805f09b2027408a81b1095a0c8459580e30449027639e879b0a6e08d204bc003000a080402c803f00be136459080870ba211ac243873108fa2c7a042c03f00be136404240938a6e08b202cd375225203842f7800326ea003402c809d163d01669ba80032252153c02c914101be0b5a048c00b007e0014689811d15190236006800501b6450401f8a73023a33d2043c119001600fc002836f0ba204749974085a2264e4c0628a1881072a5c2fb8b0280fb150476f40679dae0c743f94059a6ea0222023c21f0912071411c4037801a001400e802d0289009610b847d1721008605189f88037193432780708017002c295852508c200941bf852b05fe1494877800b0006011c8a0801b00120084a0e805f001a060c1138e85001a028c00181ab053e02140508e930642394a00dc37f004a43bc29582ff0a4a011c00d9141001a028c00181ab000a017c1b7937505aa09fc049882703060f348fc817700d600dc6ff807d1c3500de02c80371d71016606c80d31d8e00de01b8066808f0034002808b04fe50aa012c37f001a023416a808b004a))) (q (q (ReplayFast.packedGroup 6 0x1114a038ee3001a028c000804b0aca19a42918665079a004c292819d0b76190403b80e902660a0c02981e101ea018c7df806f01d6003a025c04b026d013619580dc8097012c0a2801b088a062c01881b1035e14dc0408045009a0dcc06f8123063a0c7c2b4859128c612ba022c0450c1102061e68fda809b0f3407a4001a80e3b8c006813d0002050c025c13b065600ee05b818b01f500060068ee3088a04f409594070272483c05182471fb60394000804d20fe072c06680811c1602a413f8279216a4014819843500760b0c02540cda3ea0c74819404d848e3b8ca03813d241e003409c8fdb000204ac0a980e10216204c06c80db0c1a013406686a4800341b41bb80010c1a42e2000d06d088a10dc33d80a701da155400090b5008a41fa09cc13902650516033818b18220cac0484143836204ca09fc1b10a6e42d209dc16903163032052c0a5017104e60d7813782d204d419585ef01b904d619580a680a703dc0298036826700c42f7813181de0cac5f64031806203ba097c00d014600d2096c32b17e500c61958bf0805300c4014801d033d018e08080f4801f427477e909120d23f4c7588063086606cc00740f581ea41fc84281d520ed03d607a907d036e41d207ac0f5038e41ca095c0a3023a01e40c58104825314c429e8066816b02d407740eb80ca031409980ea800b00141054127800a1bc2092c00503d9048e00281ee820300140804023800a008a090c0050275047e00282fc823b00140c9411b800a1aaa08cc00505f1045e00281a4822b0014178405b800a016a00bc005002d01be002806e82270014418410f800a1162085c00528e10416002940e81ff001491f40fb800a320a07cc005149d03be00280f880cb001403240ed800a2282075c00518b1039e0028a4c81c300141b340df800a322a06ec0051901036e00282ec81b300141b540d7800a26ca068c005136d033e00289b8819300145d940c7800a2ed2061c005176103060028bb6817b00144da40b9800a322205bc005191d02ce0028a90814f00146424091800a324a034c005191901860028c9080430084534405780422992003c00d00d2029c1958057006e0d74030805d000e05a2030c06900ae029c1958003001a002c5f285ef026901765ed8ca5074d015e034832b016e024400684c500c2015c29480b280af01a40308091016e04ac195800d00ba05a429280570b710176034806106ba00341958091016e04ac26284f9229e01741d38bf10c1a17f4863405da29e06bc02e8bf080c301a4195800d0a52018205bc09100d2003405380ab09f2004a05ac0030c6d02ce02b8a36814f02448a0800500d2000c006832b014e2ae41ae8091155a03dc1d382fd09f6518432c8ab5079a02d2053c0690656003405b9375014e302460680e301722fc407b80b28173024405b800d00d20cac0538c09018a02e4328835d26ea196c97184f502d206b49a18389213a02ee297819921ca1332053c069065602dc00680b90ca20d7405392e302d206b49a18233076d029e034832b001a029c07b83a8814f02440068069065602e41ae93750bde2fb41d3816909f6029a05cc0690656000c09b800d016e01a4195952e816f0244034832b0006003400585d90cd214140a784d902d202dc24b8136816f0d741d383df17d902d60d890ae814f03dc24f8069001a0f3485781b1014d02ce6048c0d17e203140d891130e2e0762055c0030dcd029e2f780a58656301a04dc0050bde3222034c0050136024403484f5012e03e204dc005012201a427c806509ea13ec26c800d0cb2026c8a582fc8137001407c865908d6003404d914b265102760028c8d2a223202034d0f100260014032874d000a0294034809d001a03e41e690af03622ecc17980a70c1a431a053c005191e03e42358601014e4214055903b0642544431c8c830a7a0672055c00506ce065412240a7803619ac1b0831f063a0d7c06190c31ece40ec39f929503be488c86a87891f4e06a4786905703fa03ec35640a5800a027464985ef191901a6002809d014a453c9718065035a01a464240a5800a03e407b801300c9027e002800d082e0bf204ec0050122000c0069129001603e404b8ee3013a06bc07b82fd0a42019204ec00501f22b640d890af241e004c2cf909c812f001426c84f909f601942358097191a320404dc09d0a6e165204bc46b018a444c39b87310e32025c0718122812f0014648809d190502460028011001a022c03c80870a0a021404784b8811b01e42f78084810f0014008800d00f202142f78192810b001408f4083831651f2030c061147501b6002800d2651019e006800527fa05a2030c0571816018402b952e80c3001402b813f09f23b8c994405f8362176c85b405da29e0ea202bc527229e015c02e852100be2f342fa8bec80bf00140b4805f0bf607cc21d81290f4a2e9c3af81e480bf017c00d800502d206bc29b8061268615641ab875927ee1e6c03385f508ad019e0028ba702962e6a030c12900062aa202fc3c1068101762908057229e04fc27c8ee3000a02f4230816900ba06bc1d38357079a42bc1a88577070501765e685f117e1015e89483b68043008400385d1006e001429b805700c9016619580b280a30cac5f24007806e00fc0038003001a2aaa003c021000e01440a784fb1e72501c2dd8053800a) (ReplayFast.packedGroup 6 0x340a2401b800213e401084f5001e052426c800d0036007c4eb8196803f193c23585372675006e00084f509b2003424680a1006100462f7818b00990026007800d0012453c0154009800213f400784bd04e6003400480450bde014c0128120801314ac0a3848f00ce083423085330091000e0bf801f0022003400185d7079a006a001c00300aa17cc004401b80360004007801f0026004432f800d01aa0434017800705960574a7d8075005a042433686490ade52142ed402f8002003c009800d088a062c04a80310a620a1c024401b8002003c00d818309f2007c009800d022e035408691fd24b6057485f82cb022a0254003818b1f8204a4018401b801e007c00d402b82b600961658076803f000427a812e80230004008914f09ea50aa009c1852435004600f8011001e00040068117006a035427c8185004a0574016866d23fa01ac0038075051e08fc0be8012804b0b2c0ee81df022a001c0fb85551f81007e0079295002200049018035030a060c1e4868d005e0e4c0ae90bf00660b2c03d401b82b60b2c03f400f8002013c27a800f0102007c034800f004a0224000804f09ea006c006802b007600fe1958168807700ac00084d90a6e00ec0d8803e8077000426c803b1aa2062c0b3403b8002136400680c500e60cac09d402b800213640158043007602e40628072808714dc05781b100a2037a015c0fb011a0372007c025011201a4000804f09ea006c00f800f000a136402180ef00ba01e407d802b01b901e62ec8079018a03ac96d8733272614ac07340798bb21ea202ec00109b200340b480c9018614dc0d88051818a447a021c005004a01a4000804f09ea007c0068043018a0cac0b4805106ba08ec2fa8095179901462ec800109b21ea2021c025011201a4000804f09ea006c00f84d9001a0cac0b48c0717da06c429b803fa7fe441448140258002013c27a801f001e01a400282470ba201940128043004f0194006835d007e0174222850528bd0096034800f003e01942e880890002013c27a800d000a091c26c8025004e02bc028404f8022001403c865b27a203f402740798002007c00784fc80bf17bc02f400f801a000427c801100f2453c0348089000a007c082808501061764007808f01c603bc29b81b1079a558c85d4083800213e4043406780ce1184041800680d301a41958091003e000426c800d18161954008807909f213d45f38bf3018a17d40d88bd9223e04a404a409180d2022400681e680d3001403480ef0cb64f4400084f50022013a034c08900021364006801100c2030403480cf05e615a427c8065018a13b2027c04f01a10236235800109b200342b480c50bde444c06393df0e61022632c914b000901fe00680778256001a03ac0f301b501ce942911280df2a340488c11266e34c2036c05700021364006855d0eb61ccc48586c5098d017e051808f01ad0166604832b01bd014e0a080e1021e21540898ee4808b000400684f502390016000800d02e2007c00084d9001a000c045811f00b2001427a80c5016a444c23587310e7a17bc004912900da01cc32b8092803f000427d8099003e1764020c00109f6021a00fc00109f60222009c2d7001100063a680530002003487880b500e6017c334801f0cca00140d88641008a004c02c80f7018a0104848404580e602d40d88003023e06bc29b90b5008a152c83f81db069e046a02fc00d000243c4039874d016a01bc1e6810300bd01ce001812680df0004006874d016a003404581af013d01660558064800b000c002405581660cac5474053800201b2013c05900c900063a68001000e3b8c01382cb00a6481402a40539dc600040038027059648143e140278002001c7718077004e501c029809b004e03bc039852100ca03dc00080070cd21f0c90092230cca18f4a0383cd00a600340d8806f1e0a401418480c080e70154000800701e23b8c088406f845e046202ac02700a64e54039804f8bde035a013cee3004e042c0008111000d009e3a68001000e501c771800d079a01bc0278fbf004e01d402a921b23e6041c03f84a5026501fe32183711e2d015603a807f0002001ca0383cd00de013c771800d0026199432086f5020e04041a78055252a4dfc0c64081801a04ca03ac001000e3b8c03a939500ef032c088407580de3efc03a80130a460b4a03ac001000e3b8ca7e87c300e60ac2037c001000e501c77180f300de53f4306870924521992037c4a300a600040038ee3001a148c16593950f8601cc04640538002001ca038ee3001a01bc08e80750cd24b8c2dd80310026014c03b8fbf0506151c9ca40779dc601d40008007021624ca03ac00d1dc604740378001000e0b2c03a914f240a4e5203ac125065605a45f281ad00ea3efa037cee30122194400680c705e6037ca0380b70002001c0378077024a029c040914f0cb601940d680c5017e4d0c05d90768103029c1658125012202dc1e680310a9606c429b908080ef0034771940725c600c405b81b10122194409180df0a42148c0ce806500a60a4c3d3406f801a3b8c0489407016e037c2b48651018e0bcc091831d00de4b8c01881b10b221dac3c48471033901be7718091280e02dc0008007001a0b2c053874d079a00c42a581af027d00063a68000809b01340b44063801a012e09a8168801f028c04780bc8003)) (q (ReplayFast.packedGroup 4 0x4cba005c011000600149e886410bb2000400780070306061427d84f509f244a413887e5252a0b64171800b048a038c00e955d14fa02c40234011800600142ec800f0002001c0c284fb09f244a41388011048a03fcaae802900b641cc6f780d320f500460078001000e060c27a92950386000c00285d9030a004a004c0c5000600142ec800f0002001c27a929503060614894814909b2007c03880e30012070c0088013851a0a2c29582fe8023003c000800709ea000c00285d909f244a412280ff2aba00a400b907a8013000c00293d10c8217640078001000e13d494a84f9030606140af912904e200243f2800ba1aa176494a82d905c6091407f801d2aba0d54058802320f500262ec8247001a0a3414582d90db245d49cb807d0bee3ad2003c0032252003c000800d0116002c2ec801302b2006416c87e48007003c000800d00060614003805f0089001e000800f0026000e0208003001e0004006800909ea4a54003852b028e123c033820d08c20a1c299804924060f3400a865904f9001e0078001001213d494a818309f205240068011000e00f40928109069e006c2f78057021e04c404e803f000213641d384c100d9006e00084d9001a008402c80c500c601bc03980308023000400484f9001a00440108059018a009400d804a804b) (q (ReplayFast.packedGroup 3 0x26001800527a2192c2ec8001000e13ec007818509ea44a4138814909b200340048131014a11ac0d884ad0e7e1ccc889839d00d605dc04b8373097e544401f4009800600142ec8247001e000400384f5252a060c0c2912904e2003406280090026038c008800b091e05dc78090951f4a38140d8812d0071004600180050bb2003c000800709ea4a540c1818509f244a4138800d00221a54aae83ab085202b4282937c8027303c1958060802307d403e400b81f20cac51d4009818a000c00285d9048e003c000800709ea4a540c1818509f613e48948271001a00240b4801100160a3414582d922ea1b649cb80470656) (ReplayFast.packedGroup 0 0x180050002001c27d84f909ea00340048065006e1744195802717c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32191 : (runProg 6 (evenMask 217) (s32191,get4 s32191 0) p32191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s32191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4091,Z7541,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z4891 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨Z2834,Z6859,Z2834,Z2834⟩⟩,⟨⟨Z184,(R Z4419 u127 127),Z7779,Z184⟩,⟨Z1012,(R Z5041 u127 127),Z1012,Z1012⟩,⟨Z2136,(R Z5632 u114 114),Z2136,Z2136⟩,⟨Z3351,(R Z6940 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4591,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5150,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z5768 u114 114),Z2310,Z2310⟩,⟨Z3596,Z7150,Z3596,Z3596⟩⟩,⟨⟨Z574,Z4774,Z574,Z574⟩,⟨Z1659,Z5289,Z1659,Z1659⟩,⟨(R Z2584 u58 58),Z6745,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3825,(R Z7301 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4165 u114 114),Z7603,(R u65 Z25 65)⟩,⟨Z904,Z4921,Z904,Z904⟩,⟨Z1951,(R Z5525 u100 100),Z1951,Z1951⟩,⟨Z2911,Z6880,Z2911,Z2911⟩⟩,⟨⟨Z268,Z4457,Z7810,Z268⟩,⟨Z1077,Z5068,Z1077,Z1077⟩,⟨Z2194,(R Z5660 u100 100),Z2194,Z2194⟩,⟨Z3422,Z6979,Z3422,Z3422⟩⟩,⟨⟨Z461,(R Z4650 u114 114),Z461,Z461⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5173,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5797,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3670,(R Z7198 u80 80),Z3670,Z3670⟩⟩,⟨⟨Z641,Z4818,Z641,Z641⟩,⟨Z1723,Z5333,Z1723,Z1723⟩,⟨Z2647,Z6766,Z2647,Z2647⟩,⟨Z3883,Z7366,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4223,Z7627,(R u1 Z41 1)⟩,⟨(R Z966 u87 87),Z4971,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1996 7),(R Z5587 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6899,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4490 u100 100) u114 114),Z7835,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5105,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,(R (R Z5686 u100 100) u127 127),Z2226,Z2226⟩,⟨Z3472,Z7024,Z3472,Z3472⟩⟩,⟨⟨Z489,(R Z4707 u127 127),Z489,Z489⟩,⟨(R (R Z1470 u30 30) u61 61),Z5205,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z5831 u127 127),Z2426,Z2426⟩,⟨Z3719,Z7239,Z3719,Z3719⟩⟩,⟨⟨(R u110 Z696 110),(R Z4841 u100 100),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1789,(R Z5356 u100 100),Z1789,Z1789⟩,⟨Z2670,Z6798,Z2670,Z2670⟩,⟨(R Z4002 u100 100),(R Z7441 u80 80),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4286,Z7702,(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5001 u100 100) u127 127),Z983,Z983⟩,⟨(R (R Z2077 u100 100) u103 103),Z5610,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6921,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4542,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1226,(R Z5128 u100 100),Z1226,Z1226⟩,⟨Z2247,(R Z5732 u114 114),Z2247,Z2247⟩,⟨Z3547,(R Z7068 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z547,Z4754,Z547,Z547⟩,⟨(R u27 Z1572 27),Z5261,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2485,Z6717,Z2485,Z2485⟩,⟨Z3763,Z7275,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z751 71),(R Z4867 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R Z5376 u114 114),Z1827,Z1827⟩,⟨(R u117 Z2761 117),Z6824,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z4031,(R Z7481 u80 80),Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4103,Z7550,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4905,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1897 u53 53),(R Z5405 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2851 u53 53),Z6864,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z191 u100 100),Z4430,Z7789,(R Z191 u100 100)⟩,⟨Z1019,Z5048,Z1019,Z1019⟩,⟨(R Z2160 u58 58),(R Z5638 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,Z6946,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),Z4602,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R Z5156 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5774 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3635,Z7156,Z3635,Z3635⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4786,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),(R Z5297 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6750,Z2623,Z2623⟩,⟨Z3835,Z7307,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,Z7607,(R u65 Z29 65)⟩,⟨(R Z913 u114 114),Z4932,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1963,(R Z5550 u127 127),Z1963,Z1963⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6886 u80 80),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z289,(R Z4466 u127 127),Z7815,Z289⟩,⟨Z1114,Z5077,Z1114,Z1114⟩,⟨Z2210,(R Z5667 u100 100),Z2210,Z2210⟩,⟨Z3443,Z7003,Z3443,Z3443⟩⟩,⟨⟨Z472,Z4662,Z472,Z472⟩,⟨(R u27 Z1367 27),(R Z5180 u114 114),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5804 u114 114),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3690,Z7206,Z3690,Z3690⟩⟩,⟨⟨Z651,Z4827,Z651,Z651⟩,⟨Z1735,Z5342,Z1735,Z1735⟩,⟨Z2655,Z6777,Z2655,Z2655⟩,⟨Z3974,Z7389,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4259,Z7655,(R u65 Z63 65)⟩,⟨Z971,Z4982,Z971,Z971⟩,⟨Z2038,(R Z5591 u100 100),Z2038,Z2038⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6903,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4502 u100 100),Z7846,(R u71 Z319 71)⟩,⟨Z1182,Z5112,Z1182,Z1182⟩,⟨Z2234,(R (R Z5692 u100 100) u127 127),Z2234,Z2234⟩,⟨Z3498,Z7035,Z3498,Z3498⟩⟩,⟨⟨Z493,Z4734,Z493,Z493⟩,⟨Z1485,Z5238,Z1485,Z1485⟩,⟨(R (R Z2451 u103 103) u127 127),(R (R Z5842 u114 114) u127 127),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3735,Z7261,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z710 7),(R Z4846 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5362 u100 100) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2682,Z6803,Z2682,Z2682⟩,⟨Z4011,(R Z7456 u80 80),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4310 u127 127),Z7708,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),Z5018,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2083,(R Z5616 u127 127),Z2083,Z2083⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6926,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4554,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u87 87),(R (R Z5132 u100 100) u114 114),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2255,Z5744,Z2255,Z2255⟩,⟨Z3564,(R Z7075 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z553,Z4758,Z553,Z553⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5267 u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u57 Z2509 57),Z6725,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3784,Z7284,Z3784,Z3784⟩⟩,⟨⟨Z773,Z4871,Z773,Z773⟩,⟨Z1831,Z5382,Z1831,Z1831⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6835,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨(R Z4048 u127 127),Z7492,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4135,Z7584,(R u1 Z16 1)⟩,⟨Z864,Z4911,Z864,Z864⟩,⟨(R Z1919 u103 103),(R Z5416 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2884,Z6868,Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4437,Z7799,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5060,Z1023,Z1023⟩,⟨Z2166,(R Z5646 u127 127),Z2166,Z2166⟩,⟨Z3382,Z6965,Z3382,Z3382⟩⟩,⟨⟨Z436,(R Z4619 u127 127),Z436,Z436⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5160,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2334,(R Z5782 u127 127),Z2334,Z2334⟩,⟨Z3647,Z7165,Z3647,Z3647⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4790,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1698 65),Z5304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,Z6757,Z2637,Z2637⟩,⟨Z3854,Z7338,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4186 u127 127),Z7613,(R u65 Z33 65)⟩,⟨Z917,Z4942,Z917,Z917⟩,⟨(R u7 Z1981 7),Z5563,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6890,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,(R Z4470 u100 100),Z7824,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),Z5081,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2215,(R Z5673 u100 100),Z2215,Z2215⟩,⟨Z3451,Z7012,Z3451,Z3451⟩⟩,⟨⟨Z480,(R Z4674 u114 114),Z480,Z480⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5196 u100 100),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2402,(R Z5815 u127 127),Z2402,Z2402⟩,⟨Z3707,Z7218,Z3707,Z3707⟩⟩,⟨⟨Z657,Z4831,Z657,Z657⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5346 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2659,(R Z6785 u80 80),Z2659,Z2659⟩,⟨Z3979,(R Z7414 u80 80),Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4268 u100 100),Z7663,(R u65 Z67 65)⟩,⟨(R u28 Z975 28),(R Z4991 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2047,(R (R Z5597 u100 100) u127 127),Z2047,Z2047⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6911,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4515,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1207,Z5118,Z1207,Z1207⟩,⟨Z2238,(R (R Z5701 u100 100) u127 127),Z2238,Z2238⟩,⟨Z3505,Z7048,Z3505,Z3505⟩⟩,⟨⟨Z523,Z4743,Z523,Z523⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5247 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2459,(R Z5854 u114 114),Z2459,Z2459⟩,⟨Z3741,Z7265,Z3741,Z3741⟩⟩,⟨⟨(R u7 Z720 7),(R Z4853 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z5366,Z1819,Z1819⟩,⟨(R Z2692 u60 60),Z6810,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z4019,(R Z7463 u80 80),Z4019,Z4019⟩⟩⟩,⟨⟨⟨Z162,Z4379,Z7730,Z162⟩,⟨Z997,Z5024,Z997,Z997⟩,⟨(R u57 Z2095 57),Z5620,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6930,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4566 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5138,Z1235,Z1235⟩,⟨(R u124 Z2271 124),(R Z5755 u114 114),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3581,Z7105,Z3581,Z3581⟩⟩,⟨⟨Z557,(R Z4762 u114 114),Z557,Z557⟩,⟨(R u28 Z1611 28),Z5274,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3791,Z7290,Z3791,Z3791⟩⟩,⟨⟨Z780,(R Z4877 u114 114),Z780,Z780⟩,⟨Z1835,Z5387,Z1835,Z1835⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6849,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4071,Z7497,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4150,Z7598,(R u65 Z20 65)⟩,⟨Z885,(R Z4915 u114 114),Z885,Z885⟩,⟨Z1931,Z5514,Z1931,Z1931⟩,⟨(R u54 Z2894 54),Z6875,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4446 u114 114),Z7803,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1058 117),Z5064,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2177,(R Z5655 u100 100),Z2177,Z2177⟩,⟨Z3388,Z6969,Z3388,Z3388⟩⟩,⟨⟨Z453,Z4631,Z453,Z453⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5166 u114 114),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5791,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3656,(R Z7193 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z621,Z4796,Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5328 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6762,Z2643,Z2643⟩,⟨Z3875,Z7351,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4206 u100 100),Z7620,(R u1 Z37 1)⟩,⟨(R u27 Z935 27),Z4949,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u7 Z1990 7),(R Z5571 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4483 u100 100),Z7829,(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5087 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2222,(R (R Z5679 u100 100) u127 127),Z2222,Z2222⟩,⟨Z3458,Z7017,Z3458,Z3458⟩⟩,⟨⟨Z485,(R (R Z4690 u114 114) u127 127),Z485,Z485⟩,⟨(R (R u28 Z1420 28) u60 60),Z5200,(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2408,(R Z5822 u127 127),Z2408,Z2408⟩,⟨Z3713,Z7223,Z3713,Z3713⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4837 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1771,(R Z5352 u100 100),Z1771,Z1771⟩,⟨Z2665,(R Z6790 u80 80),Z2665,Z2665⟩,⟨Z3986,(R Z7421 u80 80),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4278,Z7697,(R u65 Z71 65)⟩,⟨(R u28 Z979 28),(R Z4995 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2055,(R Z5602 u114 114),Z2055,Z2055⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z6917 u80 80),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z337 7),Z4527,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,Z5122,Z1221,Z1221⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨Z3522,Z7060,Z3522,Z3522⟩⟩,⟨⟨(R Z543 u91 91),Z4748,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1554 27),(R Z5255 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6713,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3758,Z7270,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z745 71),Z4861,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z5372 u127 127),Z1823,Z1823⟩,⟨(R u124 Z2710 124),Z6815,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z4023,(R Z7469 u80 80),Z4023,Z4023⟩⟩⟩,⟨⟨⟨Z166,Z4392,Z7773,Z166⟩,⟨Z1003,(R Z5035 u127 127),Z1003,Z1003⟩,⟨(R u121 Z2125 121),(R Z5626 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z6934 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),Z4578,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5142 u114 114),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u124 Z2284 124),Z5761,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3589,Z7145,Z3589,Z3589⟩⟩,⟨⟨(R u28 Z563 28),Z4768,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5280,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u54 Z2567 54),Z6740,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3821,(R Z7295 u80 80),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z817 1),(R Z4883 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1839,Z5392,Z1839,Z1839⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6854,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4082,Z7532,Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4095,Z7542,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z4893 u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5400,Z1893,Z1893⟩,⟨Z2843,Z6860,Z2843,Z2843⟩⟩,⟨⟨Z188,(R Z4420 u127 127),Z7780,Z188⟩,⟨Z1015,(R Z5042 u114 114),Z1015,Z1015⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨Z3353,(R Z6941 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),Z4594,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5151 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5769,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,Z7153,Z3613,Z3613⟩⟩,⟨⟨Z576,Z4776,Z576,Z576⟩,⟨(R u1 Z1663 1),(R Z5291 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6746,Z2613,Z2613⟩,⟨Z3829,(R Z7302 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4166 u114 114),Z7604,(R u65 Z26 65)⟩,⟨Z907,Z4926,Z907,Z907⟩,⟨(R u110 Z1952 110),(R Z5529 u100 100),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2914,Z6881,Z2914,Z2914⟩⟩,⟨⟨Z269,Z4458,Z7812,Z269⟩,⟨Z1103,Z5070,Z1103,Z1103⟩,⟨Z2196,(R (R Z5662 u100 100) u127 127),Z2196,Z2196⟩,⟨Z3425,Z6987,Z3425,Z3425⟩⟩,⟨⟨Z467,(R Z4651 u114 114),Z467,Z467⟩,⟨(R u28 (R u27 Z1350 27) 28),Z5175,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5799,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3674,(R Z7199 u80 80),Z3674,Z3674⟩⟩,⟨⟨Z646,Z4819,Z646,Z646⟩,⟨Z1724,(R Z5334 u114 114),Z1724,Z1724⟩,⟨Z2649,Z6771,Z2649,Z2649⟩,⟨Z3884,Z7372,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4227,Z7628,(R u1 Z42 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4978 u127 127),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u7 Z1997 7),(R Z5588 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4492 u100 100) u114 114),Z7843,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5107,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2230,(R (R Z5687 u100 100) u114 114),Z2230,Z2230⟩,⟨Z3473,Z7026,Z3473,Z3473⟩⟩,⟨⟨Z490,(R Z4726 u127 127),Z490,Z490⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5207 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2440,(R Z5836 u127 127),Z2440,Z2440⟩,⟨Z3721,Z7246,Z3721,Z3721⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4842 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1790,(R (R Z5357 u100 100) u114 114),Z1790,Z1790⟩,⟨Z2672,Z6799,Z2672,Z2672⟩,⟨Z4006,(R Z7442 u80 80),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4291 u114 114),Z7703,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),Z5007,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5611 u114 114),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6923,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4543,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1227,(R Z5129 u100 100),Z1227,Z1227⟩,⟨Z2249,Z5735,Z2249,Z2249⟩,⟨Z3548,(R Z7069 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u28 Z549 28),Z4755,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1582,(R Z5262 u114 114),Z1582,Z1582⟩,⟨(R u110 Z2491 110),Z6718,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3764,Z7276,Z3764,Z3764⟩⟩,⟨⟨Z765,Z4868,Z765,Z765⟩,⟨Z1828,Z5377,Z1828,Z1828⟩,⟨(R u117 Z2764 117),Z6831,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z4038,(R Z7483 u80 80),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4119 u127 127),Z7558,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4908,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1903 117),(R (R Z5407 u114 114) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2852 117),Z6865,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z192 u100 100),Z4431,Z7791,(R Z192 u100 100)⟩,⟨(R Z1020 u92 92),(R Z5050 u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5640 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),Z4603,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5157,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R Z5776 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3642,Z7158,Z3642,Z3642⟩⟩,⟨⟨(R Z594 u80 80),(R Z4787 u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5298 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3837,Z7328,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4178,Z7608,(R u65 Z30 65)⟩,⟨(R Z914 u114 114),Z4939,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u110 Z1965 110),Z5552,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6887,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z290,(R Z4467 u127 127),Z7818,Z290⟩,⟨(R Z1123 u94 94),Z5078,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,(R Z5669 u100 100),Z2212,Z2212⟩,⟨Z3445,Z7005,Z3445,Z3445⟩⟩,⟨⟨Z476,Z4663,Z476,Z476⟩,⟨(R u28 (R u27 Z1395 27) 28),(R (R Z5182 u114 114) u127 127),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z5806 u114 114) u127 127),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3691,Z7207,Z3691,Z3691⟩⟩,⟨⟨Z652,Z4828,Z652,Z652⟩,⟨(R (R Z1759 u100 100) u114 114),Z5343,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2656,(R Z6779 u80 80),Z2656,Z2656⟩,⟨Z3975,Z7390,Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4263,Z7657,(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z4984,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2041,(R (R Z5592 u100 100) u114 114),Z2041,Z2041⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4510 u100 100) u127 127),Z7847,(R u71 Z320 71)⟩,⟨Z1203,(R Z5114 u127 127),Z1203,Z1203⟩,⟨Z2235,(R (R Z5693 u100 100) u114 114),Z2235,Z2235⟩,⟨Z3500,(R Z7038 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u27 Z503 27),Z4735,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1487,Z5239,Z1487,Z1487⟩,⟨(R (R Z2452 u103 103) u127 127),Z5844,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3737,Z7262,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4848 u100 100) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5363,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2685,Z6804,Z2685,Z2685⟩,⟨Z4014,(R Z7457 u80 80),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4311 u127 127),Z7713,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z988 28),(R Z5020 u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u57 Z2086 57),Z5617,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z6927,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),Z4555,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u87 87),(R Z5133 u100 100),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2257,(R Z5751 u127 127),Z2257,Z2257⟩,⟨Z3568,(R Z7078 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u28 Z554 28),Z4759,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z5268,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2521 57),Z6726,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3786,Z7285,Z3786,Z3786⟩⟩,⟨⟨Z774,Z4873,Z774,Z774⟩,⟨Z1832,Z5383,Z1832,Z1832⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6837,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z4058,Z7493,Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4138,Z7585,(R u1 Z17 1)⟩,⟨Z877,Z4912,Z877,Z877⟩,⟨Z1924,(R Z5509 u100 100),Z1924,Z1924⟩,⟨Z2885,Z6869,Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4439,Z7800,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5061 u100 100),Z1044,Z1044⟩,⟨(R u110 Z2167 110),(R Z5651 u127 127),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3384,Z6966,Z3384,Z3384⟩⟩,⟨⟨Z440,Z4623,Z440,Z440⟩,⟨(R (R Z1339 u94 94) u122 122),Z5162,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2336,(R Z5787 u127 127),Z2336,Z2336⟩,⟨Z3649,Z7168,Z3649,Z3649⟩⟩,⟨⟨Z599,Z4792,Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5306 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2638,Z6759,Z2638,Z2638⟩,⟨Z3861,Z7340,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4187 u127 127),Z7614,(R u65 Z34 65)⟩,⟨(R u27 Z922 27),Z4943,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u7 Z1984 7),(R Z5566 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6892,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,(R Z4474 u100 100),Z7825,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5082 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2217,(R (R Z5674 u100 100) u114 114),Z2217,Z2217⟩,⟨Z3452,Z7013,Z3452,Z3452⟩⟩,⟨⟨Z481,(R Z4675 u114 114),Z481,Z481⟩,⟨(R u28 (R u27 Z1400 27) 28),Z5197,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨Z2404,(R Z5817 u114 114),Z2404,Z2404⟩,⟨Z3708,Z7219,Z3708,Z3708⟩⟩,⟨⟨Z663,(R Z4832 u114 114),Z663,Z663⟩,⟨(R Z1763 u114 114),Z5347,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2660,(R Z6786 u80 80),Z2660,Z2660⟩,⟨Z3980,(R Z7415 u80 80),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4271,Z7668,(R u65 Z68 65)⟩,⟨Z976,(R Z4992 u100 100),Z976,Z976⟩,⟨Z2048,Z5598,Z2048,Z2048⟩,⟨(R u57 Z3032 57),Z6912,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4518,Z334,Z334⟩,⟨Z1208,Z5119,Z1208,Z1208⟩,⟨Z2239,(R (R Z5706 u100 100) u127 127),Z2239,Z2239⟩,⟨Z3506,Z7054,Z3506,Z3506⟩⟩,⟨⟨Z526,Z4744,Z526,Z526⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5248 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2461,(R (R Z5856 u114 114) u127 127),Z2461,Z2461⟩,⟨Z3754,Z7266,Z3754,Z3754⟩⟩,⟨⟨(R u7 Z723 7),Z4854,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R Z5367 u114 114),Z1820,Z1820⟩,⟨(R u124 Z2697 124),Z6811,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z4020,(R Z7464 u80 80),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z163,Z4383,Z7769,Z163⟩,⟨Z999,Z5026,Z999,Z999⟩,⟨(R u121 Z2112 121),Z5622,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z6931,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z370 71),(R Z4567 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5139,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u124 Z2274 124),Z5756,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3582,Z7109,Z3582,Z3582⟩⟩,⟨⟨(R u28 Z558 28),Z4763,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1612 28),(R Z5276 u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2548 121),Z6732,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3795,Z7291,Z3795,Z3795⟩⟩,⟨⟨Z783,Z4878,Z783,Z783⟩,⟨Z1836,(R Z5389 u127 127),Z1836,Z1836⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6851,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4074 u100 100),Z7498,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,Z7599,(R u65 Z21 65)⟩,⟨Z892,Z4916,Z892,Z892⟩,⟨(R u54 Z1936 54),(R Z5515 u114 114),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2897,Z6876,Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4447 u114 114),Z7806,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),Z5065,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z2180 110),(R Z5656 u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3390,Z6973,Z3390,Z3390⟩⟩,⟨⟨Z456,Z4639,Z456,Z456⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5169,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5793,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3661,(R Z7194 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z625,(R Z4798 u127 127),Z625,Z625⟩,⟨Z1706,Z5329,Z1706,Z1706⟩,⟨Z2644,Z6763,Z2644,Z2644⟩,⟨Z3880,Z7362,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,Z7623,(R u1 Z38 1)⟩,⟨Z940,(R Z4951 u127 127),Z940,Z940⟩,⟨(R u7 Z1992 7),(R (R Z5576 u114 114) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6896,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4485 u100 100),Z7830,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5102,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2223,(R Z5680 u100 100),Z2223,Z2223⟩,⟨Z3469,Z7019,Z3469,Z3469⟩⟩,⟨⟨Z486,(R (R Z4691 u114 114) u127 127),Z486,Z486⟩,⟨Z1447,Z5201,Z1447,Z1447⟩,⟨Z2409,(R Z5823 u114 114),Z2409,Z2409⟩,⟨Z3715,Z7224,Z3715,Z3715⟩⟩,⟨⟨Z683,(R Z4838 u100 100),Z683,Z683⟩,⟨Z1773,(R Z5353 u100 100),Z1773,Z1773⟩,⟨Z2666,(R Z6791 u80 80),Z2666,Z2666⟩,⟨Z3996,(R Z7425 u80 80),Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z88,Z4279,Z7698,Z88⟩,⟨Z980,(R (R Z4996 u100 100) u114 114),Z980,Z980⟩,⟨Z2070,Z5605,Z2070,Z2070⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6918,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4530 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z5124,Z1222,Z1222⟩,⟨Z2243,(R Z5719 u114 114),Z2243,Z2243⟩,⟨Z3524,Z7061,Z3524,Z3524⟩⟩,⟨⟨(R Z544 u91 91),(R Z4750 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1557,(R (R Z5257 u100 100) u127 127),Z1557,Z1557⟩,⟨(R (R Z2477 u46 46) u64 64),Z6714,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3759,Z7271,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R Z4862 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z5373,Z1824,Z1824⟩,⟨(R (R Z2715 u100 100) u114 114),Z6816,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4024,(R Z7470 u80 80),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z178,Z4396,Z7774,Z178⟩,⟨Z1006,(R Z5036 u114 114),Z1006,Z1006⟩,⟨(R u121 Z2126 121),Z5627,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z6937 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),(R Z4586 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5145,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2287 124),(R Z5762 u114 114),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3591,Z7147,Z3591,Z3591⟩⟩,⟨⟨Z564,Z4771,Z564,Z564⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5282,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2570,Z6741,Z2570,Z2570⟩,⟨Z3822,(R Z7298 u80 80),Z3822,Z3822⟩⟩,⟨⟨(R u1 Z823 1),Z4884,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1840,Z5394,Z1840,Z1840⟩,⟨Z2825,Z6856,Z2825,Z2825⟩,⟨Z4083,Z7535,Z4083,Z4083⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4099 u114 114),Z7548,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4897 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),(R Z5402 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2848 u53 53),Z6861,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4422 u100 100),Z7787,(R Z189 u100 100)⟩,⟨(R Z1017 u92 92),(R Z5044 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5635,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,(R Z6942 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),Z5152,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5771,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,Z7154,Z3620,Z3620⟩⟩,⟨⟨Z581,(R Z4778 u114 114),Z581,Z581⟩,⟨(R u1 Z1666 1),(R Z5292 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6748,Z2619,Z2619⟩,⟨Z3830,(R Z7303 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4167 u114 114),Z7605,(R u65 Z27 65)⟩,⟨Z911,Z4927,Z911,Z911⟩,⟨Z1954,(R (R Z5531 u100 100) u127 127),Z1954,Z1954⟩,⟨Z2923,Z6884,Z2923,Z2923⟩⟩,⟨⟨Z270,Z4459,Z7813,Z270⟩,⟨Z1105,Z5075,Z1105,Z1105⟩,⟨Z2198,(R Z5663 u100 100),Z2198,Z2198⟩,⟨Z3427,Z6990,Z3427,Z3427⟩⟩,⟨⟨Z469,Z4654,Z469,Z469⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5177 u127 127),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5801 u127 127),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3675,(R Z7200 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z647,(R Z4825 u127 127),Z647,Z647⟩,⟨Z1726,(R Z5340 u100 100),Z1726,Z1726⟩,⟨Z2651,Z6774,Z2651,Z2651⟩,⟨Z3885,Z7375,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4234,Z7630,(R u1 Z45 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4979 u100 100),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2030,(R Z5589 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6901,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4494 u100 100),Z7844,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5108,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,(R Z5688 u100 100),Z2232,Z2232⟩,⟨Z3475,Z7028,Z3475,Z3475⟩⟩,⟨⟨Z491,(R Z4727 u127 127),Z491,Z491⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5235 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5838 u114 114),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3722,Z7258,Z3722,Z3722⟩⟩,⟨⟨Z705,(R (R Z4843 u100 100) u114 114),Z705,Z705⟩,⟨Z1791,(R Z5358 u100 100),Z1791,Z1791⟩,⟨Z2676,Z6800,Z2676,Z2676⟩,⟨Z4007,(R Z7453 u80 80),Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4294,Z7705,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z985 28),(R Z5015 u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z2079 u100 100) u103 103),Z5612,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6924,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4550 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R Z5130 u100 100),Z1228,Z1228⟩,⟨Z2251,(R Z5738 u114 114),Z2251,Z2251⟩,⟨Z3550,(R Z7073 u80 80),Z3550,Z3550⟩⟩,⟨⟨Z551,(R Z4756 u100 100),Z551,Z551⟩,⟨(R (R Z1600 u87 87) u91 91),Z5263,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6723,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3776,Z7278,Z3776,Z3776⟩⟩,⟨⟨Z770,Z4869,Z770,Z770⟩,⟨Z1829,Z5379,Z1829,Z1829⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6832,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨(R Z4046 u127 127),(R Z7484 u80 80),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4123,Z7564,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4909 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),Z5409,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6866,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z194,Z4434,Z7795,Z194⟩,⟨(R Z1021 u92 92),(R Z5055 u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5642 u114 114) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,Z6952,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),Z4610,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5158,Z1322,Z1322⟩,⟨(R u110 Z2325 110),(R (R Z5778 u114 114) u127 127),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3644,Z7163,Z3644,Z3644⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4788,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5300 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6755,Z2634,Z2634⟩,⟨Z3839,Z7330,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4179,Z7609,(R u65 Z31 65)⟩,⟨(R Z915 u114 114),(R Z4940 u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u110 Z1968 110),(R Z5558 u127 127),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6888,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z292,(R Z4468 u127 127),Z7820,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),Z5079,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2213,(R (R Z5671 u100 100) u127 127),Z2213,Z2213⟩,⟨Z3446,Z7006,Z3446,Z3446⟩⟩,⟨⟨Z477,(R Z4670 u127 127),Z477,Z477⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5186 u127 127),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u110 Z2396 110),Z5808,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3694,Z7212,Z3694,Z3694⟩⟩,⟨⟨Z653,Z4829,Z653,Z653⟩,⟨(R Z1760 u100 100),Z5344,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,(R Z6780 u80 80),Z2657,Z2657⟩,⟨Z3976,Z7396,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4266 u100 100),Z7660,(R u65 Z65 65)⟩,⟨Z973,(R Z4985 u114 114),Z973,Z973⟩,⟨Z2042,(R Z5593 u100 100),Z2042,Z2042⟩,⟨(R u57 Z3029 57),Z6908,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4511 u100 100) u127 127),Z7850,(R u71 Z324 71)⟩,⟨Z1205,(R Z5115 u100 100),Z1205,Z1205⟩,⟨Z2236,(R (R Z5695 u100 100) u114 114),Z2236,Z2236⟩,⟨Z3501,Z7044,Z3501,Z3501⟩⟩,⟨⟨Z506,(R Z4739 u100 100),Z506,Z506⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5241 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z5846 u127 127),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3738,Z7263,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z714 7),Z4849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5364,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2689,Z6807,Z2689,Z2689⟩,⟨Z4015,(R Z7458 u80 80),Z4015,Z4015⟩⟩⟩,⟨⟨⟨Z141,Z4371,Z7714,Z141⟩,⟨Z989,Z5021,Z989,Z989⟩,⟨(R u57 Z2089 57),Z5618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6928,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4559,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u87 87),(R Z5135 u100 100),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2260,Z5753,Z2260,Z2260⟩,⟨Z3570,(R Z7080 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z555,Z4760,Z555,Z555⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z5269,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2522 57),Z6727,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3787,Z7287,Z3787,Z3787⟩⟩,⟨⟨Z777,(R Z4875 u127 127),Z777,Z777⟩,⟨Z1833,(R Z5384 u114 114),Z1833,Z1833⟩,⟨(R (R u117 Z2771 117) u125 125),Z6838,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z4059,Z7494,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4139,Z7586,(R u1 Z18 1)⟩,⟨Z879,Z4913,Z879,Z879⟩,⟨Z1925,Z5511,Z1925,Z1925⟩,⟨Z2888,Z6872,Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4442,Z7801,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),Z5062,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u110 Z2173 110),(R Z5653 u100 100),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3385,Z6967,Z3385,Z3385⟩⟩,⟨⟨Z450,(R Z4625 u114 114),Z450,Z450⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5164 u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2339,Z5789,Z2339,Z2339⟩,⟨Z3651,(R Z7189 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z609,(R Z4793 u114 114),Z609,Z609⟩,⟨(R u65 Z1701 65),(R Z5311 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6760,Z2640,Z2640⟩,⟨Z3866,Z7348,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,Z4191,Z7615,Z35⟩,⟨(R u27 Z926 27),(R Z4946 u114 114),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u7 Z1986 7),Z5567,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4478 u100 100),Z7827,Z296⟩,⟨(R u7 Z1132 7),Z5083,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2219,(R Z5675 u100 100),Z2219,Z2219⟩,⟨Z3454,Z7014,Z3454,Z3454⟩⟩,⟨⟨Z482,(R Z4682 u114 114),Z482,Z482⟩,⟨(R u28 (R u27 Z1402 27) 28),Z5198,(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨Z2406,Z5818,Z2406,Z2406⟩,⟨Z3710,Z7220,Z3710,Z3710⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4833,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5349,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2662,(R Z6788 u80 80),Z2662,Z2662⟩,⟨Z3982,(R Z7416 u80 80),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4274,Z7669,(R u65 Z69 65)⟩,⟨Z977,(R Z4993 u100 100),Z977,Z977⟩,⟨Z2052,Z5599,Z2052,Z2052⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6914,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4519,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1219,Z5120,Z1219,Z1219⟩,⟨Z2240,Z5708,Z2240,Z2240⟩,⟨Z3517,Z7055,Z3517,Z3517⟩⟩,⟨⟨(R Z540 u91 91),(R Z4745 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1499 u125 125),(R (R Z5252 u100 100) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,(R (R Z5861 u114 114) u127 127),Z2463,Z2463⟩,⟨Z3756,Z7267,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z725 7),Z4856,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1821,Z5368,Z1821,Z1821⟩,⟨Z2699,Z6813,Z2699,Z2699⟩,⟨Z4021,(R Z7466 u80 80),Z4021,Z4021⟩⟩⟩,⟨⟨⟨Z164,Z4387,Z7771,Z164⟩,⟨Z1000,Z5029,Z1000,Z1000⟩,⟨(R u121 Z2121 121),(R Z5624 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,(R Z6932 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z386 u80 80),Z4570,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),Z5140,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2278 124),Z5758,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3583,Z7126,Z3583,Z3583⟩⟩,⟨⟨(R u28 Z560 28),Z4765,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1614,Z5277,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6733 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3799,(R Z7293 u80 80),Z3799,Z3799⟩⟩,⟨⟨Z811,Z4880,Z811,Z811⟩,⟨Z1837,Z5390,Z1837,Z1837⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6852,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4075 u100 100),Z7499,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4162,Z7601,(R u65 Z22 65)⟩,⟨Z895,Z4918,Z895,Z895⟩,⟨Z1937,Z5516,Z1937,Z1937⟩,⟨(R Z2903 u64 64),Z6878,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,Z7808,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u87 87),Z5066,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2186 u122 122),(R (R Z5657 u100 100) u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3413,Z6975,Z3413,Z3413⟩⟩,⟨⟨Z459,(R Z4646 u127 127),Z459,Z459⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5171 u127 127),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5795 u127 127),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3663,(R Z7195 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z628,Z4813,Z628,Z628⟩,⟨Z1712,Z5330,Z1712,Z1712⟩,⟨Z2645,(R Z6764 u80 80),Z2645,Z2645⟩,⟨Z3881,Z7364,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4214,Z7624,(R u1 Z39 1)⟩,⟨Z947,Z4966,Z947,Z947⟩,⟨(R u7 Z1993 7),(R Z5580 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6897,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4486 u100 100),Z7831,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5103 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2224,(R (R Z5681 u100 100) u114 114),Z2224,Z2224⟩,⟨Z3470,Z7021,Z3470,Z3470⟩⟩,⟨⟨Z487,Z4698,Z487,Z487⟩,⟨Z1461,(R Z5202 u114 114),Z1461,Z1461⟩,⟨Z2413,(R Z5825 u114 114),Z2413,Z2413⟩,⟨Z3716,Z7225,Z3716,Z3716⟩⟩,⟨⟨(R u110 Z685 110),(R Z4839 u100 100),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1787,(R Z5354 u100 100),Z1787,Z1787⟩,⟨Z2667,Z6793,Z2667,Z2667⟩,⟨Z3998,(R Z7437 u80 80),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4280,Z7700,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z981 28),(R Z4997 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2071,Z5608,Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z6919,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4531 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R Z5126 u127 127),Z1223,Z1223⟩,⟨Z2244,(R Z5726 u114 114),Z2244,Z2244⟩,⟨Z3545,Z7064,Z3545,Z3545⟩⟩,⟨⟨(R Z545 u91 91),Z4751,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u27 Z1560 27),Z5259,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6715,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3760,Z7273,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z748 71),Z4863,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z5374,Z1825,Z1825⟩,⟨(R u117 Z2757 117),Z6817,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨(R Z4026 u114 114),(R Z7472 u80 80),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨Z179,(R Z4399 u114 114),Z7777,Z179⟩,⟨Z1008,Z5037,Z1008,Z1008⟩,⟨(R u121 Z2128 121),Z5629,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R Z4587 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5148,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u100 100),Z5765,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3593,Z7148,Z3593,Z3593⟩⟩,⟨⟨(R u28 Z565 28),(R Z4772 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5284 u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2576,Z6743,Z2576,Z2576⟩,⟨Z3823,(R Z7299 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z830 1),Z4886,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1842,(R Z5396 u127 127),Z1842,Z1842⟩,⟨Z2830,Z6857,Z2830,Z2830⟩,⟨Z4087,Z7536,Z4087,Z4087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4102,Z7549,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4902 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1895 u53 53),(R Z5403 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2850,Z6862,Z2850,Z2850⟩⟩,⟨⟨(R Z190 u100 100),Z4427,Z7788,(R Z190 u100 100)⟩,⟨(R Z1018 u92 92),(R (R Z5046 u114 114) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5637 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,(R Z6944 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R Z4598 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5154,Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5773 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3632,Z7155,Z3632,Z3632⟩⟩,⟨⟨Z587,Z4781,Z587,Z587⟩,⟨(R u1 Z1672 1),Z5295,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6749 u80 80),Z2620,Z2620⟩,⟨Z3833,(R Z7305 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,Z7606,(R u65 Z28 65)⟩,⟨(R Z912 u114 114),Z4928,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u110 Z1961 110),Z5539,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6885,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z271,Z4460,Z7814,Z271⟩,⟨Z1108,(R Z5076 u100 100),Z1108,Z1108⟩,⟨Z2207,(R Z5665 u100 100),Z2207,Z2207⟩,⟨Z3430,Z7002,Z3430,Z3430⟩⟩,⟨⟨Z470,Z4655,Z470,Z470⟩,⟨(R u27 Z1358 27),(R Z5178 u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5802 u114 114),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3689,Z7202,Z3689,Z3689⟩⟩,⟨⟨Z650,(R Z4826 u100 100),Z650,Z650⟩,⟨Z1729,Z5341,Z1729,Z1729⟩,⟨Z2652,Z6775,Z2652,Z2652⟩,⟨(R Z3927 u100 100),Z7388,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4251 u127 127),Z7631,(R u65 Z62 65)⟩,⟨Z970,Z4981,Z970,Z970⟩,⟨Z2035,(R Z5590 u100 100),Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z6902 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4495 u100 100),Z7845,(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5109 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,(R Z5690 u100 100),Z2233,Z2233⟩,⟨Z3495,Z7029,Z3495,Z3495⟩⟩,⟨⟨Z492,Z4733,Z492,Z492⟩,⟨Z1484,Z5236,Z1484,Z1484⟩,⟨(R Z2449 u103 103),(R Z5840 u114 114),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3733,Z7259,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z707 7),(R Z4844 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5360 u100 100),Z1805,Z1805⟩,⟨Z2678,Z6801,Z2678,Z2678⟩,⟨Z4010,(R Z7454 u80 80),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4303,Z7707,(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z5016,Z986,Z986⟩,⟨(R (R Z2081 u100 100) u103 103),Z5614,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6925,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4551 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u87 87),(R Z5131 u100 100),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2253,(R Z5740 u114 114),Z2253,Z2253⟩,⟨Z3551,(R Z7074 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u28 Z552 28),Z4757,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5265,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2507,Z6724,Z2507,Z2507⟩,⟨Z3780,Z7283,Z3780,Z3780⟩⟩,⟨⟨Z771,(R Z4870 u114 114),Z771,Z771⟩,⟨Z1830,(R Z5381 u127 127),Z1830,Z1830⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6834,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨(R Z4047 u127 127),Z7490,(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4126,Z7580,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4910,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),(R Z5411 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z6867,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4435,Z7798,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1022 u92 92),Z5057,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u110 Z2163 110),Z5644,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3376,Z6956,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R Z4618 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5159 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u110 Z2330 110),Z5780,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3645,Z7164,Z3645,Z3645⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4789,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1695 65),(R (R Z5302 u114 114) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,Z6756,Z2635,Z2635⟩,⟨Z3840,Z7334,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4180,Z7612,(R u65 Z32 65)⟩,⟨(R Z916 u114 114),Z4941,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1973 u118 118),(R Z5560 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),Z6889,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,(R Z4469 u100 100),Z7823,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z5080,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2214,(R Z5672 u100 100),Z2214,Z2214⟩,⟨Z3449,Z7011,Z3449,Z3449⟩⟩,⟨⟨Z478,(R Z4671 u127 127),Z478,Z478⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5191 u127 127),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2401,(R Z5810 u127 127),Z2401,Z2401⟩,⟨Z3696,Z7213,Z3696,Z3696⟩⟩,⟨⟨Z654,Z4830,Z654,Z654⟩,⟨(R (R Z1761 u100 100) u114 114),Z5345,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2658,(R Z6784 u80 80),Z2658,Z2658⟩,⟨Z3978,(R Z7398 u80 80),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4267 u100 100),Z7662,(R u65 Z66 65)⟩,⟨Z974,(R Z4990 u127 127),Z974,Z974⟩,⟨Z2044,(R Z5595 u100 100),Z2044,Z2044⟩,⟨(R u57 Z3030 57),Z6909,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4514,Z7852,(R u71 Z327 71)⟩,⟨Z1206,Z5117,Z1206,Z1206⟩,⟨Z2237,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2237,Z2237⟩,⟨Z3503,Z7046,Z3503,Z3503⟩⟩,⟨⟨Z515,Z4742,Z515,Z515⟩,⟨(R (R Z1496 u94 94) u125 125),Z5244,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,(R Z5851 u127 127),Z2454,Z2454⟩,⟨Z3739,Z7264,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z716 7),Z4852,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u103 103),Z5365,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2691 u60 60),Z6809,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z4018,(R Z7461 u80 80),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z161,(R Z4375 u100 100),Z7723,Z161⟩,⟨(R u28 Z990 28),(R Z5023 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u57 Z2093 57),(R Z5619 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6929,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u87 87),(R (R Z5137 u100 100) u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2269,Z5754,Z2269,Z2269⟩,⟨Z3575,Z7100,Z3575,Z3575⟩⟩,⟨⟨(R u28 Z556 28),Z4761,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1606,Z5272,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6729,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3789,Z7288,Z3789,Z3789⟩⟩,⟨⟨Z779,Z4876,Z779,Z779⟩,⟨Z1834,Z5385,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6848,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4067,Z7496,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u100 100),Z7597,(R u65 Z19 65)⟩,⟨Z882,Z4914,Z882,Z882⟩,⟨Z1928,Z5512,Z1928,Z1928⟩,⟨(R u54 Z2890 54),Z6874,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4443,Z7802,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),Z5063,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u110 Z2175 110),(R Z5654 u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3386,Z6968,Z3386,Z3386⟩⟩,⟨⟨Z452,(R Z4627 u114 114),Z452,Z452⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5165,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R Z2347 u125 125),(R Z5790 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3653,(R Z7191 u80 80),Z3653,Z3653⟩⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨(R u65 Z1703 65),Z5327,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,Z6761,Z2642,Z2642⟩,⟨Z3868,Z7350,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,Z7616,(R u1 Z36 1)⟩,⟨(R u27 Z932 27),Z4947,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u7 Z1987 7),Z5569,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,(R Z4482 u100 100),Z7828,Z298⟩,⟨(R u7 Z1135 7),Z5085,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2220,(R Z5677 u100 100),Z2220,Z2220⟩,⟨Z3456,Z7016,Z3456,Z3456⟩⟩,⟨⟨Z483,(R Z4683 u114 114),Z483,Z483⟩,⟨(R u28 Z1408 28),Z5199,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2407,Z5820,Z2407,Z2407⟩,⟨Z3712,Z7221,Z3712,Z3712⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4835,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,(R Z5351 u127 127),Z1765,Z1765⟩,⟨Z2664,(R Z6789 u80 80),Z2664,Z2664⟩,⟨Z3983,(R Z7419 u80 80),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4275,Z7678,(R u65 Z70 65)⟩,⟨(R u28 Z978 28),(R Z4994 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2053,Z5600,Z2053,Z2053⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6916,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4523,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1220,(R Z5121 u114 114),Z1220,Z1220⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨Z3519,Z7059,Z3519,Z3519⟩⟩,⟨⟨Z541,Z4746,Z541,Z541⟩,⟨Z1553,(R Z5253 u100 100),Z1553,Z1553⟩,⟨Z2472,(R Z5867 u127 127),Z2472,Z2472⟩,⟨Z3757,Z7269,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z742 71),Z4859,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z5370,Z1822,Z1822⟩,⟨(R u124 Z2701 124),Z6814,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z4022,(R Z7467 u80 80),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z165,Z4391,Z7772,Z165⟩,⟨Z1002,Z5031,Z1002,Z1002⟩,⟨(R u121 Z2123 121),Z5625,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z6933 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z387,Z4571,Z387,Z387⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5141,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u124 Z2280 124),(R Z5760 u127 127),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3585,Z7138,Z3585,Z3585⟩⟩,⟨⟨(R u28 Z562 28),(R Z4767 u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1623 28),(R Z5279 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3818,(R Z7294 u80 80),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z814 1),(R Z4882 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,(R Z5391 u114 114),Z1838,Z1838⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6853,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4079,Z7520,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4163,Z7602,(R u65 Z23 65)⟩,⟨Z901,(R Z4920 u127 127),Z901,Z901⟩,⟨(R Z1946 u46 46),(R Z5524 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2910,Z6879,Z2910,Z2910⟩⟩,⟨⟨Z267,Z4451,Z7809,Z267⟩,⟨Z1076,(R Z5067 u114 114),Z1076,Z1076⟩,⟨Z2189,(R Z5658 u100 100),Z2189,Z2189⟩,⟨Z3415,Z6976,Z3415,Z3415⟩⟩,⟨⟨Z460,(R Z4647 u127 127),Z460,Z460⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5172 u114 114),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5796 u114 114),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3665,(R Z7197 u80 80),Z3665,Z3665⟩⟩,⟨⟨Z631,Z4816,Z631,Z631⟩,⟨Z1720,Z5331,Z1720,Z1720⟩,⟨Z2646,Z6765,Z2646,Z2646⟩,⟨Z3882,Z7365,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,Z7625,(R u1 Z40 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z4969,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u7 Z1995 7),(R Z5585 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6898,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4487 u100 100),Z7834,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5104,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2225,(R Z5684 u100 100),Z2225,Z2225⟩,⟨Z3471,Z7022,Z3471,Z3471⟩⟩,⟨⟨Z488,(R Z4706 u127 127),Z488,Z488⟩,⟨(R (R Z1469 u30 30) u61 61),Z5203,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2423,(R (R Z5827 u114 114) u127 127),Z2423,Z2423⟩,⟨Z3718,Z7226,Z3718,Z3718⟩⟩,⟨⟨(R u110 Z687 110),(R Z4840 u100 100),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1788,(R Z5355 u100 100),Z1788,Z1788⟩,⟨Z2669,Z6795,Z2669,Z2669⟩,⟨Z3999,(R Z7440 u80 80),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4283,Z7701,(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z4999 u100 100),Z982,Z982⟩,⟨Z2076,Z5609,Z2076,Z2076⟩,⟨(R u124 Z3105 124),Z6920,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u7 Z340 7),Z4535,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1225,(R Z5127 u100 100),Z1225,Z1225⟩,⟨Z2246,Z5729,Z2246,Z2246⟩,⟨Z3546,Z7066,Z3546,Z3546⟩⟩,⟨⟨Z546,Z4752,Z546,Z546⟩,⟨(R u27 Z1566 27),Z5260,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u110 Z2481 110),(R Z6716 u80 80),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3762,Z7274,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z749 71),Z4865,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,Z5375,Z1826,Z1826⟩,⟨(R u117 Z2758 117),Z6822,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z4030,(R Z7480 u80 80),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z181,Z4411,Z7778,Z181⟩,⟨Z1009,Z5039,Z1009,Z1009⟩,⟨Z2131,(R Z5631 u127 127),Z2131,Z2131⟩,⟨Z3335,(R Z6939 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),Z4590,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5149,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z5767 u127 127),Z2295,Z2295⟩,⟨Z3595,Z7149,Z3595,Z3595⟩⟩,⟨⟨(R u28 Z566 28),Z4773,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5286 u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u54 Z2579 54),Z6744,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3824,(R Z7300 u80 80),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),(R Z4888 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1844,(R Z5397 u114 114),Z1844,Z1844⟩,⟨Z2832,Z6858,Z2832,Z2832⟩,⟨Z4089,Z7539,Z4089,Z4089⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32191 ok32191)
