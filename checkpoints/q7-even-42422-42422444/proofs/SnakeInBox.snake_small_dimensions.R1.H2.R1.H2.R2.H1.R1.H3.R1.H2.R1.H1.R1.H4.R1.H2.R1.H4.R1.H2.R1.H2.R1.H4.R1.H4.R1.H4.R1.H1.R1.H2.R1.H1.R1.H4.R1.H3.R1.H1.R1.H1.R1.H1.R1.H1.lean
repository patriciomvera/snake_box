import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41259 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 8781415882289246978086) (lf 90117)) (node (lf 86441664369572614550798358) (lf 1035951068658057312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8338874188302428700867) (lf 136350985551916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 9150639015030982262860) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 3288670247) (lf 112160387203096) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260804) (lf 112155958018100) (lf 114362968260804) (lf 114362968260804)) (node (lf 136904835899561) (lf 9150666044325327929434) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456905) (lf 954848891969896476) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 1035913683047710748) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731908) (lf 9150539923744552026166) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16174948529) (lf 8191246156226359771144) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677893641) (lf 1008906381149601846) (lf 1677893641) (lf 1677893641)) (node (lf 135252212498582) (lf 1053934678895394856) (lf 135252212498582) (lf 135252212498582)) (node (lf 6241869853) (lf 14227783764) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 7674728321559367811092) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3260743) (lf 8781541985277836836906) (lf 1597573)) (node (lf 123156108116112) (lf 1080992562758418538) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026937276495052932) (lf 1080958476085805100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 8486511196778003169364) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121824393) (lf 9150539907251877609496) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 119852807929908) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 9150666050922397696102) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 11275427880) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 65427317907527) (lf 8634103147273783115830) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969714099905612644488) (lf 14228217940) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 991257) (lf 8412670153098246389800) (lf 991257) (lf 991257)) (node (lf 6376054863) (lf 125358956118106) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 792718200034066458) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 8781560010671462629438) (lf 2483134469)) (node (lf 55528894308389) (lf 7527028270378879615000) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 8634112148975479734316) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 1035947767908483158) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3375485) (lf 385035) (lf 385035)) (node (lf 90068884532267570048622602) (lf 9150593950447406153752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716465226540220432) (lf 1080987063388209204) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7449927727) (lf 7231799291609604079624) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657349) (lf 1053936880133685292) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030849709) (lf 8486484144393913319452) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987498008) (lf 8633995063081749282874) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712016089) (lf 909804095509135372) (lf 16712016089) (lf 16712016089))) (node (node (lf 981870491076804746) (lf 1008918476045942860) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 104466155389082) (lf 8634103139577201721384) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287299617) (lf 136354877866086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 7969741125347505913888) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3318163) (lf 8191327260602071187536) (lf 1237127)) (node (lf 100617059377319) (lf 918817891967991832) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 1026922976333217844) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454243881) (lf 1080992560946430038) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 702645114081869848) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 94568469331996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167571) (lf 116560447045686) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 6494001586253917896712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279781031942) (lf 123154631229492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 9150638988642703196188) (lf 3557187605) (lf 3557187605)) (node (lf 12765570287955625000986) (lf 8486529196882861523002) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227907) (lf 8559982885914686996500) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 128651921014870) (lf 88521223348365) (lf 88521223348365)) (node (lf 401441) (lf 1053936877918650412) (lf 401441) (lf 401441)) (node (lf 6913040483) (lf 8265123241897275113548) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 891806189405683748) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 7674737338654227218470) (lf 548871)) (node (lf 2214830105) (lf 1080987064931844192) (lf 2214830105) (lf 2214830105)) (node (lf 11953940561512599404548) (lf 954857684774584364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603338648727093284) (lf 1026937269984608340) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 7046766631) (lf 123155503644696) (lf 7046766631) (lf 7046766631)) (node (lf 112713499443340) (lf 1035940071326974004) (lf 112713499443340) (lf 112713499443340)) (node (lf 1117024664621449384) (lf 8634112177562782056544) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14027202705) (lf 1008892087766876188) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 8855256896282189807644) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429617172) (lf 1053942375477067830) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 974899) (lf 8191327221019652587528) (lf 974899) (lf 974899))) (node (node (lf 5972893705) (lf 102263910219834) (lf 5972893705) (lf 5972893705)) (node (lf 450601) (lf 116559507521576) (lf 450601) (lf 450601)) (node (lf 6241820749) (lf 126458065109076) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 8191327227616722354196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3195211) (lf 8560262121186212380714) (lf 1204363)) (node (lf 2885984291) (lf 1117024658312331376) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 8486484153190006341676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 65427854647335) (lf 8486529211176512684116) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768366002312) (lf 1035911484024733720) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040730831) (lf 128649974693940) (lf 16040730831) (lf 16040730831)) (node (lf 130857655943338) (lf 5682227753418909384712) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801122323) (lf 1053934681110429736) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 9150503880653881835548) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 9150620988537844842550) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 8191020978444014092300) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490711117960) (lf 15301640199) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576115739) (lf 1053934678895673384) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269373646) (lf 136354072559706) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326235) (lf 8781442897289941483546) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 8781650082664010203198) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 8412471985918548705304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 9150638997438796218412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 1026943867054456918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 8634112137980363456536) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595533) (lf 1080989262411497524) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090799) (lf 5903651732698609958920) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 702645114753925252) (lf 100064886702132) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132503030833297) (lf 8412724189696705167388) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930329) (lf 8412670162993851039802) (lf 136904298930329) (lf 136904298930329)) (node (lf 7449862207) (lf 7305676342096147333132) (lf 7449862207) (lf 7449862207))) (node (node (lf 1286173) (lf 116557561380948) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 8855491090059883266088) (lf 516151) (lf 516151)) (node (lf 12986944728738332016672) (lf 8043735291414593568844) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260711) (lf 8191210140623480274976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 8781695132953935151192) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 1008889885857579032) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1116994970222805044) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 8486511200076538052698) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435957261) (lf 83571943833624) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 125356540198966) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662138960) (lf 6494019600652427411464) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100065759912070) (lf 128651921014836) (lf 100065759912070) (lf 100065759912070)) (node (lf 3691405351) (lf 774711500656181288) (lf 3691405351) (lf 3691405351)) (node (lf 122610245066955) (lf 9150620990736868098106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 7010483405318030360596) (lf 3482023) (lf 3482023))) (node (node (lf 86321998758028) (lf 136348502523990) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 8633895976193365557292) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 8855419052257054507084) (lf 6913024035) (lf 6913024035)) (node (lf 3244337) (lf 972874282441244708) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8560262118987189125158) (lf 286739)) (node (lf 87046200935750735069642768) (lf 1053967666459263076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 8486457131592242069548) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718603460) (lf 1117009263874195540) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 57727649128485) (lf 131951596797976) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 116554004594740) (lf 5436465223) (lf 5436465223)) (node (lf 58830516477995) (lf 9150639026026098540640) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1812127763) (lf 1080949681536499740) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 8633913981795782049820) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 8486484158687564480566) (lf 118761551708356) (lf 118761551708356)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929289) (lf 1035930178205564986) (lf 88520954929289) (lf 88520954929289)) (node (lf 434217) (lf 125355600674856) (lf 434217) (lf 434217)) (node (lf 53332690034775) (lf 14630469718) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293461) (lf 8191075027137100775446) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3457357) (lf 8191210149419573297200) (lf 1597587)) (node (lf 6644097059) (lf 85772107743256) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 8412724198492798189612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 8634112170965712289876) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (node (lf 127555161366664) (lf 8265123213309972791320) (lf 127555161366664) (lf 127555161366664)) (node (lf 14966972615) (lf 1026940568519524404) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 8781280757807751200776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190509573) (lf 94567060111404) (lf 46731190509573) (lf 46731190509573)) (node (lf 62125695672361) (lf 8855392004271011168284) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 116560715481146) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 6125012663782550487052) (lf 16712130743) (lf 16712130743))) (node (node (lf 85231410240267290920763402) (lf 15435874315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 8634058103580927934504) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967062734) (lf 131956428636256) (lf 14967062734) (lf 14967062734)) (node (lf 3473693) (lf 8781505947684724785178) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 8191327254005001420868) (lf 13221601413)) (node (lf 56628540203047) (lf 7822194189957278826520) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 981884780365135924) (lf 120410282221763) (lf 120410282221763)) (node (lf 8781695141208057757862) (lf 1117015860944044118) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 756690502795198492) (lf 102816082649251) (lf 102816082649251)) (node (lf 132506252353681) (lf 1117019159478976564) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994799) (lf 7453178234893030866952) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238247673875) (lf 425995) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855234388183685070992) (lf 8486529180390187106332) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136354476007576) (lf 1080966172667199546) (lf 136354476007576) (lf 136354476007576)) (node (lf 210014103650366) (lf 8191327223218675843084) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888187405) (lf 1035944471588290644) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192430) (lf 11543150636) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025179297) (lf 8634031101774372962380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 8191327234213792120864) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061028098951421958) (lf 3424613) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322021408760414342) (lf 1080947480969248792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052440094493458500) (lf 14630469684) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789404901) (lf 8634103167064992415834) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 10201686040) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 819740897712701468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569923) (lf 136351656640566) (lf 14698569923) (lf 14698569923)) (node (lf 16175194345) (lf 8191120055436793167880) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677910037) (lf 837769595577647158) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 9150359772062875484200) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 13690912844) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 8560009907512451268628) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 1035947770391609434) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 9150422824656682041388) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 8855446073854818779212) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 1071961172301299748) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 7969849217236121141290) (lf 1106053)) (node (lf 123705863905425) (lf 1053968765970890854) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 981879282807259180) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273482311) (lf 8634058127770183745620) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670217) (lf 954846689658306584) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 1035944469373550644) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 8855491123045232099428) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10134659219) (lf 774711504212951080) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 8412724203990356328502) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510632146) (lf 6272559594774731063308) (lf 16510632146) (lf 16510632146))) (node (node (lf 119307817394325) (lf 13691347020) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120606761) (lf 136350717116456) (lf 8120606761) (lf 8120606761)) (node (lf 53332690001951) (lf 15704342614) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277079) (lf 720660605190799386) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3244369) (lf 8781650074967428808752) (lf 872488965)) (node (lf 124256223805603) (lf 8412417942723020161048) (lf 124256223805603) (lf 124256223805603)) (node (lf 126457193447558) (lf 9150593961442522431532) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407277777063) (lf 9150639019429028773972) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 9150566928849641881624) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 1117012562409111604) (lf 1712209) (lf 1712209)) (node (lf 7449960551) (lf 7969660047360073564168) (lf 7449960551) (lf 7449960551))) (node (node (lf 83418980840616371656237060) (lf 1008900883591462956) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62125695639569) (lf 1080949679992782876) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287332377) (lf 131953878499386) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121032793) (lf 720652908609404940) (lf 8121032793) (lf 8121032793))) (node (node (lf 120407060603027) (lf 16644104312) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752216234) (lf 8486511172588747358248) (lf 12752216234) (lf 12752216234)) (node (lf 53332690018385) (lf 131956697071716) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 8560262112390119358490) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3473755) (lf 8191327257303536304202) (lf 188423)) (node (lf 88859811120685952419553286) (lf 8855211858086892765208) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314768067) (lf 1116992771199516724) (lf 129207314768067) (lf 129207314768067)) (node (lf 1908841) (lf 1117018059967332438) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 3506559) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 8412471988117571960860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8855446076609906966672) (lf 837769592020877366) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1080995317913600174) (lf 7969714090555602108424) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84022336846697872777953286) (lf 116557561364532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 8634112140179386712092) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 8486511182484352008250) (lf 51133398212635) (lf 51133398212635)) (node (lf 16644964576) (lf 693635708891643924) (lf 16644964576) (lf 16644964576))) (node (node (lf 10478164982626875768844) (lf 1117009265149542484) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015844192430) (lf 981879282806980652) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101272225) (lf 1008918473160179788) (lf 15101272225) (lf 15101272225)) (node (lf 3326251) (lf 8781650066171335786528) (lf 3326251) (lf 3326251)))) (node (node (node (lf 684626317392527492) (lf 3424615) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 9150404799263056248856) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 15704342580) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789404841) (lf 8855473103149164445786) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715085) (lf 85770967089180) (lf 10805715085) (lf 10805715085)) (node (lf 11812577450) (lf 85767678754844) (lf 11812577450) (lf 11812577450)) (node (lf 51132995625029) (lf 8855355989767643299894) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507191877809) (lf 8191147077034557440008) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910025) (lf 12214951990) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 92364748521512) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 126457528238156) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 8191147083631627206676) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1080983766665396314) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 119858310889516) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 9150611993433217990732) (lf 15772442819) (lf 15772442819)) (node (lf 3277113) (lf 1071975465952673828) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 7305703377987562766374) (lf 155653)) (node (lf 1318945) (lf 1035951068926492768) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 9150666036628746534988) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 981896874993221684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117024664621465828) (lf 8634103170363527299168) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14026940553) (lf 954848892238331932) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 1053928081825628188) (lf 3288719403) (lf 3288719403)) (node (lf 12544200349672429731860) (lf 981884780365398070) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1085498367650955440) (lf 8781541966586139164680) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 1035927979182309430) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974220062870) (lf 1080956277062271016) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 119860995244116) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7674755343157132083220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3293511) (lf 8781559999676346351658) (lf 1204359)) (node (lf 123156108083344) (lf 1117021359509012586) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026937276964839556) (lf 1116987273641639980) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 8634085149367948017748) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104984289447) (lf 981868287690981400) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448523) (lf 123151745466420) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 9150666053121420951658) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161240211) (lf 92368305569832) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 8855464076158700388406) (lf 52232641372183) (lf 52232641372183)) (node (lf 974951) (lf 7453151215494289850380) (lf 974951) (lf 974951))) (node (node (lf 972865490711134356) (lf 14630838362) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11511308763640348606488) (lf 8486457129393218813992) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6376054815) (lf 126458467762266) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 7010510430214329516058) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 8191327250706466537534) (lf 4630618117)) (node (lf 55528894341157) (lf 7822176175558769311768) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 8855473077860397006892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 1053962166686400598) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385031) (lf 3391869) (lf 385031) (lf 385031)) (node (lf 90068884532267569981440010) (lf 8486529178191163850776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487312) (lf 1117015860944044084) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 110620845065368920025317422) (lf 7453160220494521352200) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525703317) (lf 1080958477897957420) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 8634058096983858167836) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930389) (lf 9150503897146556252218) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708339416) (lf 999876089398722572) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 981886983818403978) (lf 1026932874555457612) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564735) (lf 9150611973642008690728) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 131957099724906) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 7969786161343779700768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3375457) (lf 8781650092559614853200) (lf 1368199)) (node (lf 127005338443943) (lf 954846689523826712) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 1035930175722176564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642341) (lf 1117021358502264918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 756688309341978648) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 12214517814) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 7453232278088559411208) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834835) (lf 125353386082356) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557072917) (lf 9150666010240467468316) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287955624935450) (lf 8855464078357723643962) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3252619) (lf 720657306655916052) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 128652189450326) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926021586976) (lf 1116987273641361452) (lf 175926021586976) (lf 175926021586976)) (node (lf 7181475939) (lf 8412697194487219961932) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 909820588183601188) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8781541983078813581350) (lf 155659)) (node (lf 6509830173) (lf 1080987065200279648) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 8043735273822407524396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474425541) (lf 1035944469373567060) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1155211) (lf 3506539) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 125354526933016) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362968211596) (lf 1053954470104891444) (lf 114362968211596) (lf 114362968211596)) (node (lf 1925227) (lf 8855473106447699329120) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252833928) (lf 1026906486007955484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 9150404801462079504412) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 1080963973643943990) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 8781623031379431981064) (lf 811091) (lf 811091))) (node (node (lf 88520954929301) (lf 981886982677020730) (lf 88520954929301) (lf 88520954929301)) (node (lf 450585) (lf 11274993704) (lf 450585) (lf 450585)) (node (lf 6241820701) (lf 128657088397396) (lf 6241820701) (lf 6241820701)) (node (lf 3522835) (lf 8560289130689348747284) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335435) (lf 3244363) (lf 8781623050071129653290) (lf 1335435)) (node (lf 3422855203) (lf 6198808653873847435288) (lf 3422855203) (lf 3422855203)) (node (lf 12027736546106338197510) (lf 8634058105779951190060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798918) (lf 8634103163766457532500) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 127555161366694) (lf 1053925882802651160) (lf 127555161366694) (lf 127555161366694)) (node (lf 13893198023) (lf 131948912230452) (lf 13893198023) (lf 13893198023)) (node (lf 129207784521898) (lf 5903588682303826657288) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 29139004497941) (lf 1080956278874701864) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 8855491097756464660534) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 8559955859918876213260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8265123222106065813544) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212570) (lf 125359358771296) (lf 15034212570) (lf 15034212570)) (node (lf 3375389) (lf 7305766421785276301338) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 7969930296323065118788) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 8855193843688383250456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 9150666019036560490540) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805189808295) (lf 1035951066443415638) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102815948431523) (lf 9150620972045170425880) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 1117018059967332404) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 6125012661583527231496) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954846693886673028) (lf 102263909990452) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132503030800529) (lf 8634085118581622439964) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354476007636) (lf 8634031091878768312378) (lf 136354476007636) (lf 136354476007636)) (node (lf 210014640652382) (lf 8781415867995595816972) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236565) (lf 1008922873824018516) (lf 18143888236565) (lf 18143888236565)) (node (lf 516127) (lf 9150638995239772962856) (lf 516127) (lf 516127)) (node (lf 12986944727638820388896) (lf 8265096220299510841420) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309863) (lf 7674728328156437577760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1026904284635496472) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 13690830900) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004648) (lf 8634085152666482901082) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2214731785) (lf 83572212269080) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 8486276978811053899804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 126456051843126) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138928) (lf 7010528434717234380808) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 100065692762246) (lf 131950455947316) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228309031) (lf 8043555127638289121320) (lf 4228309031) (lf 4228309031)) (node (lf 122610245066907) (lf 9150639005135377612858) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 7674566191972782178324) (lf 3178761) (lf 3178761))) (node (node (lf 87971467526284) (lf 136348770959446) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 9150404810258172526636) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 9150566957436944203852) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 999895880608120868) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 7010555475006696325162) (lf 548883)) (node (lf 88521223381137) (lf 1080989263955099748) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377247941) (lf 8634031084182186917932) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369781444) (lf 8265123246295321624660) (lf 15369781444) (lf 15369781444))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 136349643374616) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 981901273039798324) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098570) (lf 9150666047623862812768) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5570224147) (lf 1080949681804935196) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 8855274910680699322396) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 8634058111277509328950) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394327) (lf 1053944576715079738) (lf 119307817394327) (lf 119307817394327)) (node (lf 434201) (lf 126455112319016) (lf 434201) (lf 434201)) (node (lf 6510338139) (lf 15033172054) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 8191210135125922136086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3490125) (lf 8191327243009885143088) (lf 1597603)) (node (lf 11476983971) (lf 7822122132363240767512) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 8486511174787770613804) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608643239) (lf 8855473099850629562452) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 8486484142194890063896) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1035947767908483124) (lf 16040714439) (lf 16040714439)) (node (lf 7584211051) (lf 5534689829625983565832) (lf 7584211051) (lf 7584211051))) (node (node (lf 46732801187861) (lf 11543863340) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703085) (lf 9150539909450900865052) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348761) (lf 12482953274) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 8855419032465845207080) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 136354475212896) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8781541976481743814682) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8781560015069509140550) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 774702704563159064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 1008906378532012084) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076843046387410583718) (lf 1035953265466703958) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 92369446043676) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898670284) (lf 1080992560946430004) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1080995317913796814) (lf 8781343808202534502408) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 30238650343447) (lf 1138740) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 8634103132980131954716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 8634058113476532584506) (lf 1794139) (lf 1794139)) (node (lf 2040049) (lf 8560262104693537964044) (lf 2040049) (lf 2040049))) (node (node (lf 10478164982626875818004) (lf 1053958870097805396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819316918) (lf 918828887084269612) (lf 12819316918) (lf 12819316918)) (node (lf 123710025113761) (lf 8855392030659290234956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 8560262115688654241824) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325701) (lf 3457381) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322024707362447494) (lf 1116976278525083672) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12249052440094493458444) (lf 15033172020) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835916005) (lf 8855464095949909688410) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 954846692946640920) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510409228) (lf 10469408796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569875) (lf 8043699250522946633782) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 8781415865796572561416) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619768329) (lf 12214255623) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 11274715176) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 119860458373196) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 8781370836397368541204) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 1053962168632688730) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 112161729380396) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 9150593979034708475980) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 1071965570347876388) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8781505956480817807402) (lf 1138821)) (node (lf 88521156264080) (lf 1080990363466727526) (lf 88521156264080) (lf 88521156264080)) (node (lf 1026937276964839618) (lf 1008900880974135340) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616135) (lf 8855419056655101018196) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046832169) (lf 8043735262827291246616) (lf 7046832169) (lf 7046832169)) (node (lf 7449731147) (lf 1053958868151468084) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164155175485482) (lf 9150639028225121796196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403094675) (lf 92368036855848) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 125354795368476) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 8486511180285328752694) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 14227767303) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120606745) (lf 8412634124301227360296) (lf 8120606745) (lf 8120606745)) (node (lf 6510338079) (lf 16107044950) (lf 6510338079) (lf 6510338079)) (node (lf 3293463) (lf 6125039693076896153626) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 7969885257028256448574) (lf 2483101701)) (node (lf 55528894275619) (lf 9150287705672744402968) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663250566) (lf 8634103141776224976940) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805324288199) (lf 9150666041026793046100) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 8412724187497681911832) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192781) (lf 1026943867054456884) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076833839) (lf 5682272789415183171592) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86321931657363) (lf 1008900883859898412) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703057) (lf 1116978477548617756) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865689) (lf 136351925076026) (lf 66526426865689) (lf 66526426865689)) (node (lf 1693419988264484952) (lf 6125039685380314759180) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120409073885339) (lf 16644137080) (lf 120409073885339) (lf 120409073885339)) (node (lf 12752216218) (lf 8634085125178692206632) (lf 12752216218) (lf 12752216218)) (node (lf 53332690018337) (lf 136354743648356) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178789) (lf 8781650062872800903194) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3490139) (lf 8560262138778398425162) (lf 319495)) (node (lf 88859811120685952352403462) (lf 9150359763266782461976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 12482723892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454243941) (lf 1053968763756265558) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 3539327) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 8855193845887406506012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898670224) (lf 8633913996089433210934) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1080995317645164718) (lf 747672307484622856) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517438318590189256710) (lf 9328836660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 8855473069064303984668) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 8634085135074296856634) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 6125012668180596998164) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 119855827861590) (lf 88521223397525) (lf 88521223397525)) (node (lf 516145) (lf 1008900880973856812) (lf 516145) (lf 516145)) (node (lf 15101206689) (lf 1053954470104973388) (lf 15101206689) (lf 15101206689)) (node (lf 3375405) (lf 792724797103849508) (lf 3375405) (lf 3375405)))) (node (node (node (lf 756683911430455428) (lf 3457383) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782949) (lf 102264782405656) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 16107044916) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 9150621008329054142554) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456909) (lf 85771235524636) (lf 11879456909) (lf 11879456909)) (node (lf 96768634470540) (lf 981870486713958428) (lf 96768634470540) (lf 96768634470540)) (node (lf 46734814781461) (lf 8265096208204882935862) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175145169) (lf 7969849198544423469064) (lf 16175145169) (lf 16175145169))) (node (node (lf 48929945346057) (lf 954863185621057590) (lf 48929945346057) (lf 48929945346057)) (node (lf 104465886920854) (lf 981877083783725096) (lf 104465886920854) (lf 104465886920854)) (node (lf 6510321755) (lf 128656551526476) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 7969849205141493235732) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 123156845821996) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 8634112166567665778764) (lf 15772442787) (lf 15772442787)) (node (lf 3309881) (lf 1044957166320730148) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 8191210143922015158310) (lf 286725)) (node (lf 6509830175) (lf 1053965467167572064) (lf 6509830175) (lf 6509830175)) (node (lf 55531042086981) (lf 8265060173910305767468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 981901273039814740) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 57727649128487) (lf 10201251864) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 1008918473160097844) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080992019110461608) (lf 8855464099248444571744) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11879587985) (lf 981870490002604060) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1080949679992504348) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 1008906378532274230) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974947) (lf 7674755336560062316552) (lf 974947) (lf 974947))) (node (node (lf 2214797321) (lf 1116992772206690358) (lf 2214797321) (lf 2214797321)) (node (lf 450613) (lf 100066832859176) (lf 450613) (lf 450613)) (node (lf 6510321741) (lf 123159530176596) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7969930269934786052116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3342663) (lf 8781587021274110623786) (lf 1335431)) (node (lf 1335331) (lf 1117021359777448042) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8265123224305089069100) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 8855446078252865290324) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402121) (lf 1008889885857857560) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448519) (lf 125351037157428) (lf 14027448519) (lf 14027448519)) (node (lf 130857656139978) (lf 5460866824533992112136) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 945840594210685075) (lf 1026913083346157608) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819226791) (lf 8265060165114212745244) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 9150611981338590085174) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 7674512144379207122956) (lf 974935) (lf 974935))) (node (node (lf 972861642219094152) (lf 15033491552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 8634031081983163662376) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 128657491050586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 7305658335394219212826) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 8781623061066245931070) (lf 4630683653)) (node (lf 55528357404677) (lf 8043537104443686584344) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291179273090748661770) (lf 9150620983040286703660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941383) (lf 1080983764853276758) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 8634103130781108699160) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396716473473078771728) (lf 1035953265466703924) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090855) (lf 7969669054559328321544) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108257235077) (lf 1116987274916986924) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318390276241) (lf 8855419025868775440412) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709622493337) (lf 954865381355978810) (lf 123709622493337) (lf 123709622493337)) (node (lf 3113052) (lf 7305658327697637818380) (lf 3113052) (lf 3113052))) (node (node (lf 8043618171440365453450) (lf 1035940073810214988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 8855473075661373751336) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517664) (lf 136355146301546) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 8191147090228696973344) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3408225) (lf 8781695128555888640080) (lf 1630343)) (node (lf 127005875314855) (lf 83568655499288) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1053944574500094004) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 1117024657037197398) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 756688302966505483) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 119858981978166) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 8191102041038283653128) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819738705199775878) (lf 125353654517812) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387137825643986964) (lf 94569274638376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765561280206010400794) (lf 9150611983537613340730) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 131950455947350) (lf 87971467575444) (lf 87971467575444)) (node (lf 1597507) (lf 100067101294636) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 8486484170782192386124) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 855780690384781348) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 8781559997477323096102) (lf 286731)) (node (lf 2214797329) (lf 1117015861950873696) (lf 2214797329) (lf 2214797329)) (node (lf 117111747289283) (lf 8265096202707324796972) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558718603460) (lf 1053958868151484500) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1269899) (lf 3539307) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 126454038577176) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 1080976068271767604) (lf 1695823) (lf 1695823)) (node (lf 61030076801099) (lf 9150621011627589025888) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1204243) (lf 1053928083772227612) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 8264979100320919928860) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 8265123229802647207990) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 8781650052977196253192) (lf 811059) (lf 811059))) (node (node (lf 84122774184073) (lf 1008908580441292858) (lf 84122774184073) (lf 84122774184073)) (node (lf 991287) (lf 119858042454056) (lf 991287) (lf 991287)) (node (lf 6241755165) (lf 131955623329876) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 8781650059574266019860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3293515) (lf 8781695107665167712298) (lf 1597579)) (node (lf 2886000675) (lf 702645108243398680) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 8855419034664868462636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563847118798886) (lf 8855464092651374805076) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 127554691580040) (lf 1080947480969527320) (lf 127554691580040) (lf 127554691580040)) (node (lf 14966972619) (lf 136347495612468) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 7453115184498247565320) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46731190542357) (lf 1116985075893731368) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703017) (lf 8412670146501176623132) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882133) (lf 9150639002936354357302) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 8781316788803793485836) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 15301959780) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 8412697174696010661928) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 126458870415456) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391773) (lf 7969849208440028119066) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 8191291225207982391364) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 774702702281457688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416455883) (lf 12214255668) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394310) (lf 1053965465221333078) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 3539325) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 9150638986443679940632) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085556881) (lf 1053968763756265524) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058031) (lf 6272586614173472079880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954848892909928580) (lf 425991) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 797232803100295312) (lf 8855446047466539712540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123159866671256) (lf 8855392020763685584954) (lf 123159866671256) (lf 123159866671256)) (node (lf 210014640652350) (lf 7010555458514021908492) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888236557) (lf 1008922874092453972) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 9150666016837537234984) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 8412670172889455689804) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 7969876233336327274528) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 1035911484024455192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 14227767348) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860044840) (lf 8855446081551400173658) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 3288473609) (lf 819738704393715736) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 8633850931400998748188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916739) (lf 128655075131446) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792661942320) (lf 7305676339897124077576) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1253401) (lf 136348502523956) (lf 1253401) (lf 1253401)) (node (lf 4228309015) (lf 8264916056523206393896) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 9150666026733141884986) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 7527109346167288709164) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 8412724216084984234060) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 1071953475719790628) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 7305703380186586021930) (lf 548899)) (node (lf 123705863938201) (lf 1080989262411497483) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 8855392013067104190508) (lf 117111747289221) (lf 117111747289221)) (node (lf 15571132612) (lf 8412697198885266473044) (lf 15571132612) (lf 15571132612))) (node (node (lf 42333143965709) (lf 3309935) (lf 42333143965709) (lf 42333143965709)) (node (lf 7046766629) (lf 8265060162915189489688) (lf 7046766629) (lf 7046766629)) (node (lf 7449747535) (lf 1008922871206674484) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098538) (lf 8634112179761805312100) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5570256915) (lf 1116978478555529244) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 9150422815860589019164) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 8855419040162426601526) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023635) (lf 666609713080860684) (lf 2023635) (lf 2023635))) (node (node (lf 119307280507017) (lf 1080966174479351866) (lf 119307280507017) (lf 119307280507017)) (node (lf 991285) (lf 128654135607336) (lf 991285) (lf 991285)) (node (lf 53332690034719) (lf 15301640278) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211543) (lf 8191327228716233981974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 8560262124484747264048) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 702645110525100056) (lf 15235080355) (lf 15235080355)) (node (lf 113263053914246) (lf 8634085127377715462188) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726957799) (lf 9150621005030519259220) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7526974222789667537028) (lf 3424633) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827026571307) (lf 8634058094784834912280) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 1053962166686400564) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 5682263782215928414216) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801122309) (lf 94567328825388) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695672337) (lf 1008892084881113116) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882073) (lf 123157785346106) (lf 66526426882073) (lf 66526426882073)) (node (lf 136356019617974) (lf 7969687071156861091852) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 85232590957989897410068490) (lf 15704612970) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 9150566937645734903848) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690051161) (lf 126459138850916) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522845) (lf 8781559990880253329434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 8191327255104513048646) (lf 882786900221427845)) (node (lf 88859811084653856798556166) (lf 8043555118842196099096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314784459) (lf 1026920777309929524) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870068535266164902) (lf 1053967664244621398) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 3441023) (lf 1433739) (lf 1433739)) (node (lf 129205167055019) (lf 8043537106642709839900) (lf 129205167055019) (lf 129205167055019)) (node (lf 1008921229322190992) (lf 1117021358502264884) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1080995317913796782) (lf 720650709586149384) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47830836387863) (lf 112155286732807) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961229026295952) (lf 8855464061865049227292) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52233044189259) (lf 8855419042361449857082) (lf 52233044189259) (lf 52233044189259)) (node (lf 2040033) (lf 8781623033578455236620) (lf 2040033) (lf 2040033))) (node (node (lf 10478164982626875817996) (lf 1080980467862077524) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819316910) (lf 954857684640104492) (lf 12819316910) (lf 12819316910)) (node (lf 15101272273) (lf 9150539935839179931724) (lf 15101272273) (lf 15101272273)) (node (lf 3260715) (lf 8781623044573571514400) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92919001391241) (lf 3539301) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 100065759117336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 15301640244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 128108608659625) (lf 9150612001129799385178) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5436219409) (lf 954846693215076376) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 918820090991247388) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 8265060179407863906358) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132507192074417) (lf 7453277314084833198088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797335) (lf 12214919222) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322663) (lf 918826688061014056) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 123158993305676) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326217) (lf 999880487445233684) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 1053962168901124186) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 116559775957036) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8634103159368411021388) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 999913472794427428) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 7453376411968333201450) (lf 1204357)) (node (lf 1008894837687255184) (lf 1080990363735162982) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 954875284410613892) (lf 1026915279752052780) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616103) (lf 9150566961834990714964) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128457) (lf 8486457120597125791768) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 1080980466318344244) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 9150666049822886068324) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 92368305291304) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 128653330300956) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855)) (node (lf 991351) (lf 7010429357724455305228) (lf 991351) (lf 991351))) (node (node (lf 119307817394313) (lf 14228185172) (lf 119307817394313) (lf 119307817394313)) (node (lf 335897) (lf 8043735271623384268840) (lf 335897) (lf 335897)) (node (lf 6376087639) (lf 16643981398) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 8191246185913173721150) (lf 4630585349)) (node (lf 29140078370853) (lf 756688303771942936) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 8855464070661142249516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 1008926169741606998) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 8486511163792654336024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395921) (lf 1035951066443415604) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960527) (lf 5903633718300100444168) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235091) (lf 1026915282369413164) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 8265123215508996046876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769369) (lf 8043699252721969889338) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130793) (lf 7010483400919983849484) (lf 16712130793) (lf 16712130793))) (node (node (lf 120409073868947) (lf 981896878013235276) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 8855446054063609479208) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332689952801) (lf 128658296356966) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 747685501624156192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3539291) (lf 8781623067663315697738) (lf 581639)) (node (lf 100616656707747) (lf 819738698689445912) (lf 100616656707747) (lf 100616656707747)) (node (lf 8634004080183119200394) (lf 954865381221548084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755045) (lf 1080990361923141718) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 1105931) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 9150341751067296202780) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080987069898653840) (lf 9150422830154240180278) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1076488969238724782) (lf 792708304429416456) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546404981246148614) (lf 119856096297012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 9150620974244193681436) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 8855446063959214129210) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 7010456383720266088468) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 123154631229526) (lf 88521223397517) (lf 88521223397517)) (node (lf 516129) (lf 1026915279751774252) (lf 516129) (lf 516129)) (node (lf 1013431976446263456) (lf 1080976068271849548) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 999890383049900068) (lf 3391789) (lf 3391789)))) (node (node (node (lf 756688309476966532) (lf 3228009) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 22542605918217) (lf 7822257240352062128152) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 16643981364) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 8855491117547673960538) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940557) (lf 10470088732) (lf 14026940557) (lf 14026940557)) (node (lf 11611226252) (lf 1008892084880834588) (lf 11611226252) (lf 11611226252)) (node (lf 48933972254741) (lf 8486457137089800208438) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145137) (lf 8781505937789120135176) (lf 16175145137) (lf 16175145137))) (node (node (lf 5972893719) (lf 100064886964278) (lf 5972893719) (lf 5972893719)) (node (lf 135252682399910) (lf 1008898681950601256) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241869909) (lf 131955086458956) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 8781505944386189901844) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 126455380754476) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 8855473095452583051340) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359035) (lf 1071984262045827108) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 7453376409769309945894) (lf 548869)) (node (lf 18143888220177) (lf 1053965467436007520) (lf 18143888220177) (lf 18143888220177)) (node (lf 11953868503918561476612) (lf 9150503889449974857772) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603336999258325028) (lf 1008922871206690900) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 2751782921) (lf 119856968712216) (lf 2751782921) (lf 2751782921)) (node (lf 114362968260748) (lf 1026932871938015284) (lf 114362968260748) (lf 114362968260748)) (node (lf 1117024664621465768) (lf 9150612004428334268512) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14027071633) (lf 1008892087498440732) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 1116978477548339228) (lf 4228259887) (lf 4228259887)) (node (lf 12544200348022960848916) (lf 1026920777310191670) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 974931) (lf 8191264170624869285896) (lf 974931) (lf 974931))) (node (node (lf 5972959257) (lf 1116992772475125814) (lf 5972959257) (lf 5972959257)) (node (lf 8120623157) (lf 112161460944936) (lf 8120623157) (lf 8120623157)) (node (lf 6510321693) (lf 125358553464916) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 8191291198819703324692) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3162443) (lf 8191327239711350259754) (lf 1597575)) (node (lf 2617548835) (lf 1117024658043895920) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 8412697176895033917484) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 9150593983432754987092) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289417) (lf 1026904284635775000) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966989007) (lf 126450683002932) (lf 14966989007) (lf 14966989007)) (node (lf 130857656139946) (lf 5534653800828964536328) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1220629) (lf 1035920282600914984) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 8633995046589074866204) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 8634112154473037873206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974903) (lf 7969660049559096819724) (lf 974903) (lf 974903))) (node (node (lf 972865490711134344) (lf 15033524320) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576115755) (lf 1008898681950879784) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195727) (lf 131956025983066) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 8781415875692177211418) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 8560289153779092930622) (lf 4630814725)) (node (lf 55528894275589) (lf 8264898033328603856920) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 8855491092258906521644) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941351) (lf 1117012562409111638) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 8855464059666025971736) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 1053967664244621364) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 8191029983444245594120) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525670533) (lf 100064618266676) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833321) (lf 9150566931048665137180) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762026649) (lf 8265096210403906191418) (lf 136903762026649) (lf 136903762026649)) (node (lf 7986864223) (lf 7010528436916257636364) (lf 7986864223) (lf 7986864223))) (node (node (lf 981886983751221386) (lf 1080976070084001868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 516155) (lf 9150620980841263448104) (lf 516155) (lf 516155)) (node (lf 12986944728738600452128) (lf 136355548954736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 7969849211738563002400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8781650096957661364312) (lf 1122313)) (node (lf 100617059360931) (lf 981868287690702872) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 1080966172666970164) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738601) (lf 8412724223781565628506) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 756688309610414104) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 8043555121041219354652) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 123157516910646) (lf 5839151171) (lf 5839151171)) (node (lf 62129454063665) (lf 8781397851398063046664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83573018345606) (lf 126453166161972) (lf 83573018345606) (lf 83573018345606)) (node (lf 1499191) (lf 7822194198753371848744) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 8855473085556978401338) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 131950724382806) (lf 87971467575436) (lf 87971467575436)) (node (lf 4765294659) (lf 8264961094718503436332) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 8634058123372137234508) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 909823886718533668) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 8191327237512327004198) (lf 548875)) (node (lf 6509830169) (lf 1117015862219309152) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 8412670155297269645356) (lf 125907840311491) (lf 125907840311491)) (node (lf 15571132642) (lf 1080980466318360660) (lf 15571132642) (lf 15571132642))) (node (node (lf 1400971) (lf 3162479) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1117004865827602484) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 8855491120846208843872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 1053928084040663068) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 8412553052910864777244) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 8412697182392592056374) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 119307280507029) (lf 1026922978950807610) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120623145) (lf 123156577386536) (lf 8120623145) (lf 8120623145)) (node (lf 1826911) (lf 136353669906516) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 8781695095570539806740) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3342667) (lf 7969849220534656024624) (lf 1335443)) (node (lf 3422871587) (lf 6715317487938654404632) (lf 3422871587) (lf 3422871587)) (node (lf 12027736550504854511622) (lf 9150566939844758159404) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777123) (lf 9150611997831264501844) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044931881915957384) (lf 1116976278525362200) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040714443) (lf 1008926169741606964) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 8190984947447971807240) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 94561490010119) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941055115281) (lf 8634031075386093895708) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106603545) (lf 9150666024534118629430) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130791) (lf 693631310845132812) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 8486484150990983086120) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15034212558) (lf 128657893703776) (lf 15034212558) (lf 15034212558)) (node (lf 3440925) (lf 8191210137324945391642) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 954863182198259764) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266394278) (lf 1080987063388209238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 129205167038635) (lf 9150666008041444212760) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178579089) (lf 1080990361923141684) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411994831) (lf 7305604282303086018568) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 1105972) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328744) (lf 9150593952646429409308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867454554264) (lf 1053944574500323386) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 210014640521278) (lf 7969849200743446724620) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944730714125) (lf 1026937272333533268) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 819749693805723692) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321433) (lf 8486457149184428113996) (lf 15101321433) (lf 15101321433)) (node (lf 3162411) (lf 8191237162221244547104) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098481635332) (lf 3391845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 1053925882802372632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 704564) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196226605860028456) (lf 9150593986731289870426) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5435957257) (lf 10201653272) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 9150359765465805717532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916691) (lf 131953610063926) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792259289136) (lf 7453250292487068925960) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 18143619768341) (lf 136348770959412) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691307031) (lf 8633850937998068514856) (lf 3691307031) (lf 3691307031)) (node (lf 120410684874907) (lf 116561923440716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 8191075026037589147668) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 1026940571136852058) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 7822257251347178405932) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 8486511192379956658252) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 972881979022753828) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8781442906086034505770) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 1117018061242564708) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 9150539918246993887276) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 8486484175180238897236) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932933) (lf 3342703) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112224777) (lf 9150503878454858579992) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 1026937269984591924) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545428901930) (lf 9150621013826612281444) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 82814444134824463330082835) (lf 1116978478823964700) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 116558702215196) (lf 11879702699) (lf 11879702699)) (node (lf 118761551593620) (lf 9150566945342316298294) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 1116994971498381370) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557105689) (lf 131952670539816) (lf 3557105689) (lf 3557105689)) (node (lf 6510338135) (lf 15435874390) (lf 6510338135) (lf 6510338135)) (node (lf 3227927) (lf 8781695096670051434518) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8560289146082511536176) (lf 1089541)) (node (lf 15235113123) (lf 8043483061248158040088) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8855446056262632734764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777095) (lf 8855491114249139077204) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 8855419023669752184856) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 1080983764853276724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 5903624711100845686792) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980732527781374738436) (lf 981879286095626284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703081) (lf 1053928081825906716) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769429) (lf 128655343566906) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 16107266160) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 8412724196293774934056) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690051105) (lf 128658162139236) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522847) (lf 8191327230915257237530) (lf 3522847) (lf 3522847)))) (node (node (node (lf 73735) (lf 3440987) (lf 8781695123058330501190) (lf 73735)) (node (lf 88859811120682653817520134) (lf 8264916047727113371672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1035927976698888244) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870067985174806694) (lf 1080989262411497558) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 3473791) (lf 1695883) (lf 1695883)) (node (lf 129205167022243) (lf 8264898035527627112476) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080978823360118928) (lf 1117024657037197364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8855513644349823500462) (lf 6125039683181291503624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447000599) (lf 116557292929076) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961228892078224) (lf 9150611967044938924060) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52233044189211) (lf 9150566947541339553850) (lf 52233044189211) (lf 52233044189211)) (node (lf 1974497) (lf 5903633724897170210836) (lf 1974497) (lf 1974497))) (node (node (lf 10478164980977407000588) (lf 1117009264881107028) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819284142) (lf 94563771777068) (lf 12819284142) (lf 12819284142)) (node (lf 123709622460577) (lf 981896874993303628) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 8560289137286418513952) (lf 3309867) (lf 3309867)))) (node (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 8043600154838469885976) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493409292) (lf 15435874356) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803303) (lf 8634112174264247173210) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 1116976279800709144) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 954848888547082268) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 8633995060882726027318) (lf 1744981) (lf 1744981)) (node (lf 16175194289) (lf 7674638242969750470664) (lf 16175194289) (lf 16175194289))) (node (node (lf 48930482233367) (lf 12214255627) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 954855485616848936) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 125358016593996) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178765) (lf 8781397857995132813332) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 1080983766396960858) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 11543429164) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 8855464088253328293964) (lf 15504007331) (lf 15504007331)) (node (lf 3211577) (lf 999917870841004068) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 7674737340853250474026) (lf 1335429)) (node (lf 123156108116120) (lf 1117019160754192486) (lf 123156108116120) (lf 123156108116120)) (node (lf 1026932878448541828) (lf 1053936877918928940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65427989127239) (lf 8412724220483030745172) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046766601) (lf 8855392002071987912728) (lf 7046766601) (lf 7046766601)) (node (lf 7449731143) (lf 1117009263874179124) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 9150639029324633423974) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 837761898996252712) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 9150593966940080570422) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 720660063086346376) (lf 14227767307) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 991273) (lf 8265096200508301541416) (lf 991273) (lf 991273)) (node (lf 6376087631) (lf 123159932829786) (lf 6376087631) (lf 6376087631)) (node (lf 3162395) (lf 765696601867190298) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 7969903271426765963326) (lf 1409392645)) (node (lf 55528357437477) (lf 92369177608216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 9150611975841031946284) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 1026940568519524438) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 8855446045267516456984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502292496) (lf 1053965465221333044) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449960495) (lf 6272568599774962565128) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525670547) (lf 1035922481624170540) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 8412697168098940895260) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438565912) (lf 8486421110491804434490) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130777) (lf 855760899175383052) (lf 16712130777) (lf 16712130777))) (node (node (lf 837755303000948874) (lf 981896878281670732) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12550750362) (lf 9150593959243499175976) (lf 12550750362) (lf 12550750362)) (node (lf 53332555735073) (lf 131956831289446) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227941) (lf 999887084515000352) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122439) (lf 3277151) (lf 8781650089261079969866) (lf 1122439)) (node (lf 127004935774371) (lf 10200973336) (lf 127004935774371) (lf 127004935774371)) (node (lf 8634058124478226456714) (lf 1008908577555300404) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66528037642343) (lf 1117019159478976598) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837190414745734) (lf 702645113813434392) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8633913990596238000266) (lf 774704901304713244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 112162400469046) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 999873890375467016) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279848181766) (lf 123154362794036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 8855491083462813499420) (lf 3557187621) (lf 3557187621)) (node (lf 12765570287955625001034) (lf 9150593969139103825978) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195139) (lf 8191048004439824875540) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 125353654517846) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228259873) (lf 1035922479140732972) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 1117004865827684428) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 855777391849848868) (lf 3440941) (lf 3440941)))) (node (node (node (lf 756688309946753158) (lf 3309929) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 57727112241189) (lf 837753099346460696) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 954875276826345524) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 9150639022727563657306) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715081) (lf 10470121500) (lf 10805715081) (lf 10805715081)) (node (lf 11812577420) (lf 1026906483658752028) (lf 11812577420) (lf 11812577420)) (node (lf 51132995510293) (lf 8634031089679745056822) (lf 51132995510293) (lf 51132995510293)) (node (lf 132506789224625) (lf 7453376393276635529224) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 981884783653765174) (lf 2214797333) (lf 2214797333)) (node (lf 135252682399894) (lf 1026913080728518696) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241869901) (lf 136353133035596) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 7453367392674450538516) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 1026943869671735392) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 131952938975276) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 9150621000632472748108) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7305676356389798494246) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p41259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c06f479795d6027a3c1c2a700f51dfe02b80cb00ae1dfc3c188bd115e1dac3cb8069239605628e6c6e50981472e13b836704d94726043916aa2a3206c3b541c7811a45440e3476580ae02243b291aca38f1e8440e51a387d6468a89fd13f0195447e185911ea38b163484951c3821246fa8e0c81d105322fc41451bf811e0c5c06f445f8122117a8dec05701961dfc45e876b00da00148cf51bb8692037a8a0c0cb2282056a40fc0cb0efe1e0c45e88af0ed6207c0358007085146e61b983d888c702442314d41a162131269fcd410d7234fa8dbc0630632037a8dac5b3098946ce1b89130a3630dc48b551af81a60d528d6c48f00ae0fac21551ab80ae10aa8d3d1a7019546a641a84c0a25344a406551a78f061dbc03647898f12032a8d2c05702e6056a8d1c68f08911d8e02b8762a3431dfc065519fa24609528cec1792261229646288a50e211df63be87caa3371bfc1aa519980ae09f401d8068a32f05cc0758283060a44c28c6c057007a01aa8a5c5bd098944c602b914b10c21f2c1298011000a44c28a5c0570ee61e6c8a5513fa27e0962899c11103ea021c1d58371036246348a187a28ebf005c06591330ebd1f5e43087d682cf01840b34819915e2062412c8091049465637a8354a32721843d34aeb95d6032a3c0c7810195464602b80e3013601ac8c7c76f0ef546360888158857b0eac15e518b8af613942c88560a3130c6c1ea5187810e0af28c2c8d30fff23143ff51838fae1df6430877ca3030c64136517f8e8a22cc46288c2a2fb234c42ac8c510a945ee357864e916b22dc45a47878f0e032a427c84f10d62362420c8c5108145e6132837ca2ef0e546b551758e4a165c3a7517386ba0f341d841e181f20782467c8d1119e441a8b8c19100f945be25480de8f8703dc3e147d1819644cc3e847cf917a1f3a8b6c22d0c4e096a3e3c8af0f8d1dbe457876ea2d70164065914102c11ff646887fca2d3041c2eb8222a2cf0fc424547e78fa21f9c19e511ba2360cf2849c7110e8a424c4515165a2c21d3a8b1d10722c31d1484988cea2bf41dc436512b8e2244ac4365155810e016c1169155057e1f148aec8bf0fa144fe89f87c6a22f016c8aa4aeb8efe22f43bb47c381160124059476795d62c041218b508ecb209406587670f111d763e187cb0eba1d943b58823222d456e3c180ca8ec7032c3bf87830eba1d8c3b5881f222f445c0365159915e207a8abc7cb10c2208a8aac22d04a9454e1f585230861454601782e0a29f05e488c41978096065a8a6c05901da0a640bc80cb0efe1e0c3ae87630ed61e5c8a5c069000605623bcc7790fcf22fc3f351498122451e25180dea28b4504065513da27a032a8a1c8af0f2d45063cb913f915e1e0a89ec7850c7605623f5c7650fd5445e003842a83c3022c0f091168f2722f43c9513b80b200ec0758173223301a406591190ed51e9644987a4a25b44b43e1513983ea056289bc05f00f144d645e87c280ef017c03b47a1917e1e8240dc8bd103544ce45f8780a25344a43c341c3811a070a3ccc79911261f22898c15900d244be3c9912d917a1daa3c6c8bf0f1944ae46888a2a243023c89050c78122431a894c253224f1d943e5512591a622164628884a2471f2c06587650f0d448619082dca23b023488e511f845a094a88ec11f038d446e06587e5223322f43bf5117809e02ca03ec05f00f9445646b889f8dd61da63b4889ea2271c743a69079a0f21cea888c5930b85429602690a4a21f12e4240510d811a071a885c4b10b6108d611a8718a213029c24551078e3a1d3a3f8c8c50fe144161ea910381ba16ba87ec7450b8e43f446150ffa1fe1712880c7270e9d43fe42090fd918a219287dc21321f3050c0f250f78286144a453c8a70e211ebe3d78843916e210a429c85311a21eaa87ac85b10d62012879c83f21e3234442950ef820a0d32425c8d110951fce45b87f2a1db00bc01885fca1d7029c10b81e6a1d30c8416c50e7863e0b6a872c4130901438e2038017102a22f43ad50e188aa120286fc74b0dd2437646788d11131219e2e184dd916a22dc43344d389a6034c26e50db803a00c420e50ad87ee42b286cc09109560fdc23150d78232052286ac33d21a71f0c45e87e4832f017c07f819700f14346410863b91261e62318c6310c761c62867c0d701b600d2866c60921971d1443888b7118d432603284ab0869431e2568462a177017c08390baa18b12d406f50c3823a13d2860c72f0e85130e24784c2a17f0fcc1fa8718a17b03fc02f90bb833a01e285cc0cf044142de2e990b5894e136a859c10506a542c640d88bd106942be18e86daa15b0244255845aa13b02441f8909ca1571294854c06507de10da853c4a509b5429602f810300f5428e2e984a70b59428602f84a5086d427e02f810300f1427623c84a308b5426e2528434a13315fc22090978abe42563a2885321272344460509186460b72847c23305b142362208696a11722cc437c8c510dd42262bf908785da42163a287e111422322841c71504ca0e02840c57f0882159283fc64920e141f62bd8560a0f7047409181e4a0f322c483bc8d1119d41d683a8e250a5a393a83ac5310a6e383a839c4ed09de00d2824c3330ddd40f6824903d0c4e4012838c233063e09d2837c57b0b2213942af506d8b0a11c2835c33305d9) (q (ReplayFast.packedGroup 6 0x16c4119159224e456c0068254a517022424d886aa513022c07c80dea50f18b443d878aa50b014405a516788be459c231523d820e48f2941c3eb250310ac93fd15100d949f60838aeaa4f7016429188bf21a2058293cc03d01da0a7403652778be61a9293ad15100d549ce02480b4a4e3047c8f1526f823e06fa936c5f30db149ae370861b0d8549a61b68158a4cf0d341a986f50559494e080804d24a5499639c866ca4c706fc0e181230ae147a617282290fcd44a6042805b062207dc894506d861608b41d5837120d919162fd91e88c7f18fc3228718a4c30c6c1a943fb87f60fe438c47d1810e0c341d587d0a4bf4574161525da25a095292dd1fd075d4966143911ea4af42fc20e5255894a10f2929c2a700f541b683682c2a4a3089c8cc912d04a5493e259843c8f1f1e3c12b519b8212466a926c775107a1312925c31d0dee0d4a782c6f91e09492600d807aa3430c2c116808700b6456c3c387c70fae4682923c31d0dea0d42922c36b223d490e03080dea4831d5c1aa523f81ba135291ec5d3044148ee1d581f7036148e618d91caa46f1b6c36c92358be61aaa919c5c1097d48c60809136a45f0f9c214514b807e452a916c6c701bd48ae40487cca45321ac3b58070823304640b5514b85d2452a913c76b00d9489685f8420a447007489b522184aa487e00a842aa43b12d48fd521b86ce096290cc3770e31485e182861d0dc61b0a862c32921894856258843a8f1f455c217477b8f1e1dea909c5f30ca5484625385aea41f0dbc89c520d86b60eba905c6df0d09482642d855ea40f1ff4455520587de10d2901c033083d480643587890ed62094036800708514356182861d0dc6435412a440b84aa1f143e68817104a2204205842d0a5a19aa8ffc52302c146a643591a8a3fb201c38851fb86521b6a8fcc36707a1460e8c1809aa343094c8d082c2a3ef185c21e51f5a24e1dcc038506da0da1f4a8f9c3e7085547c64088744a3df0ca48e8c4b301bd1f9e18187e7057d46ae3e38838a34b1e4c89c51a381ee01ea8d0c367074a0f428cfc3ef083d465e1f78420a3231dbc036516da25e01a28aac069225e44e28a9c32907ad452e1148363057e1efe12487bf0fa544fe08384d4a27720cc460506d8f8e447a468c16d00e11e5e8ab842a8eff018c3bf459f83fe167a041c0830f2d233602d919e9197016c89f4765892e1d923aec05d0eb923260f7913a857b021c15e48c78926452a462c0892345230e02e916c917f12648a948bd8106464245bc105044105be0f7816e8f0701943c148af80ca4742456c1ef2349229e0f79196914312448d5489786164552036c05700d901a602b806880df015c037406b80ae01aa038c05700e106c604281b084a7016c129409f8106027a15fc087057d06ce04281b2836b02140da442d80ba10b2215c05d0855026e041809a888b0224222442980ba10a2218c05d086110be02e842e84af016c12b425b80b6096a12ac05b04a9096602d825882c301640b0415b80b2056a0aec05902b9057e02c815e82b301640ac44438112110a223c089088d0276041809c912b12ec83642c3810e0b0a224c08908910b0604382c0912722dc4534879916e21e2426c8b7109921c645b8870911f231445647dd918a1f723d6c8c50f59005e457801690fb22bc43e47bf915e1efa3c7c8af0f1d21ae45e91a08eb722f43ad4827917a223a409c8bd104d08064098200822f204c08b481190262042403c813100d1fd640987f48fc7204c3f147b590261ed2434c86b10d1216e435885a908f21ac423483390d620ca3d9c86b0f652226450888890f7228443d4831914220c2439c8a110e51d86468876091072344441487791a221da404c809112d22064048880907b202441e486190c2225243fc86110fd1fee43087fa8f8321843e0485f9126217a428c89310a11fe644987f88f73224c3dc4817917e205a3dec8bf0f791d1646687449183232c3a248ad91861d12455c8c10e8922a646487449147231c3a24711915a1c423dbc8ab0e211e2e45487108ec3228c38842018f6e080208bc78b022d005e3b080168eb71d6c00b511f80b6447a89cc11100b244e28c0c0632301439e04790e6a1d3023c874509b80ca426a853c103214d42de08390b688b7024422d40b7811602da83fc06320fd09b6031826c88bb024422e44618122118213ac06304e909c6031827084df018c137427380c609ca170c08f05c10b6604782d885b7023c16d42dd811e0b72847c08f211d0b7e04782de82cb01840b2416980c205a20b5c06102d501fe02f807e816b022c05a40b3811602ca0e0c08d038106fe04681be838b02340e2443980ca10e221dc065087510d60328434a1930fdc86451ed809a42f2838c06320e147ae02480f7226d47a62fc8034a3cf08543ac47e191421f828f2c5ed0d55478e030819102c901e6030819101fe01e221bc023006210da2cfc59d0b3e45aa8f0c5d709b546762e8821e887b019421e5193850603b48ce47cba3261f2a8efc36f226147762cb8c18905f2024417479f917a1e7a0b7c10f02de05628edc08d239501ee02f807aa3b3046c01a51d782c604923e8c7d1058542460479090a3ab0c8c36e455d8aba156484951d38962195a3c2c0ff226d032e3c280caa267016c89951d18212129406f51cf89c2424a8e5c10915d7) (ReplayFast.packedGroup 6 0x505e1199385068e0b6aa0ac3051199477e0bc91de8ebb1d7412a54138e2e08e2a08c3bb05c1503e113940d86260952a05c4bf2323464441c5409809a01f2203c48f08ce110c2039407903220aaa02d0cf0879500e51d8395145950060698193044546e619291b8a7ff034c06886dca7fb0fc422d456b8ad644329fdc55b03694fe60fa811102c14ec602c81fd0f0d225e0c581668fb30c2c12d433980a6107a19ac1fb02c10cbe044868f045a0cbc4668255112e1f3419a88090d850cbe19782bf0fb24574404878106721b0a197c331065e4ec436153f7895e1a741ff845ca7eb10fc2ba53f39152222434953f1872a32aa9f7c88910b123ce46f88f3026623a2096c12d11f204bc480412d825a04ac4ab53ed80c2059c01480dea7d7018c137802b01bd4fa62b0885303a94f9e38f873aa7cb13b420f53e38bc6180a9eec59327ba1c2c38393e18d264f7e892874aa7bb164c99493d689f71c2c27d8606a633160c98c53db88aa122223bc8a9106211da9ecc48b0baa14429ebc57b0b26157a89dc6b326ae178c43688830d2522562c2913b11294f5635885e50d254f4e05882faa7a307643d78506a79f151497a52358122023c91a489d90e222729e6ca1f0cc224b29e5c08b011e0bf292ed25d00d94f2642585269f2316447c853c78122023c38986aa8e571cac2f29092a777160c9dd53c58bc2424a802c091011a15d27c9cf9306de40129e1c59d0b2e27b27c8c1571f22061476353c1a69a17129dfd0770e991ede3db93bd908e14029ddc35d079a4df29dcc41f0a294ede44788b3276b1c7439d53b3824e07a29d8c8610f0d4ebe7b181cd1e293f963a287b503ad3d3617482e51e993cfe79f82e71fc94eb69d6823d048624929d6c91d047e25929d5c5e30c093e8632c860e92b31994302490389c6140a47ac091011a4ea2470c8e1120623ac09988f4920704b4095895891c3238447d812f12053e7e045808f011a3cbc7cf82e71f414ea62758576a74f00a40b5462f8c5e1c629d2c8a90ed21ba29d1c88910054e8644f88a8a73f22a44398602a507125c941539da5721a5279ed1610e993cce79e8f32a70f138c2c990989f3b3dec0e78f4e9e7b4e1c7b481cf1e793cce7998f9ca737136c24353998d663ec29cbc5930ac14e56045808d042a079a9c9c987070a25ba9c8c08b011a079a9c7c08b011a07a29c6c38512954e2e045808d031e064c0f153898ed222a2961d2c311453d7697b85009e673d740e88f32a70f072c0e68f1ca70b0c7c119826ea70744bc0ac538180a202da9bfc6b9111e234c9b1537d856e4dee45587fd075d4de611b8718a6ef1c6411b83bea6eb41bc298859126e7215443285c4a6e3021c1818786a383125c1f58431238211229b7c5d10b5d4db602d82270eb54dae24d83eb0c4e10c29b4c627085d4d9e044849910d53f3e13e822704913f367e685b90b823f3a7e6d0510b7a3f329b2c3b7037d4d8e391874ca6c3041406f535f896610ea9aec6ff094a135a9adc6631b7d4d6632f865d1b71233e46788b0a6af178c3035355a696037c04683bea6a711a42338f1ea6a31bac3b488b8a4eb49d4214417b9e4e05ec787534fa2fa1582945c10701f23c9293fc49124fe10ba7bbc30506123dda8c7c68f23d11de63248274808301043bc400989361a3c18780e908d202743bb87cf102611142238009002a4a2c0d782c28137463c04d534d90d223029a5c08f0642037a9a4c6a721b14d1e08781111e21450602c9140a68b08a41749186a68717d49a0c7330e314cfe06980d10db14cf605482faa6770c0c11482e5057d4ce624f861b08551de623482eb013e1de419e533781ba034c99ac26f003e01ea999c11f02d54c1e2559306a28b07bc8a2815ea6630edc874532f8d2a4cb61e1932b85660ee2994c85b11b2216444486b30d260d5e382874a869f0d5c068834ea64f0adc359901aa64b02c40f55323a0ee1d2a990c5e10c094c7e270852b0a0521de316887710d94c662709318a63b171498dc86911b14c6629591750a06210c46a53178792440298ac11b037d4c4e359874ca623100c280530f8e2e1832986c88925b14c2e19083d6a61313ac288530787ee10f2982c6592607180c4388886a60302c417f4423a5ee142220dc41b0042108a97fc8a90ed21bba97ec88d0fc641aa97dc0fd016d4be6028847d07e2107297bc84711814bd62758512a5e7210443786030e161402978c59d0acd4bbe2758514a56702c495952ed816206ec0f452eb8d5e1d2a974c8ab11061a5a973c8a911121a62972c7170c1d4b8e0dd92e188aa15da96fc4130c254b7616783bea5b7163c2b952d98d661a5a96bc5ed0d494b561e383b2a5a711542b852d18f662302967c0350be21832966c8650b854b2e0dd8572a59317c401a52c78b26158a962c8572587210c28152c186420f5295fc817106d4af60a38514a57717c42f78034a573220c45552b78972170a95ac5370a0614040938403256707ac24582030972172a958c4eb0ae146ee1a091baa52315f494852af842e037a956c13303ad4aae331873aa5530ed43fe87aaa54f0b3c35352a58bda183a951c8ab06b61ff41da52a1a2fe1cea94fc2cf07714a761ad83b4a53702240439292a53322d444352978416075294ac4a709a2037a949c5e30d314a462718564a51f0c841db83d8a51b))) (q (ReplayFast.packedGroup 6 0x28ec515838f145d286e7b68f850b7a3e224f2d26f13ca1d643408741034601ec0b88a8e93cb19f47e648df8c2a184c7c38237035602440de814d006a017c03082210b76238c3ac87411fca068c0b888de91c7018402f867f033e238a488c9111436279409986b90b2e3e327c3c5df03560acc21f92e71f0d53665398a5d871a2972485c6b9199d0d76049890b06b9413695188ab1626220c96c490b83560acc21f890b1fca4a8c58894d7161d242e0d582b3012210fc16380df209a3f9448594d78bc64b9aa6ac39516ad50a61ca8b60a39f04cc1ad92a903ad41364868fe582663f927e6c3951ad62d84a148d2c9f970c8c36c435d8ade06ac159843f06ba06f44b64f879606082c8e745bb8a5216ec2dc85c11f9a13f47b745bb9f0e41342dd8fcaa39f52ac581496d91561ff444194d30d321c342f183b518c10d7617a8093035602448e794d512da00d49bc82cb0eb21cc43978c7918ee31bc62d835d189953560d582b3012210fc38187530cb225b401a937905961c6ca6788ab111e1ff444188b329a61cec34c85e31995534e96a8c6492db23e410594aa928f25b41c68946a39f0c8c9b280910db21d4c2a591cea9a30e7c5c054cf8a6e31f2a0cccd719aa1cae95c92d886bb0d74270872a9f0f13f47c385bb1ed5473e191894f006a4de4165871b0dba1ccca0c8c4d18b631e4637835d0bc6473aa0ccc6118aa32941e685970a56410a9e8c58b27a14fa62c093e8a81703bca0547d183ee1f4243bc65b10ed18ae391862aa3bf03bca0c4f4d850e477a203c3e9080d3cfe7a68f3ea4ff03bc93f527b83fa49ea935c49f24d5435614290d4a3270c148c9476581de1d92a0bc31f282d4f7635993dca7f707e49fd4fcf80763f3a9b4c49f26d14d6e32e935aa6bb04249ae54cd86364d82934c1fb24d14bc627292f0a58f15ec96342bd861a0af2463c0f3118d231624b88c491870c3c46148bf80ba22fa45ec039117951f6247947ca9970674a3954c98cb64c823bcc3270ef14c7e2c1931e82df01640b7478382021e0aa34c63328d1468e02491a2a11f0c7c84754b3816a0144a5954c7a96252fc05b54c588be117427594c387e21452a60c45f08ba00cc1fe92cb05bd52fe00f8021297b0b6c06e845ca977189c3ae54b98e161592a5bc1bb0ae952d60dd83bea967008402792ef08c152c606880d305b600cc22e54af896a0c8c06f54ad8976170aa55c7450f6a0752a54c24305e1529e0dd9484a94b43c42b254a3915220c423954a1a10a0bba4acc24112b1527e392874a84e70c64139481f903e00040079274a5034a0412b549d81da1d727abc3e7007a0a1c1b78f570ed6206c89a842b019209627d6c36f12e910b61f3842c823305a408c81a89f3b12bc19186a10dad1d76940875c9eaf05e40374ec5844e09ec12947d9845a1f6275cc40526ad3ace7ce8fac82e33d5c76281711d71060e7ab817d03063acaa4dc109020a1772a4cc6b70d6636f2a4bc7330bd61932a4ac10106a9524e1ca83a114bd524663a8d8702662c6aa47c1332631523632d86631b814d666dd93591b69026e01c809a8ad7048c2b5548b8192031c129879902bd522631082570f921f3431d882502be031c2175487844e0c44129527381ee49caa42c4eb0ae5520e38c90bf290317dc01a50798e3a41e43a5547f87de426aa3ec3e908ce110aa3dc3bf07b151e631b924ea1cf08cc873547786220dac465409b81c6026c0345475a6f21c6435182e0a8e703fc03f5471830a03ac034546f808e1804204546d895a15b42d652418bf2114c35246d5820a490411146d38da6037436a546b859e0be243bc5e126421adc43b54698e261c5c151823528cf0c64137546580a202caa31c04d226d5076080941ca8c30d64849540d8c4e5032a2fc1dd016951762be84e30a01516e42088650b9550f6113943ca69b4d342e554598b9a154c2d454578ada0702a2ac1ef01e24502a29d1870fae4dc2a28d0d10861513e27a87189e6b07440e58f34a89b07f4291815a826f11e484e92f50839039601f80e5026d512e30694498e2e1452a23c371114d51162f5860c8c571adc31554438d6e0f249b15441845a233288bc30b222d494613e9250a87f004c218543d84f25052481c1bb077508c62be8902845f08c41178760a87720848ac863b22b6002c0ad54398bd6183a344c6890d0e17ac309543790521f1232ac5e10c05194632a87130ca150d60f78f0e826f074409b54338f260562a18c71d0e9550be22a86a49d9302c42454eb7878e441a75ac14d033d3aae7558eb71d4a073475a4eaba85e3aac0e78ec8a85f07440e58ea88ef7090c304417f819e05b4111817e826f02743bd8136a85b2104432942b8b061712940c015000a4a02a14c3c5041604cc7b44f9381b603640318061283e0f5c4ba83c90b5e3e4aa13c03d00d6102440b876c8ebf267409988fc82ff018402f817e82a3054c0a8875ea84b1384280526d8ca649b432a4ebd81b616ba0bfcf571d7a05fc0ba8eb29d7b01847ab805f1d7a05c475b4f57830a06040bc8f56a847096c3cc8160a8434c8c431541f80c6018439883809237204446d48f383760792096c12d11e5238e471839d0726246a471c8e90722238a126c227103a208c3de912710fe093412b83870cd55076153807ea837007c13654198ee22084214800700d5) (q (ReplayFast.packedGroup 6 0x353c1e3925aaa033dac6ad54fd9ed62c42513cb1116a6289c5ac537b9ab63a245138e82a4b7353c7b5c35b26f5289e1ad87290bc2496a3afccd3198e223c3318f6a8d2f15cc27987170e2a137c15982cb07761a5c3af87570eaa1144048843f13aa289c01a896b29d12826359911293ab0e546e24911872a398a3afc2cb058e113415994fd1f9653f41e18451012210fc3af891129b625ac01a872b13a9244671195011c191d7ea7e83c3089a1144048843f0ebe53ac4b5814d006a018c03286570e56244450454eba9ae4c34424931902661cac5aa4849a9ae1cac72b475f87861d7c01a80af12d62124a7580de909302bc1e195030266082ca828503109220441f1832b05fd54162958d98aa072cdca80c59729ff1c948b254fd889a0244633924312d24d52a7dd4e529f30e54a7bcb57291e3962502d4e7072a274e5b0948f1cc525a6031890d87020f5a3afca0513a62434a4789e08d2f15cc1dd82cb09e61c5c22882b30ebe53dc3aa8091087e25a401a896b11c65064455888f110622cc34b92ab99a632a4663871d0a5a4aaaa7bc4510786024421f8969006a25ac4f288ab20ee220ca788697a9ae1a5ca7ac6b3199153c68ba8ca8a9db235c3a653bd833e330c29c8a728ebf15cc16582c709e61d5c048845118ce11343af801901bd288e665896d871a31524b5c4170c251d7e048814d006a42e4474435d856610fc0d5835d0eae1d544b5875f12da1cac0d58a229ab30e5471d4a2385660e549518d6c92db0e5415988fc8ebf10fc159896d18f21cac159875e92d725ac22687570eaa11441598091087e288c46f84cd01523564245840305fe526c9de94e9a9ae1cac1ca8e9ca77b14a46e188c1108e4ef47158e390cc64eda9dec529239f1424280813309c22cda511c2b31446289e3958395144d288e1ca8a2292d71d5c22684510566024421f896911be1334054848b1ab2100c47182ff2936473c46085290e164ef24b4c9690e5625aa6aed2a31a95319e05494ec939f224c443475f99ae319c1e3871d0766201c46d874d0d72333c2f5860f0cea0e7c5c143b58d6e4d8a1aec1ab089a024421f835d0ebe53a49378d471ed2273c1da8d5d29e153ce1ca8e26a9e30e541c2837b1a3d35763a98d5c876b10fc1598c5f197e1d1497388070e1a0ed2a77c75329cd53a622684510566024421f94e91ab228144af94ef0ea60e5450654ef8e5628226acc2cb037a356401a8417091553a622682b3012210fca7489fd11be53b498694eba9da3a0ca758e8ea9db0d2417f54eb85fe04241a2848b1776100c120866521994c36a6b88a9261a3a12a74c2b3087e2792a73c3951d2127f650294d713f9357615994e725461cac6ae54e7a546356aa72c3951d0d060e0c18a88a9bb535c742514580b245123afc35d0ebd4f9e29487428ebf53742268d4727ce1d7aa71d4d729c30e5471754df872a38e2a6ec75f089a02446ac80cf27cf136c38082fe91d3018402f817f033e23a294cd29927cd2e865d083991c5d536ea6b88a9261a38b27b9c53729ae36ea509d4d711524c3450949e98a6e14ac4f44d5991be255e08482fe8ebf1d7c245856f08a2255c6ac871328ea3dcc3ac547585fe3f3637e860e9ee71c4c39e860e9edf05c452f4f6b91661cea584c38f161135669bc8a1b85c225ee18b82fe92af356421048fda54635aa3afc48b08a202440de83b705961d7c47e8417006a0184031895706f60e144bd48fd856610fc7e6475f859606f42458403035611440488f6b082e2c3401a80cf0442253c47e875f14353dae2458403089a1144048843f0842006402988df05fe04141a483451ed60acc7e58f729ed751d47c2870b1eb9286e3d7820b1ede16e47b5412d80c2017c0d0812d143551d61598fcb1ee6473a3d7c13325521ebc28452a98416074a7b9d2a929ae36e4a488b1b0d66082c7b952a99b6e2c745ca8133041609047b151cf9152222434c8c78a09b258ca6b89689f9b362c7c3d4d71b0d2bc61c68af09f0b14ac6374f6984660c7c1704f678266082c7b383db1ed1356600e81be9a8f0344170802f037d28be5178e39070e33fa586c11b0299274629b852b1b39241e0c18aa10a622a622a7c19f0a9d14e629c817086bb15bc0d5844d08a20acc048843f012611f423d80af0152273c1ae83cd11be49bc6a386130bbe1c4c2f59475063e0e0c7c28907161a274495687b10f5622243fe869b253a1ae46ac4907920e388a7c2cc5f197e32f462986b922e64e8c34d4d4793ca27447f28b0da5462c324f2ccbb29ae32fa4e8d2a31a8d241e5a591cf1ab5237e16380de879b257c4838fe513950d7604889cf012615bc0d582b3087e0d7446f926f13a2185430987130bd651d418f8383079a2794517867d1a620d6c1da88050f664a5c7b6c39516650f3662e8c9b1932313c39186b9079a45cc51dd1850e9927460d582b3087e238c4f294d7165a27446a44a2f91564a8c44192d91a9927966a58b2f13a30d6c9549296939f0c849b2802301bd238e64b94d71935237e0d582b3012210fc0de82cb029a00d44e9890129ae273c30a86130bd6274411088e3252e27543d8888927a90d76049856f03560acc21f835d0c2a184c3898f8711be49bca3a8321063e4c541c182210b76279451787590e82286c099904c945f19f433f807b0a96067c0b88a1b0266) (ReplayFast.packedGroup 6 0x396229cc7af167e138c3d59290871f0d1c3a98a988707007411082f509160d1c3a982b3146601ec37e860f0e2617aca0b8c6d07060f0c1db854b18e6533c637859726322bcc79a8fd0870700741dd8b0d023e0e0c2a593bd0a722df41c78c528a73068429c8a5c9467100c4718a331f0f32d465f8cd509c614dc9eb87aba1e614022ddc2f509160d1c3a982cb0566024421f80350382105c1ae8a9929c63e1ca6b83c329f50d76159817198f2535c63a411d8ea60b2c86c8091087e119438186590eae0884a80848b012602bc01a811d0bfe19c433f9385234616ec3d581710786152c1ae8d5b872a363a1aec35d072a36ca502c59d1c950d764e88d5b0b26165c720835d1409356e828905520663f4478483e701e2083ca134a05968e523c723417187762c3408f854b02e11eae50283bb0f56537a502c3c314091eae0d587aa8b7731e463685bb0786356c956cb7d073e330a6add4cf18fa28f638e873b222622cc35c8855194e41bc65945bb87762c3408f854b147904760498659056616ec33c811d07760f0c6ad950d140b2814a6f4d5b91c631e46ad89d11f822c1c580835d8d72444a08ec2b3035604741ae94df0f5750a495687ab21e24a44a85c3951cfd16ee159950b07760f0c2dd83c315325436a6b94fb29c116ee47185bb024e53446ad8fc126322be22ddc5bb14673f04519550b81260acc0d5811d06ba2a62a80c47d05fd060e08c950108c60fc40c15509872a36eaa83c5932079540608c8463004e0bfc04882c70152037a2ddcc9b196a2c0c65f85bb29fb164ca75c20b2781538e16582c72821356e7e08afc979732d465f8cd526ea32a254dc0f523512a661c88395179528ce5838907873e2b420c1c2f50e02122a0b8c1831b0a067c483817114662a8454c8d5b1535060e0cf94e3030605c41ca8ac0a9c7067c29c8f67280551d637d848aa7d31bec3064fc1a9ae32c465d8ccb1ab6329276ccaf7192a327c6488d5b84164dd251ec19f277a28f457e8539145928f651e8d51873e2df251ec19f041616ec29c8fc11db23f0c1418a3c8997132c8b3435da9ae354470f8b2d06ba38526a8cd51255a53526a8c7ab21e24a44517c3951ce90d7694b8853258d04761ae88e329ae32c457f811d19750d7664d8cb5160632fc08ec4e30416164c9f44119889a0d740588d5b023a53ac0d581b90ade3544a3a89691ed202c41598091087e0bfc18b8119237e0b8495784cd2936007c992848b0a52052c0938403031e0f541bd8423145d51d6058947505fd3586a6b92e91ac61ac46b04bc987222f22a3ac44d01620474a75856f0372356ca3a4d65a9ae35926a8c451089a02c408e94eb0ade06e40d58d5b29c625a405882b3012210fc17f8317023246fc17092af099a526c00f8237264a122c294812708064de438d8421240e183c32c94fd0a123542a7ec83f108e41dc45d873b19ae31a435994f5878e1d32a75c1e705fe25a408291bea9c7356c08e844d037215bca7154d1a9a23352a71c0b105fe51d63ac811992d20c5c8df82e1020a040400f9379264a052c39f87310232069a903d20729a525a601280d905c10476058844d01220b1c0dd92ed03ce15cc08e88970e2a0eec4b49474930b0e541c28984a3e347c41f15475a99a0bfa6adc0b1089a024434b8d5a974b0e445d24d6d8282088a6adc80114352c461ca8d64900300948dd82fe8d2f02c416381bb25da079c2b9811d112e1c5463383bb12d24d2a1aec44d08a20acc21f835d0ae6137c38a87170d2e3da44008b111f96356c6b6844d1f963da422882b3087e10d432b872b1a9a383c719835b0e4a17948eac9cf0d3535b66a58e37078e483440388db076a4dec7184d5b993635463958c9c96230acc21f8c6d16221d4c75994e296230acc6a58e0d078e483440388db22ea24463ab8e2290030d7434b8f690ae61c5c38a84df089a1144159843f1222356c5888fcb23aa17fc3098403086a195c39588011aa21d545138d67872a35b234dc5e50d721a6a6a8cdb10e4a14ac2cb8501107e41dc8ba874b078e1ae46b3480190020f1c6a851d5856653a4a6b875529d61cac1e38d6296233acc2268451056610fc3ab875329ae53943a994751ed20acc295859723aa53d4099937b162153d61ca9319078e35928eac7250d5e4754378874b0ca62354212884d0a4951d61ca8e5896232c3c1e38b109ab70acc21f8d5b23fb1cac63d4f6ba9ae53d49744d5b8eae0acc21f8d5b1d67184c23e94749ab7535c4f28c6115fe32942cb852b078e082c6a7d175263650aa400cd511672395c90681330c26200420188430a0d2c465878b5106b648342f2872923f924461ae8697056631e4488875522ee289e1e38f6a92230d742b984df0e2a1c5c279869718f21134159891108a202443ac8a2712d6053492d82c50c26183c201847d0e820bfc6cc9253116e2c440d494fd07aa059c0c18eb31695289e7b48fcb0566289c6a78d5b015e02a42cb925b1f260b1406f4d5b9ab65402488c7570ea624448bb83c7241a201c46d917529cd540ea4c8dc2a9fb14ac280883f20ee45d2588c3c71a6d289e6a78b110806122c25c8a2726f710d432b4b1196225404a4794fc9623356c2958f5c944f353c588937b28b6289a588cd5b28b60f1c5884d5b878e356aa2dc52b0266082ca2d931ea4b70b8406c80349a9f)))) (q (q (ReplayFast.packedGroup 6 0x6ac948504d8ea602c421f904d145e539a826c4e30ea610fc748859327ae215c42a884310ca4134879c5c50a06080c0939324a09b14ac7314f878ea6542c1cc4d67a5b231ea6aeccd721e6330a6a9c4a3099a037a5d0c4e30162024421f88871116210c42d9291035607a4093850708063b242518463004e2e826a4c72707921d32402c80503cd31861c68c509743079c08380de96b709943284b558426052a1ccc2cb056610fc1cc8b0923f92d469488127035607a2589c80313ca538a584c0b10eae2c242078adb1623036c2314b0981623b24a3a84a30c1a0ffc2314803996a200c64d4adb8122103c20b8463006a034c0db81e903ce04ec1114807916622ec420886925690e6605882b3087e238c1cc880729ae3dac3a98ccb145e29be3ab8cba94d70e845354a2f89c60e0c42b88551086219495a4807887e0acc1cc84e3209a0b1c0588091114622ac42190f125220e0c0d58cbf03d2079c09392af0a0e128c2018ec8900b08541d08a6e9007335465f8f870a6e0e0c962840310aa049c43292b2873332d4a6b8cb0823b046408e82f51ed24364159843f100e0e645178b1116a23154401872b16622c4c271835b1d662d6c2f589e50cea195c5b18adb0e662c22401c72b1006359c0d6929d100a216c948856509ca383a401c9e51a7206b494e8803100a222442d92910d3638ca5a8d4d70e5638b45aa91731ac52c4617a90d9056610fc588872b072a3a02588cad913ca1cac6aa8e1b1cf20d6c7598b0f89c2391256cd4d70e5639ca517c11d100e28bc58e82b3087e34dc0d6929d100a216c9488d5c945f046408e8807056624465138d5287330bd47b490d9056610fc630891129ae28bc1cc8d49165a06b494e880311121a6c71486510cf219dc5d0439998c2244421f82b329ae28bc17a8f6921b2138c5888b0f06b63acc5a886510cf219dc56c839916ad3ace2f2872323a92c4621f82b329ae45cc3a98b10945f1d4c5174911856610fc75991771a962cbc0d6929d100a216c9638910a2ef3acc1598753285210fc8bb9173835a4a4487a929c9d671d4ca8542f5895e0c8c17a4807823a0464159843f100e31746498af7193606b445592e721e252e2403c119023a201c63082b3087e31e442e8af3115643c494881ad18b5318663080dd08c634be1ff83f10c25318617082371d65315642c82e101ba118c1ff83f10c1921763958cb690b308dc30748079ed20acc21f88e31a5e535c6308cb115fe06b4948885910ba2224403869b076645cc66283c318aa3566399837c9a5f319465a8b031a5e06b442e880729a534be6328cb5160606b494842f585c200cc231411d823a0bd4159843f2a4e34bc6ac839525571cac71c4d2faa4e047408c82f525560e5416394fb056610fc697872b1b8953b61e194109a5f436421f8ea31d0253b47508391070a2f34a928d2ea9db1c8c35c869b2a5222241e194ecaa531a6c445885b16be4a42a93c43f056604748fed1fd18f1549633a9496aa471adc32f9112aa43047c0e055178a0e100c309550d871a314a955c2f5023a0acc21f92ab10a71cac42954e98cc61baa429d4e910a54aae4ea88e319aa223c45992aaa9f712bc36c5427aa1e39fa962c38309c614dc96250f3a7ba32e282ad4d729a92d0e0d592a890a7535c66442f5823a046486c82b3087e509c06984a3095e1d5442989e505ea54344f28b430e5636c25a1c72b29f50bd686c89e50eaa10fca718d8b21b227943aa843f05ea122c2018b43169639ac7478e890266138c35b8507107e41dc878936325222eee1e18b5f83560eea5a1d5171b4a164c1c184e310ae216c42188d90a0e523c0998b5885eb43644f28755087e024c17a847d16be1854a8a8741168639ac7448bbb1c9a1adc19b859d20712d0e6d295050b26415481949e58ce617ac82848538eaa0884159843f21e6122c04982f513ca3dac98694db0e56535c5aa8e730266214a4f2c9e5168638dc7118e19165e164c10590fd1fb21b947e24b43968639ac271951f915643c42af95118b3a39325a1d50f2a222d0a5afcb5f1d1e39f4519885384160e0c42981d8aa2304cc10592d103b143ce3aa843f080654447b5930d29b61caca6b8b551ce604cc879551193ca362c2018bc116965444735551d908e141aa8dc5e10cb64e7aa8cc35505fd545e73e8a3321e70e0c27190f30a0d5436395950d1c4954563408614aa2719cca2255118266138c97bd2f70a0d27964f288e3196a543e84a8382aa1b1cac9efc5391c66386c391869b0b264f7aa7dcda707062164444869b1b7d53e6442889b0dd153ae2f292e6999f333c9ee8c70999f32dc9f78ccea9c732fc6698c9b196a33342c9838322fa523e39186b70e954fbe1c193ef0d352f06460885b158b0e0c6d2439797820e5c5624a5d94ba38daa13c119284d1cf639e860ca84f118c01883ff07fa0b1c0e08f34a82f04241aa53bd8b2e53aa39ec73d0e31415683086e520cd4146397864c9e6b1c641dd873107ad297635b8e3094672d7c0998e3692171acc35c8dbe8b771acc35c8e8a8a731acc35c8e3283071acc485411d823204740c1438f8a6236021c1c4e327ad0476257844b0992034c06d8757023a0bd42458753056610fc2dd8383071e14e437e860f0f57177c97345398806535ca7094e50a720eec1e194f88a7306ac29c852b0a6e) (q (ReplayFast.packedGroup 6 0x2ea26a5c21f0a860b2c04881c716222cfc839851107e211f4231803501a61d64676c3bb058e0f5ca8c8f350e6243b433d8742843f0b2c04881c716222cfc8398757043d2cfe0108415015e237e23184a309151d7ea0c871d0ebd200604880350292530a29ec1c7058e0b2c2a18a1305661d4c10f853d162220041dd83d70aa2217609e91d690030b2c1638091006a15441f8844b0a2a06640cd88008a7b2c44048843f0a22144c1f88463006a034c09e822129ae36ec29e885d169239247338abb0b3a08247e8485d91be2174107820b1471237e59f8e3f0416165c7e8453d9b5614f4545421f838e284c3a9854305960b1c159843f02e2087c294839511bd200606f91bb0152133c085421f96220244288851310020fc410f813d0069284e0108415015e118c264848a92d30f5c1dd48df96c239fc748820b29da164c2e2886510c6215483b93d70e0e1d3a400cb1101221444289841507e200d409e8801072a2d8473f8e91041621762c98fd0900337146d7853d151d13762e284dd0e75150e16581c71622024446f9073038e237c1658b110122284c0e38b110596237c6a38ced12d20acc21f885d1002150c429480192d220043ac4d478122144428983f123b133b667681c10bb2046c289485d900225a40e381ab087e1d6456d8d390a8a217269cc51108f2177256dccb51182216c9788ca892d3071c46f82cb16220acc56d896899db0884667c1c101a600c423149698eae1d4c4b48ccf02360702667c43f29ae06ac2898529162653945e5d4d5072a2f2a62ac5971c7d2f2e73a92c70b26082c9b94b139f822bfa56dc2cb0122284e20985150236278601a83ff0c2525a63ab8753035610fc4f089690a21278646f81ab1622024421f83f1006a046c28989698a5227844b449fd872a3a6a4f0d4e7163a082c1ca8e7f258e164c9b94969997e2c0c1058bca91bf00740e048498cc63712400c3b7038e0acc21f87551002118c06982210382007408d811f0a26151c39f913706fe1c642ef92e71b4a36bc5478d991f2233b2400c02107e2237a0e3c2b3012210fc2758451089a15cc0d581c712d2212405881b90e7a496c11b82c526f2200417f80df020a04249928ec90a1e526c3ac872f25be132e26581708e7b105495e44cb8e7a132a4abc88710e24f8a46fc5110a2a151c08d8148909313ac2b981c7089a351c4b48849023646fca80851490bb0e5494e484989d615cc0e381be8e7b4a8c6b044cba54634da0e3c44d08a20acc048843f037606f41db811d09d6071c031806106f60e664c28946838f00643a987551f26071c20985110a2a151c0a441c793fa284c2cb89e0823b06f416588df006a02a420a89570915046608c90d9056610fc08e80b107320bd40e38a27221a07a40f3820315b60854265873d10ba2c4c39588489627536c3958e3b1c4a27949ef485d8e56386a424ce0f26ea389239ec2b3087e326c6a58e231c32383439e906e899702c4513910d03d2079c56d82150996217440180b1144e44340f4812705ea4364159843f10922c4c39584e31a720d6c7598dc713ca36fa589c72b1cda35545898e449743228c97388430bbe545a424c72b29ae4c344248d6316270f1c98c4adb82960bfc00f831705c1289e017803105c225ee06e846290bb0e5442e82b30eaa289c6b5485d85662174488473d878e1cf242ec43f2a1e4752402c8552599132e159843f09962b6c402885d1ace02c44bd8ba0900b02c490381ab10092b6e26582b3087e1d54a0c4acf806200840a544cb8996200e39b875889970bd486c82b3087e132c5898d5d13ca333c3958cc089970acc21f8f6b18f1071e08c8399023a071c265839510060acc21f8753256638e2265c2b3087e238c62a87530cfe327c1cf8b76838f046408e839909960e540e3880398aa02c437e82fe838f10fc1598757038e132c40194d70ea63dcc7434803856610fc4018c550ea619c46ab8e7b078e1a6c9d1920c90070acc8bb44cb81621d5c0e382b3087e132c6388a2f29ae32ec62a867f1aa1132e3ab81c7056610fc26594d7100631543a9867119864fbc66848038ea6332a265c7531971071e0e3839509960acc21f87531ad63a441e383830e7b43d490644cb8ea639fa0e3c0b1087e1d4c4018cd50996201406e81c68733047408c839916120e5495a82b3087e2b3ca6d873d255638ea567d2b507320b2c1638b11056610fca3a8adb0e7a354ca5c8ba125b20e4c56754b98e563a02a3ad2b5058e0acc21f8ad909c62e8496c94750eaa53742c9838310ae2154421886521e614ac4245475a9ae3a722b2c70f0ac94ad695a83950731354e0488215264a354c0a0813b0baa00d41f88ec89aa702446a985dc95b71d6439ec2cb01622c443aa8adb1d92128c23183fd07fe1cf2588c02716214ad61cc82cb058e10fc6d292b51c721d547118593111e22ac46990f127ae4b1c38381ab28220f0c3a752b5816210fca8791d50eaa22ac87892910356079c10a929d87262b328eac4e3087e547a7c3c5090a020d8c27d4b09823204741cc82cb058e0acc5848f8723aa0e543a9843f253a4acea6b8e2ea53b10fc5d092930ea610fc7b991fd8eae3a1a7b9c4e30b260e0c42b8855108621947b990f2a3ab0b2c58482b3072a45de3a9843f209b535c73a4f87823204743a983991f0e537c3ab904ca2e7) (ReplayFast.packedGroup 6 0x31961ae8b0b0d2e0e546324b13887e1d5c5894c65887e0acc3d689cb17c3535c53747ad83921eb2585c02f006252f24e5cbe1198e322c20280991203230441984748d2f52fc697845d219e08dc34b47ad8b660e546324697883a184a1aec35d0ea61a5c1df81bb0eae1eb448085871ed52406a798c948f5b160c2c587530f591a5e585844d06ba0244163869718ce352c4e585871202037a4e5cd4b1616319c3ab82c7089a02444e580de9a972c2c1ae844d0b06162c6a586970ea61d5c5a74d4b86ba162c2c18b0b089a1a5c3ab8d5c9657352c7b68b210b0a2caa7b6c5870b1a372a6a5c5890b06162c5924b0b96160d743a98d4b1eda3dce599858d1ba93db67b6839515ed3db62c6839518fd352e3a985890b16352c57a435d8ea60d72483c90707ad3dae7b68af69ac335841b24d1f870a347a79ac2650ca51eb63ab8d5d169d0d763ab87ad06ba35b476cd2ad1d670e544ac4adb87ae0ee23d6c35d15b62c2c75987ac920f034406e834108ba0bec01080b48f5b35b448387ad160d241e6b68395120d3ace1ae8d669adb0d1c17c4d678e8a35963da881104160efc1dc81ab07864a5c1f1809306560bea6b1c20b10d217142cb8c809ac31c3c2834d5d872a2bf26aac39518f1354e1e18ba186560f8a5c0c59722c50d761ae875317020acc69c8d8b087e2e841ca94eb1c692e86a758c9897032e846e28adb06ba2e841ca8b0b19aa0e7c5c0867f068e34de158927305fd2e861ae8adb174234da6a5c39516512e861598b0b087e34e45d0839529d62d725d0c13325ce1c2c5d04d3786ba0acc21f875729d64b9c6a585df1a6d352e460884725ce1c2c6688cbd0a6e4c444004d398bd634de338860e99a713cc0de85728f5f331ca758cc486bb0d741598adb167e10fc3d78cd329ae33b61ca87531c71334e71594eb1c524b9c97485df0d5e538433bc67720a11ebe3a987ae93a7165ca16931e8f5f0d741598adb161610fc3d794d713a627f45b08e011cc604cc20284e125ed27f62968d9893a7535ca148133072a380420284228f5f0d7416582c715b62c2c21f875713fa0acc3d78b131d0e14ac72c47af856641543d781ab072a53b44e947af872a37e47438e5928b61ebc2368fe498cb319465f8b031952082c2958bc898cb535c65d8ca50a56535c57f8cbb17974ef46524bc98b2e4f0259fc3f7095611721aec43f06b9274e4e98e2f29ae537a589c5370a5a3934a6b8e4893a72c4c4e98e909627535ca7b8e86961b332ca6b8cd4961706ec2b983bf09e60ff4165845d0eae034c86780ab03d235b40f34adb823252d409649e9872a34024acc391177d23f61c28b0a8ac70e1468b454f83820efa096c757025911ee0d58562879b0e54737412d82320efc3a98119025a10fc0d583b907860f3423d88fd1c26389c2a78e0691fb0e5470e8e110b2653fa23dced919250f3608c847b079a0bf404983951fca2d3a1e6c11908f60be4195834705fa024c1e683950f5b0e4456e447b88f6330c6578ca30a9f1c744ac447ba99e0be419582fd012611ec38e83cd15f6164c8b243cd84164a5c1e683e288f72c1ca7e8cb8825b04641df81ab089a02443ab812d08f6272c429447b88f6240417e820b012652aa23dc09110a50f363d6880c825b04641df875703561d4c47e8019161a0bf4049847b079a27a485c806100be153c0964ad98bc6289e86586049223257c42948fd823202442268853a3760be2265c5e327e50bd68dd933d01bd071e23c84a30a2213b4275846282e31d5c17a81c7043e14a4159843f02e2132c1ca94d71aca41345ab8e87035a2f2a39fc1950551132ea6b8b1282e310fc15981708413082c1048aba85eb0bd439f81c7043e0acc21f875510a6132c1ca891111fa35ac0d68b60899731945818cb5035a2b6a17ac73f038e087c17a8f6921b20acc21f8a270e2a1c5c32b84ca944f1cfc0e3821f144e2cfc048843f0a220fc492d875905664de439784ca82e327540b8473f887e0acc3a9817113aa535ca8444cb95b21cfc2654ad99a6e2c746d281ad09951cfe6b094d715b206b458d421f838e087c5888b3f059602c43d583971d92128c23183ff012241cc28a814327b2154439f871893c31d4c2a847ab812241cc288851307e2150e09f8034872f02441f8850f006a06dc0f4421f859602440e38b11167e41cc159843f0a86087c20985110a521eac1cb875725be177c2f583bb07864b9c4f041838306444a4f0c9d519a63354a918ccc872f071c10f87ab072e1d62400d2e71146177c38288b50c1a196439d47ab859602445888b3f20e6104c28887410c290e5e165809116222cfc83984130a2a14443a98551027a278210fc2b3087e087c1cb87570eaa214a29ec59d0abd0e5e1658091038e2c4459f90730a7a0e5c3ac475f8cc631ea1cbc2cb0122071c5888b3f20e614f410f8543056610fc1cb873f0f561c621cbc2cb01222c4459f90730a220fc423e8463006a034c676421f8a860b2c0e382b3087e087c1cb8755100214a43af83bb07860e5473f8e6317531c944acc59d22c920060488b11167e41cc28885131a720fc4231803501a604f410d4397843e1d646a5821f0a860b2c04881c716222cfc83982c721b210fc2a387410e7e53ec40083bb0e32177c87683d70ca231e41328daf072e36945e488a3118221c442d895920de))) (q (ReplayFast.packedGroup 6 0x6eca5a85730e2e0eec3098321082e2f2c16d46978eae1a5a4b1c73307011a5e34b89630106162c5728753087e3a445eec8a911121efc69c8e8c95cb04cc3a989d10416162c3a288c10f6a211c0e98ae50a051a5e4b180830d2e162c21f88a911121efc3a98d3919a12f5e2cb8d4e92c70e5463c858b010610fc45488890f7e258c5aacd391979258e2c588a3116a14dc105838d276a4f0432c839f0b2e258c69c8c5692c743246538b790bd61ccc79a408392c6020c15a8cd3089a0d745aa81bb296a2f3e1dd832105b6007c5e5c0250f5a4d2a5c0ccc322ea32b25b7c8830f7d2d563a98b1e96070f0c8b24963872a020c4b18b03037632a41dd8757078632fc2c18b8092c7020c15a844d06ba10fc4b1875719a62d542c18afd12be2dbc0dd94b507760c8416d9355003e029c0a5821303cd2d562f192e705662d525b7cafd12be06eca5a81e5077607a407c934a96ab52d4579496399a62bfc4b181bb296a0eec19082db26aa007c3d6c0a703ce2d540f44083856a0d7404187ad072a1d5c099875315bf162c74888a310864c7c7314a2387222dba3d6c35d056a020c2c5843f14462f2c56f94d70566162c3a287b511461fcc09987530f5a090c1b2835919e12f2e2c5844d012210fc56f94d70566162c3a287b5114621c40998753077e1eb41dc81ab04860f3c7f293570126100c24584cf1372037a56fc1330b161d5c3a98e871146210c98f8e5894470d7415a83950107020c63c46978ea63352041c0830d2d24c61e183b8925f1ae466846978eae1d4c34b48e386960d0c06f46978b1610fc51194d709961d1446082b310221ed443483bf03561a5c62c8be319860f2409846978d2e238c1e48c5291c714dc105874928551a5e471858b02625432239d0e706f911be35c8cbc81071d4c3ab858b089a10fc23794d709961d1415988110f6a0efc1dc81ab0786020c661813117c5020e15983b9079e0f0c18787570b1611940418c730263082c94b82e707c5020e1e1858b126224bc5ed93550d7a458c94b92a901c2166c098808288df162c6658cbb0a6e2f2a15ac46f296a0ad42398697056a11bc239858d18fe0e546074473a96a16242c58af5296a162c2c4839517ad0ad623794b5056a11cc34bcaf7072a1d4c5994473856a11cc6768c9a88e70ad4237835d087e11cc69c8adf0e8a22a43da88890f7e373c04c8757077e1a5c7104adf96163042239c2b506ba2d0c5e7843f17ba230441987450fc62f8412184cb15b21abc32c8c0f013211cc17984b915bd303e3a98dd497c31d4c7174bdd8ea6305a5e7c753193d2d0e1ca8c6c95bf0cac38142b588de52d41ae82b515be2d0c3a9942896870d7423794b5056a2b7c21f8b431a721d4c1ca8b5796162d725a1c35d08de52d415a8adf072a2f3c21f8bd716861d4c5ab4bd78ea62ca25e7c75315dd2b7e21f8adf16062f3c69c8b0b16012f3e581843f15ea2bfc5a1c4051182228ca6b883310e211d41748eb8856b0ad463c8395165b1d4c6e24b218f7e3112589cdff161722a44aac8890f7d0ad615a846f06ba2552572c4df035615ca4aac39512aa1d143da81330eae1d4c1df81ab1fca02649548df292ab1d143da81330f5b1d5c3a983bf168630e227ec52d0a6e392215ac46f06ba0ad427e87450ea61ed43ab8c8f17c60efc66180990d2d13f63d6874511821ed4419843f077e06ac3ab8955013211d40eb840309fa4edc4e5c6590c29255664285371ac51eb646088690f59238e1c68bce8f7f179435c86928f5b1d5c5ed8537041617142cb8bd6856b0ad41ae843f118220cc3a98ccb191e2f8c202809908e90ad6237835d056919de3a691250d250ad621f8677074a1eb415a84050bc6230445184cb106621c418784751d72180c04c809704524d1433387be856b1eb421f8677010e2f4c15a84cb0d7a1d143da89550dbe1d5c1df8c85035614dc10593c1269a166c94b80e923511eb66438bdd01321d143da8757077e32ec34bc1ab252d19de3d68be088df0d7421f82b316161a5c33b88e3139631b4486846f165d243658594c721ce2432237cae516422cb41219293110e223443887e326ae11bc17849cb8b1a35ba471c6770ea616242c188e30eae37ca471c35d0cee531ca5f8b0b0b12160c2c5839511c52436a6081bb03ce03742b981e907761c5444b890c91c72bd461f8c848cef0d7458586970cee238c6368ced072a439c1598b3f087e1d4c4e548e38cee0d7458586970566238c60790e705662cfc21f8b1291c710fc1ae82b316161a5c33b88e2981f304c6e88c671c552c4ea6b8dcd181e0264a7592e90e8a38a435787e30ca20bc433c823d171119de1ae8b0b0d2e531c87382b3167e10fc3a986771626272c5b08e011d3606ec0f484050ae6049c46084df2a39272ea6b92e725d22d5c2ef85e50d5e06ec4e58e96987f06ec0f481e7042a052a589c67706ba2c2c34b94c721ce0acc1ca8b3f087e30fc58181bb03d223042b98b13024e211c26f8502987f4ba497394d70d5e177c57f87af0376272e32b87150ae519de1ae8c650ea62c2ca5f81c9029a1a5c1598b3f087e19dc4e58c491c02319c74d49cb93960acc21f875329ae47f24e5c20b0b6610fc15994d702660724a6394b104421d4c7898c3f013237e233bcb0d1396535c97492e70f5e1abc2ef867698cf090c04c908505e1) (q (ReplayFast.packedGroup 6 0x34e45808ced0b2e2be20b8c395010613ac66985730eae04640d585ff087e230445587b31066220c4298171252e2e8469c80990f7e2f7a429c43f03ae1efc5aa41d7a52e4aa404981270a2a531420c83f1219e0bfc2f88fcc8233020ca5381d702322c7a0eac3932805074e3ab88fc8233075c08c87570b0e36ca08cc083294e075c58f808309d6529c2b987570232075c0e98db309d615cc0d58d6483a706ac21f8be30eae0bd45838ccb1986228c4608b0d041621c43d981d303aa049c174851508064d5a0ebc1d7072a020c23ad4a715e6161c23a41d7872a075a19cc51125ea0fc419c41d78106529c579808303ae11d63ab8c7283af23043d984eb0ae606ac21f820b2552049c289852918ea0ad4265417197b6321404c847503ae047620181270a29046604184eb0ae6529c048811908a2113408e817110a6161c48a8f6a90a711342288757012228347b542f59986161c5834171823a046422680830eae529c0b8809105ea359c48a885285eb02445068852823b046404184eb0ae6529c4888395089a1144048895f0b0e23e408e82f507720f3c578495f8eae257c7b5c11d10a5244608c8083294e05c41ca844d0122244447c8852922311343ab80911ace244234dc5291f810466041875709d615cc0d594a702323f4434d88fd91fa2ca42c28b4e91fb16342c38df28d3713ac34d8d1f11fa359646088690f66228c438820b2552049c28985150a52100c2e285971cb20d8c9ab469b9156220c3a284eb087e1a6c1598f6b1fca3594828c7bf16b93f963df8e8c9ed713ac7b5469b9156220ca6b869b25ce3a5c2ef93409fa30e5408c4fc1824e4bd2483c733290504660418757294e10fc7b68119161a330c58382b31acd046604194a70232241a7c8c88710f218b2483c7571eda25b421f94d70566241c1dc41198106529c3ab81191edb3db4642858d15f93db62c2858715e904660418757294e13ac21f81191976132ca6b846f05663dae9a1845d01a652cc17e4119810613ac2b981ab294e10fc08c94a70e8a535c1598d6515e5046657f88c10e8a082c3d98d6525520acc09392e90a2614a415a40838ea604640418e390232020c1ca8c9a9e6b385c2bf8dce9d731ae43df912526c5020e3a980829c5316746764d638e621c626aecb6f05b5302e605857b18193566251909d08c60ffc9f4447b8b2633b2041c757023211ec0418d5890cf219c9da4d59887e0e5470e8e270af6230442d906f1c2133ee1c28cfa9aa3037456d4d4f868e0bfa23dc75708f5352e3df865d253111ee0418119192632542c9847b087e34e46768c9888f7046464a80831926164c64f871d0af610fc64b916529ae23041e182b310b611ec1e04ced8f7e44944ac4ca9870a344a633c4e318af13847234c518afa16246414667870e33ca08cc7530eae0464041866696df17c43094667887e30fc6288b6f0cce539a628d50b19692a6654c94d0987f15f42c18e6a96df543c65f41198ea60462238c8d312b104663ab8083023234e421f8b6f187e15f42384c3f887e315c21f839516dd2ed60d582b3077d2dbe5e58a6f2a1e2c2e5858cbc96130f742e24a6f961632ca517c8ab16de3a324acc6b90e461d2a418c4e31eb90e0e05882fc82631014979412d84ca356208cc1190106436421f812d02620e0a333c57d2a1d04c62be8395026230fa1c1d0d9087e0e0c238c58307990e0e1ca8c2f187e090c2658ad910621abc35c86591cf60e1432882651a2d04b65e5812d2a1e32ec098c5e325ce22ac15990f114dd04b65e58cb1195e32e429b93b70996196432e8667071a1abc6598b7b16b6314208cc13101060e0c238839502322d3c737857d16124f4c1a389588233020c21f8583025a04649e983472a1e20c61c88bb488e30b8c1d2843f18ca0e544188e8708e237ca418c2e31062543c2388dea906339d49c38df88707020c21f8831179604b45178cb91986138c1c1859310ae21544218865299e43ca5e5c57d0b0632ba517c083087e04b408c80b127a60d1c5e58a2f1aa12f2e1cf8b7a906310fc22f84a3095e31945e58ccb191e32e466184e3299e20c2632c57d0b12160c6f04bcb98e62f2c29b88ab276e43c432c866707061c0c1a38b7a9063101428088451062222423a929301260acc17e41318262020c63c87530b1610fc1ca94270eae3a425f0c1ab077904c62c58083087e2f8409887531a721d5c62bc8ab21e2220c3df8e8d070639ea098cbe10262020c3ab843f0266162c3a98c3f29ae22ac46082b321e21ecc1df81ab2522074c1058e6e987f3a1ca878e74981f090c56c4be1872a04c2537d173077d04c62c581c9010610fc5378be1025a535c2c588c10f6622ac878888f101a1d5c60782b30b160efc1dc81ab07864a440988cae981f2f641c18bda97c3072421f846100622f84159854e97c3162ca6b4a6f8b16020c21f88ab21e2220c5378d390eae1efc659838319792f2e45590f114df32c41c18a6e9743321c3df8d3919111afe43f882288e310142c484cb1152535c35f887310623ae423a8471048e4d1407491828d2f007c8c045cb8b2e1d2a1aec6150c1e105c96440838ea6020c6ad8c6c856b1abc46088690e8a20442e593b7278212e432c874917421c0a041c75317960d7415a808315ca1a5c1ca8b1e9797020c34b835d056a2bcc572ccd3089a) (ReplayFast.packedGroup 6 0x37425783b907ae2b741e18eb91b81071e10f81d30162020c08c8a131622071c764839705960bf20e3c083213a28bc0e341d3843e020c15a811916224364048843f03a6137c38a871709da118c06e84c9095e3594839847b0ac60f5c1dd83b903560acc87394d72526195c585888b10b615944f085668acb0f2468b456389da118c257871509be436421f8add08e60f0c5858565176a535a239c473077111ee08c808309da118c25784df056a436423d8d3915ba2c3223dc08302320ad42b1843f08f6104c4bd83b9077e0f0c0d585659156529456d4563887e0ce42098d3912f624c458541d3887e15944468b0d0bc62c8444788a31156234c87885631a3e2d5c0e9824317d62d6e2c993169643158c2bd8d1e961b39d474383391a4a164c536c7271f8122366ac8a6c8acb10fc6b38d0f14da29bc23d85e3111a228c45488ab29ae222487882b316420ee41df8243078606ac0e9856515b5223621f888d08062c2c1e183b905664a4c443887126ae090c617857b18712c2e56d857b1d723a32446c43f0a2a122c04981df077e0eec15983c3252622343f18adb0af652a461c4adb9d7239ea23dce751d0e11ec74b4a6f8e6617dc38c4a6d882625ec28a848b03be0efa19cce750af63a1a10fc083056a04644008339043e200421f94d705662c3421f880129ae0acc447886514da29bc1f88d5108c529be40085110a2a158c68f8a6f0916013c05980d1199e25a2537c52909724442536c43f1002535c15984cb0d5e22a444488a310e2178c86c8f6b0806180c9ab8659048609045908b5b16e111d602780fb01650ce608c82b51002020c19c821f843e2c3423a49e18b3a164c7284801900239bc2c08b4e900315ec2c38b468673020c15a8119087e0ce473a8e870af622ac878906f1cb11ebe642857f195d0ad63ab839502320ad423083f107fa00840198b1101061ebc40087ab945e1eaa400c5e308c200c421f8bbf14191ebe1ca8119056a11841f883ff07fa00840198b1101061ebc3d585150a52050c535871d087e34e430686590e7622cc44287bf13c11ebe0418119072a0ad4230803107fa0fc4536854f08c20fc41fe843f0f5e34e45ef47af856610fc3d782b3087e1444294880094db3db451ec511145f14540a1855093c30e8453642b582320ad401789e105960e0c2a749e182320ad40198463095e132406e801f01060e543ab8b1121b2024421f89e11a9628f453784031fa228bc63b4a6f887e00cc23184af01ba43642458fcd09be1c5438b8adb161629bc7f2d09527ad3f3621f851503be0efc15994d6947b352c21f871d147a32c465d85931156459487883c316be4b1a6a5c03308c612bc26480dd003e2c4486c8091087e28f46658d4b08063f447e68a2f945e178c15990e725264c143284fd18bc61efc32e93029a9700cc23184af01ba43642458fd10e2a1c5c6a58fcd15b7195c56e90e715b5352e21f8d4b1d7214a41e1851703be0eea56ec7170e2a2b727e8c03308c6037421f85110a2a14a40ef8d4b07764ddc1eb87331f9b32f42bd8cb2947b00cc23184c9087e104c69c897b0be2122c1df83b90c1a077c1e186590a2e3ae42948a3d1979278608c82b5005e020c1ca8757087e0ce45df8bdf0bc6283215ac08302321d5c5888091056a284c8398fcd01621eac1cb89e09f9b020c048811916220ad45099073072a1d5c5df821f08eb11d47b5ce490a292de61cf8b789c93153c08d83be856b020c08c8b1101220ad47b58d6520e639227e0c3c922c93dae251909d08c60ff428a814329253926588873d1c9211f41cb4e49891614540ef8d189acf2c440488d0f1a3206dc6a390731acb02b420a848a9a8f024439e803507e2122c0ef85149a330efc1dd832105b5343e251909d038e118c1fe89e18a2a050c4f04ccb996215ec65d42b5887e020c1ca81190eae2efc19c8bdf29ae0acc2658b11161a0ad42948511082a351c1df42b5977e2bcc15a8c7297bf2efc45590f1196232ec8378ca4977f2efc57e8581195d2efe2bd858715f52e8668c857b1a1d2d5e38793d696ab422c39d4b1384862daa586c4ef0a9d2c0638781d295e3050ca25497b9a5e25ec6ae4a2f8bee28bc1dc871507ae2b761348656872f0e5c3d54a2f805e520c1dc873307ad28362a782b325cd25560d5891587860ef2488c70b21311ec62ce8e4888eb11f417e42b584160ad219cc4131ab234bc245846301ba034c6ae80b3003a153a0ebc8a303a71fcc4388365023a181a0b8c4eb0671046604184eb0ae606ac66994a7023205c423a875703a610fc3d88d3916ae34e421f8a2f25a2075a3d8c43f1a722c4c46088ab0f66220c7f28b2120a2026494b447582e2046404184eb0ae606aca53843f08261454419812708ea2c1c668875705ea330c95489550f6111d60418171023211d42098833294e10fc5ab841309d614543ab81270ae606ac21f891125a24aa2488c833145d11d627584130a2a114466994a7012211d42c3891507220e4ca01891115b9257e33f861488eb104c27585150eae11446698091141a0e441c98bbf12222b020b8c08302e20e5423a49118cfe051496748f998e6161c57948538be2183a0b8c11902e20e54041841309d6145409394a70ae606ac3ab88c10f6631cc9548af2906717ac338860c82e304640b883950106529c3ab8afd087e))))) (q (q (q (ReplayFast.packedGroup 6 0x46421f88870cce046c22f84af13ca1cac4458585115222ac44490770f7e39e46888e410d661c9c2e5488b9bae071c6f2411b8826046c30687410feb2b6c288472b8af62452333c119025619dc44394a7087e199c454874511121da43fa891511161acc3958abd0d2611842ef870d07fa0fc428a812706ca0b943088aed8cb21baa48ac8ab21e222a44448593258e4f5c0d5870b0e0e1a648b282b31229199e2c2857b11162af4333847a957b046c209860d0cb21acc55e83871b512af668b8d031467165c2989078911734541c38e80910f529c86c843f0eb22b141e183cf29f6279444388a91156222483b8eb922ea203c72e48878af6161486c89e5087e3ae47208de51cf2165c209811b0d660ccc30690390d020d3a33bc12b023219da406c4e50b3a4ca42af480b9a1a15fc67a411b8e2e046a33bd4a7087e19dc6128c37101a118460283fd07fe15fc45488ab0eb2222483b90f11ac6202a406c4130eb2544c60d8e291865202e96c880f05660f0c5f0880a8cef10fca5386770fb622ac87883850eb220346868d050a7b139429e480d915222ac83b8889087e2b141e1880e8fb722ac87888a9111239b43df8e8b0bd61f6c1c28d1c8fb71ccc38c8e4f09be14f233bd4a7087e222c3ac87db0cee529c86c843f158a0f0c1e794fb06c60e4c4f286b31d7239a47258abd0b3a050c7c647df8d661c943a64677a94e19dc3ef480b879234349788d048fbf10fc3edc3851a1a15fc67a84132a2634147148d1a8cef1cc43ed847321b210fc1e183cf29f627943ef87f306ca1c3438486b30ced1a6e2a3869a8fbf221c3ef93d502860e4c55e47db8e6211cc19990d9087e0f0c1e794fb13ca1f6c1f1880d1016221483b880f8d661a4c382874c8fb7049c199820303ca07ac0d5809305e61f6c878888327aa39a49788e4a8fbf0ccc3ef880f20d60bcc1598093077207ac1e1820307c5222ea538e6d0afe37c420987592a263a2c676870f8b3a393a095cb270232222c0958b2f0e1e28cc2c18aed0266228c421931f183d28ce08c812b11162c9c597870f169628cc121858311521f8483582b3077e160c46087b303562c74099893096972d4c099820b13a63952387ce8f186a2d2c7418beb0b1604cc1218e9111461fcc438884306ca5324386870f1d1218142818adf8cb22b7a597ce371c46304c5978e2b0b0e090c4518871299238c42c3820b06660e148f88cff174a2ed61e1812c967f228c45487f30fc20d94178809327652cde33d90c0964f222c0958daf167e2ed459383fd25962cda5dac12b176a06eca5a8cd3089a2f3a5dac12b111636bc59f8b37887e2cda5a8c6590e852cfe6098e2b04862cfc21f88951c3222ac878906f1c192cfe60981191c6e06eca5a8e0d05660eec1e1917511a61f748354adf8a524302445cadf111604ac6d78d8b2a0a160c45188430806473a59bc58317812b7e44583f102562c9c5728adf112a362c21f8bc095bf04ac44583f115be2c9e230890d29692b7e7118403087e11f45728e6b187e138c45188ab108643c45a885069117222c0958119087e36bc56f8b371b862ed45ef888f113623043d988a310862cfc5938133263e082c0ec8c1f0132376a593caed16c22c9c19984bb0dda1abc35b89e516b12ed65ef853717692cde5ef8e371826374459784bb0132528a4e9c52b13a52b7e6d781190256222c1ca8ccf0b06223c44d88c10f6622ac83b88a3108628cc56f9513166e4c7c687820b03b2024c2458e5b183e12e435b8d2586661bb2687d51315da2d6419986b713961baa59bc13316b2523c2cb8b3695bf2d840998ade9467160c51988a310864c7c7304ccf9c6e38e459795130b0e22ac7189077291e165c706488b8256222c55cd4b515ca2432445c11902562ae44454ac58e6211ca55cc43f0eb2544c55c8895115641dc8788ac516e338645858e309573225471b950f1cf922562c1857b1c31222e21f8e231cd630fc55c8e4c82572dc4a5384eb0ae606ac08c8395112a36bc4458403163a161c0958ea318923a6c4248c558486433244ac119087e36bc44584030826370c44a8d7a91172dc427594a70ae636bc275888b0a2a049c0d588c10f6624c458e4beb8e6e539a5efc5870b0a2c9a5dad3b70cb2197c30685eb1b792dc66d78da5087e15ec7f284e51b312d5e1f88460964322ac588c7230d6e2c362cb93229617164ca474adb8e2e184a55cc4e5118216749044a2f8e821832509cdc30cc636da08dc4130a2a2c442f883ff1a32118c08d84a31a8e0702506c1190eb1275602780b292f716142bd8de68d37050c28b41198ea60462095c58711821ecc498869b0b0e23043d9820b12624f04093812b0b2e4bd42a38aaa9263161c95441198232275463c491186860aa2446c267079e0dea445c587163904663a9811883af090c0eb47ab8b2631522b3c5850af6378a2b2c5470a210ad6121824116d9071e2cb8cec82331d5c08c81c708c20fc41fe802100662c4404187ab0569158e1c98ab888f711ec2bf857b1be511ee73785851bd50ad608c81c708c200c415a843f1002153c159847b29ae41346fc8e87141a164c488447b8232071c1cbcd2f08c1087e3f981d38e1a0d920e3c2b5038e330c08c8cb90af610fc45590f120de32b20e3c083056a046458890d9012210fc0e98a13038e13b483984630596) (q (ReplayFast.packedGroup 6 0x105c20786710df61cd424386670116304a406d38f182600bc2f884f50e3234e439a417f823604ac20b880d1066008c0a5817f11dd20ce406845f0b56046c3ac80830256105c2078c130eb200bc0b3840f082e13d448384390b562234419835c965b077411184cf090d20ce37d86f1096e121c05380de901b16ac08d8759010604ac2a581e1004a017c0308d190b8e076c0d345c780c2017c0d241e1881e171c861845f081e04ec0f0835c88bf02340158d1883c31bec33f860b090e1c648d181e103be117c0d345c7882e103c9c78c13005e17c427a87190be2183c37d867f090e468c0d481a503ba117e1bb83ba825716ac3ac811b0106117c240411b8236104c596875309a620cc20c8411025616ac4068c7b0a8631647c985c7157a4184285850f271e304c333872f0da6418c3598c788b8f310c0a18547111e21942e3820303d64e0407b81a8965b046c596883389d6529c0dd8577095a20ca596cb2d0eb1316625d8c6a965b04ac08d84130b5631642a18d0f190206ac68c83bf165a21642a88d390cb21bc433f94d119e624bc8334c819902322e63c880518e132066418c8109ca322a687cc7d1a1b14c46374c8b988642546454c59995e328c6428cbf09ca167484c4adb8bca1ac434a4a7394e60e2c62c411b9592046a1e6c9bd0aed046e56d811b0d361d4c095880d079a2af652f853318dd0f3656d811b0ea604ac4068c79079a31ea2a1c5970b2632821e6cc4318d631bc1e68c7082371d4c08d8abd21ca12240a38bcf014e144426d874101b6150c3064cf398864eda406ccaf1946321465f87af198211044064ced81b20b6a669d1751955322e6458c83231642046404ccf8b261ae4220905e95b72b6c2a887f495b7050c56d8514988716142bd8c82877b023404783bc987f03341119390982700d45f5c1b71a312f86617918b18452f762f882388a8717bc2a1808b11bd29e61ca8385072629e2597c1e503d203e411143cd89760f32596c14303d2346487d801f016d0f3622083cc964f16142bd8cf291bf237c2444b1d9a1a202c67a88ab21e24202095c12b159313ac0dd8577294e26f625685ae9067104c1f8845c900b110439546678be21c62095c5ab025511de22093dc879b1644402906e825704ac20983cd072a11dc41989bd1592161445590771b22165c39286670e952b3625d8da69593104c6b949f7963a4f724dec5930af622a4455872b111241dc878844117c2104c6be48338ea611ec45590771b52164c3958959088234e46ff4477872a04ac20983cd12f62cb46d284030b2622ac8788833137a11dc87e80930406079c0d585610e0e27ce1ee9164937b12ec6e14833882635ea333c6b31b4d16de2cb8d908ab3179435c932f26c504ae5648395079a04ac33385590b6e20cc35989f30b2e1c943a588d3111e161423d89bf137a2af40a385430c2527ce41986b31bae30642c289f2922b245445449f3915212ec48ac7691a4920ce73f897b1156390c83b8597291e544c73b45b79bd239f474085851156391483b859712b2544c73c45598256199c244808b015a15643ac8f9310651566095866721ca12e4244808b015a156448a86b30b2e16dc45487690dd2196430689db0a8516de09590e50912029c59380ad011616d42db8759157a276c0f08543145e3f5248ac0ad011627dc419c54325bd156673e8e7f13e6544c2a18e431cee18342cb87250ab1199e41987530cce39ec23d8e7f0bca1ae49bf88a90786222448a4ac9872a0f340958b2f0b2615ec45488ab1182222483b90f110d22f74564872b12b211045668be18d661d2c3a8870517bf1c1c1e1869520fa0acc5f04acd9c06544c6fe4ac98af6230443488ab21e241dc2c98bdf291e2fac25d90fd0b8614a40c385110a2e1c540a18acd15922fce339874297d73804a898dfa97bf39845ddd18b177645d25eed0e50972170c2948511179f1c5c96f4b2f8b2615ec41987530cce22ac83b8b2f0e5625642208dfe965f15ec45590f10b263a7c391916507860eec0d5918b1cc52c762208bf28cef1ccc13285eb0cea193a2acc6590d6e437a1e6c3cd1b3d155e1c28d0c8a871c5c2f885ef0a8614521e6c557082636bc33b83cd0ab21acc5e786b308262c723edc5f10bd650122acc4130fb5155e6d78677079a04ac2ab85590d662cbc5e7c8a91156222483b90f116a637645e0c59d293d2d4e3598441211a203c34982b307861c2c1de81ab21012d2e6a48cf4965f1acc58ec57f08f637642ce8dd90e4a1d2c46b8769180a0ccc3758659070a0e4c67a8a9513971cc42a387428ab337c4220857f1156393c878853c8aaf439424480fd164e12e458e86b30aae077c55e85590e4a39422abc55711521da44e586e8964f12a426d45598a2a1c5c4f0860d0cb2437a2abc55920be155c7da45598aaa15647dd4b1d9d26544c72786d30b763a2c2ce8ced12b2234c44785591f76077c55ec5170a2a1d0498747db9be211042bf87da8cef200c1e6c7530cee0f3248ad32b0d2919de095867729de1d4c48a8441072a37ca506c3951a3d24563a9839508f62f72445c6530c9e221e25984348cef104c333d0e508bf1bec30a412b825612b42d641c787862b12095c12b023210fca5390d90cee199c506811b08be12bc4f288871832071c61448878b264f746768c428ccf19dca5390d90256) (ReplayFast.packedGroup 6 0x1c8c6cb4aed97ea14e43a888d30fba22141788695047a17945d14a4795da291c467c8cf0775291e09780830cfa295c33986810cb2046c0d58a4693b73e4c2cb89da95db020c52b86730d0219f432c812f0236291c0d5898515d9291e58585831182216c5238583165a2fe25b3c33329321baa523c5831156220c460885b111e226c6328b2d1cf22ebc3598a4696172c2c447889b173a30545b38539066e1baa5cec8ab1106223c44d8c650a7238cc5a5c3330dd52c2e2bd83911739295e5858a57163b06ec58e4833803e00bc4194b1d8236351a585c0830d0204bc08d8ba514ae06ec0f0858f0b0619cc33e888f11a62c2c98b8d2b291e349a585c9850b06358c26f86132a0a100c7ae4a57825e046c041867d0d0219cc5d2858314ae06ac4c28aed07760f0c44788d316161c9ca81874c9617344c6958b0b1a4d2bb668c8d63005e00cc27a4a578b06230442d858311d32cb46d2468d89e6346400f8832825f1a3409780831b5e1d4c47489bc9273261468c8c590c2123a6041811b0cb21a0433985bb11d2223c46088ab1136234c42d888312722ae42c789591d162ee46198a47865a1baa49cc5bb12721bac1998c0516a6309249cce6d1be23a2c22087be91d3046c04186730b76361432c8c131572163c2c48c051be237bc199911512b11d1e3a980828d1b04bc4de8083025e1a343a38753111e226c46989850ce616ec1dd83c326c630cc49c8e8a8e8f1d4c61a8e8f066626f432c8673111e3a2444d86b70dd51a36041812f023636bc346874703c2163c3a983bf077626f415983c30ce616ec3a888d3110a1a542f28dac8e8f15f46e889bc8d1b36bc0418753025e046c6068e2506661acc34681e10b1e1c3e35989bd1b4e2bb2346c0830ea6046c4de86810ce623a41a786d31fd904be0dd81ab0106046c0978c13111e230445588d310b6220c6d7870f0d1a367c271908118ca37bc5cf867325c91a362ab88c110b6223c46984e3252242042b08b1d16961d1c3464981862e0ee2387ce131b9611045a987bf1c4a34e4710412f81061d4c6f18d731bf61c3c09786b30376223c469889b152602346a4898117ce2b9449cc3331bf104be0dd8a930ea637ec38788ab1106230442d88a31086223c44d81ab011a1acc6e484e3252210fc0978a010e6224e4572860d1063100c9f3883094031acc63283331bf217ac5008ae4825f196434087410dd61ba425c8481090e100c0ef81dd2346141c0d4812f148e0cb452b470f8376230442d81ab1cda138c38785608d1b1a34a304dfb837606ac73584e31182216ca8885609bf33e843754de39ae615f46e44dd18d020e445d54dc98376367a6d3c89b1132221483b874b0ea21c149974d73823636126b3c89b1132221483b92d9265a203a6b2c5850b0631fa6aec6b31ab7223c469874a8107020c08d8c510376351a6acc4ad08b9351e6a383be9aa3049c0f24ab983762ae42ba4d4b98ca0e7c6598b7b0e6609941be83c30a86458a676cc651bc920563ad8815081131969bf86b90bca4cba609cc651825314608d8ced101a020c68d8c7318a2230442d8c71165a20c40d58403130a184a68dc11b18d933b6041839519d9345e271907c99db046c676847b1b66345c68d8d479a32007c01982d1083a357268fc1e503d203e405b4d1b9182216c6794d179182216c1df8cf383562cb46d44ced9c3a389c71c88051ba93206271908098b3007c019841c9827304c2c2857b1b91304e6e5857f1c252f5e3838f5c973f17ac9a04b719ade16146c24b2d89c64e5a572c5f10bde304a549c021015a105c46f49d196e238da4dec60f130b17c468c49478b0615f473748e9981608f45ce857b173d233e98583be9067052c597480d98e6533c63645c7a92631f41c98a9283b729e4a6c40838236020c0f081bb0b5e113433884170aee13cc06d80d7081e00d41df88590eb219fc1dd86590e2a12c425a871721ce195c1c783c30b1e076c093880d0b8e199c64f9319195920361ca873587222e62338c4a7089a12020f0cae5296d076e08d838f010606ec0f281e90406076c20192f9296e15dc2c784df0e2a1c5c2d783bf1a320eec25884b521ce21641e186570cb21d6433f81e10b8e199c64f8bd71959199e46793b48b8f32fc661846f20f107861c78eb31ab6160c87f850083b7020c3ac81db296e120426485ae83b726f408c417f8116024406680d7273504ae2708f5c81071cd42d5811b0256152c3ac85c703b616ac08d8759010605fc09589470ce2199a0edc083082e103c22f8833077e06dc0ed814b03c2017c03081a68b8f05fc08d854b0b8e203402f8061019e23a40d28222901b1d6408d812b082e103c40645c78256103c20b8735271e20cc2d5811b0eb2020c0bf838f0a960efc4c28b2d0b8e07824c2c11b081e105c9c78833077e06dc2d5808311d207ac0f091eb02ce3dba39ac11b071e152c0bf87590b56020c37d867f0dfa121c63991a30a8640cc7848ff7051e2dca1c7c73513a20e3c6c7483390b220ca483c02504720b4406f47359b0a1cd46d9488d8af63872419cced18251cd62968d9282ff05fc39a8a788ccf30fc2d5811b0eb2020c0958417081e304c01784f50cce0d7239ac17f0b56046c3ac808302562614338c417081e203486186670e6a19c46094735811a03544b446718276103c015835c8ccf))) (q (ReplayFast.packedGroup 6 0x15ec04187ab0b7e395465286b31a22223c56288d3154516fe2bd9095231511be04187ab184e39c471f8cb106661acc3928d110e962b1446988db1b4e0f0c5d1888e87c7288c0d587530ce20f8c2378ab50b6e15ec84a857b23162cb483e8e0f09be33f22dbcab5185a32dc73e8e450486178c39283851a2a2b141e1916522ea2bb4469869b10de100c303446f88de334c48d8bf888df11bc2bd8593111e22ac46990f123162cb483e84df0e0e33f43a586b31c1911be1998a550b0616dc6d285bf0e4a1c9c6508e0508de296252ac88f11a6295498b8a5994b2390c68186b3158a2a8e1e1875094b31c948ba874b07861acc5628d1294ab22a43f088730666165c2a18e4304861acc1799357099624542e4c093080610fc241446f8d36234c121840310de4d5a1f1ca2303561d4c33883e319a611bc6108c2d14b2462c2bd820f0a664dca237ccd308de160c2bd8a55183230ac10785330e4a178c35985bf0e96234c46c886f110a21a434985c90dce4f8c3028047080d11be669846f12372fdc392918b10b6236498b91750e960f0c359870f958a2fa2237ccd314aa3064615820f0a661c9435994210b890f8e51181ab0ce21d4c237857b07c62adc1c98cb687c715ec1998b5b0e1e390c55186b30b7e083c3938d03158a0f0c3a8891b07c51c3e5ad83330af61c9438785bf8af61acc3a588d711b61da440886ed0b7e0f8c1e183c9158a3392237c88f1156234c878846f156a4c5c5d6918b20fa342c3838b0396062b125d6cab71c8a2ae6107853327812ad62c985971c8911be45590f1111e234c5ad931708de462c83e870722ca1d2c1e186b3158a3422237c88f11a62ad410793c10a6611ba55acaa315722ad25adccbf0726150a55cc7250d661d2a511ca230ce21d4c04187ab157230ec6138c3d19fe307255cc0830ce21d4c5118c8b0f56331c5ad8d07157234448b283c91a412d6e3a987ab0e622b141df811b07860f3c15990e7028643ec1a9838103d207940c8809305522d6c2bd839117592d6e8b28b5b0e4a395a688c7ab1a0e2ae4447916511a60f243a586b31a45341e39287271a0d33fe39286b30af6356a663cca51992331c6658baf8e4a3572511cc8b0ce21d4c5d788cf0e622b141df811b07860f3c15990e702861a6c2a390fb06a60e040f481e508061d0c0c880930cb20aa41788a2327c62e84436857b20ee45d460c4b3f84862cfa605c5831815334e2c991dc975f1d4c2a188cf0e622b1408d83c30d36151c5d784030e8619649f1886d20ee334c359875099fb050c676c5470a2532fe2c98597154532a635983332071322e68c83bf046e322c6b188ce991734640178715077e439c62888ce98cb178c34a4c5182ce0e025d7ccb529e215ec8b046718ce2225e0dd8ba50e2a13cc68c83bf003e439c68f890d0b5e233c06980b70702225c0f34b53a6ee3462338c1bb01062d4c27584f11a32007c2108baf0ce216ba5d7c1bb16a6346400f84eb09e61eb41dd83bf004a15d4226934a921b06ec4868574974b06ec1e692ca97471bb440885bf07c52e8686593e285e3090c3bd82f1173b1f8c43a4b67828202b40f44b5b86665282346c4eb0d192d4e0dd857725962c7622685ae95db160c2bd8e1a95cb160c2bd8e14959b160c2bd8d82958f160c2bd8c9295730e145d04a9387262b1a241c4b90905295e109810a906720cc68c4a4780ca474242bc8571a2d28060dd93a8937b31bc1218bf68e1f32d41c98ab489eb2a8c237c3931941046e68c83bf005e046a097c3fb0879046e01984f526f1020e041812f1a35020e23781bb025e046c4de8083197e2f6c3a98cc11572163c199870e93a3034c2d749bd88de06ec09780830ea626f432c867313a1276e21f910e88df11bc6284895887e100c240467d8e3a27cc9e0446f912a19f43398659025e046c4ed8cbf192a2f6c660846f17960ccc9d049db98da27462c18bd118f64e245b34895825e046c44a8a930ea605fc4e88cbf192a2f6c6608bcb1156223c441889b14012746097811b18da04bc6388583137a164c0d590951a2d24e68788560912b225449c4985841e4f0249cc12f18d52256097811b08ca304c6458cbf195e22ac83b90f111062d4c3a98cc090af215c421945c9063165ca47468d83761a323a3cd1f03c301440f4412f83c204bc0dd89bc825f0784a1c812e8e5721fc335412f8e8e20c40f0812f112a1caa474c6b31a911cae08d89390356304c4558883111e226c3958ced159a319473c8c290d663492395c8c110b6223c469872b0b262cb422089591b9d22563a3883103c204bc44a811b137a06ac4c288e91156220c1c28c651a2126162bd888f1182234c42d857b0b262cb44ac85391a9233f244ac83103c204bc04189bd0356117c549811b112a23a44558883130a27444ed8ae493a31cc43068d630806137c9f38f5c930b319470b48e98236160c6c1489588be15ec2c988c11f26216c572856109be358a418c1e1025e020c08d88e90e5e274444a888f11a6261465488310c29274604185eb25ca358a474c753137a06ac08d8895111e2304469885b11d227424c2ce1916b633fa0f0c1e1163a291a0f0ca57010604bc08d8a470376078446781bb0b1e261433e86730d02046c6b183bf0776137c2b482b30786184c2d78403094e121c0498aed0b063d748b2852b1617) (q (ReplayFast.packedGroup 6 0x1a661ca84f4838f071c5648c708d1b4f2445841c78d3213d40e38cb5158e4ae46a541c789ea06ec5d283bb0e2a1c5c1e781bb077e439c1598d19004a007c1dd83c30d1a202c2c18d65193632443d6859726aa071c22686af0d7215d48e98c989017223c454916311a622242c794f127ea4a4a34cc4f510161c3a2dfca7914e513d634c857b0aa608dc02184f5114622ac87885930b7e0acc41981ab17c241f412184df0e162c02419c88f11a60eec1e18ba90e9e308c3848b3e8fbb100c28b44f589ea32b234cc0430d3206ec6d44699846e010c1dd83bf15920f0c1598cb9185e39fc72391750486178c2cb872511a6459443787dd110a11ec9ab94a90d32100c049843f0911158e2b18cb88fbf0f5c19483250ca108de0418043046e3a1c7178583111e234c3ef8e7509ea39623efc1bb07760f0c8ba8e58846f010c6d98043046e1f7c61784f518451f7e02187df046e160c45590f119e6010c3ef82370b060efc159888f11a60eec1e191751c8e164c8b28709167e2e0211bc0430fbe160c44788d303760eec1e1823722ea398a11bc1bb077e346400f83bb0786010c3ef85831146210c11b890d1a3e163c09393191bbe10148b287070a0d08de021845f0d1a06ec1dd83bf0566346400f8025046e439c1e187ad1016241c2268577296e163c86284b1038e2b7435c94ff1cbd202e0dd88ce8fdf160c2c98b2d22fa44023efc0431c4e1f7c70e84f51c211f7e0218e27193e38e44eb89d903761f7c2c28dd50d1a20cc1dd83bf1a322d9c1e182b321ce08dc3d6934b089a15dca5b87150b1e431425881c70cae1ae471a47df982e38e444788ab181e0e1446988830cb234041df8d190ab20acc87382371c6a3194399917a8e5b0e5465d46ed872a325a331c6630dd91c3e1ca8c608ddb223c4558ad91136220c37582e518c919c61c689e9189d17264ab8c648aaf0c0ca29453d8486308a27fc1ab1aa1046e2028d7c8087010c041811b1b5511be9df88988237010c08d8dae880f178c270876110da1fbc9ab84ff06c90d6639284e50b3a4d3c3a7411b880e010c08d8359158a0f0c23787af182614f42bf8c051bb2090c392859d0e9e234c437935708061a6c1c98a948a7b101c0218d9e88df367c5d48d9286b3010c203811b06b2155c39688ab070a43c467a8d05088214f21acccaf18a6328c3d783c91751046e02184070ea6046c1ac8ac5078617242378c7317f6090c3388e4f0e4a16743a788d310de4d5c201869b07262afa338c24306661acc2db87510aaa1674338913a8d1b00bc5f545c98ea622ac454846f20ee21cc2e48ba91836090c9ab867188061a6c44b45c999461f7c660446f995e3094736867104860ccc35985b686b31d4c2f1846f17b6309460d8c3717ce1acc2728d4906b22352237c70f0666155c359846f048616dc6a48bc11a0916de2f188d311ae21bc3ee88850ed24d5c17986930b921bb2237cc531a92235c3b4838b0dd629a432c865b0a8e430465e411b880e178c08d8043184a303460d859d0d1a15f43928b028237010c20387530b6e1cc4562811b078606ac2378d9f0afa381c64a8e251016167412183330d66234c6d3886f0fba2154376935705e61724978446f918222ac42d90770ce2202c27192910ac216746518e4f048611ba405ce070fbe3892338ce3d0fbe39b22dbc7530b6e1c3c33888c11156216c83b88830aae23a40d5880a91d3046c1df872f056616ec63245578aae32ba44bc3931549202e948846f048623a462948058a9a1d0a396c38510151c3e68e838519811a365ed8c2517ce306c2be84e306b2228a338cbcb0afa155a2dbccfb1929159e05681ea880f2b240dd8043174a225c38b84f30d1a1d4c22f83bb077e34645b383c30566439c19087ad12d2241c22694b70b1e12d42588add0b76071a1f1c24116250d661ac872d11250d5e98e874e838f319489287508087020c33883e30086159c6d08593038e201461d888f10ca226c46983570ea63a621abc4bb291e170c8248adf1d29071e2c98df5111e22ac46990f1110616fc15981c70d661d4c6fb41c786ae1a52021c3e30086101c0e3880509ea246a0e3c57b0b26223c46993170ea6071a27ac57b115643c444788d31775071e6ee81c719f1101e02183e30ce224542c284070ea616da203c88f11a6101c536870f158a0f0c8ba84f492371d4c73049158ea637a2387ca771572340a203c7531569010e1f18407008516fe2c9857b07720efc1e181ab22ca1c1c83e44078af6164c2df8407183e1c948b283c307921c3a2dfc5930af60ccc203888f1156219446990f1262e523c2df84bb0b864bfc2948659122a090c84482b31236430472d491ba31625548ba4915a18233322dfcddb19ee071e0e39174808719c41f185bf0b0a160c4bd8c431bae300c2f186b304861c942cb83330e96234c46b886f0fba22143b4935705e61a4c02186ec8b7f16fc6698c19175e30aa2dfc88f11a616fc3598cb51c86165c1c28a588b7f223c46989151a9212ec52c85971bad120e25d934c880f15ec44788ab11a643c444185930bc61acc3a88bdf0e95010e021840688df10fc19987450fc60bcc049906b115221cc9ab868f0806120c48a43e3944606ac3a9867101060f8c3d5846f1ce6395c392918b10b6236498b874f038e348a237c3e30ce21d4c51181ab08de) (ReplayFast.packedGroup 6 0x1eba4abc67f1a22214c5d68cf9006a04fc593907312ae2e025d6c5ef08221832593cbad0696341a1cbc38d164d076e00c87350cfe076c0a18cd9184e0e5c1cc8d1110a6183c38b8b818286144c21c8cf9170234141588c61a17a07aa5c0c34b06862e02613c735183719fc95249cf86b6273a580cb01205e0f847e340198e6a19fc00c8ac6941b2834a864ac78c2a183c2f7841c8b7f0edc57241db83b616fa174c2e922c5255e63083971836433a0c0c38d12ad00663ab87350cfe257c02682b1055a0c641a5860f0bda439c02980510032006c021854b158e06948dc854b03920e3c0c08043078e34ec174c395078e316a04dcc9b184e026c3a482e881373d4404d8f089a27325c0c08c271a260ba67858f5501370ba404d4d13862a1d243478f5122963e225d6cd0503d62eb40688d069a2310644af4d0f8e260dfa685c5f11a13097411c4b818e021bdc5c04d07816e088c0f54d05816e4bec6634a558e3a2952681c6470e3134060cd82ae958f037c56381ea96e32dc42c185891ae933fe399865299373fbc64d8ff899f713ac277910c99f34e3c0a18c3e982741cc60980348a870e542a14bdf8e02121a5d6cac7227e2f7a4f0c9e1175a39ba67bcc1b006933d671a86b91c7133ce01a81b7077533c609d91d699cb0bf417f834105c132c60d58cb099bb050c9e74cd9882213b428a4cd58376079a60bc577011a00d25f3c08d011e0efa271cc17185e138c5f34ccd999a389c2c28dd4999b160c2c48df299973d047f382e71fc5331e9ff8702997f3cfc8098f4705d63f7a627c091189d32c615992d4995f3fdc7a882eb2065325e64b905899430f1c1d84c9b8e923fda64bd05d0e9240fa648c5ef081e18322aac1b90aa9322e18b82dc98c334bc22e4c57862e0c743534c53a0863e548078fb72266409a4bdce4712f6398a627c3f1006906067bd8fef1e9e3bec80c818105d222f2624c32105c130f634782be98771c5c2bb4a558e4a295261bc5ed0c2530b6192826e98570ca436e4c27a0561d248134c2188a2120226acebd00690366867803509aa03645ef4c1b89e606e460d8c1d9ab215da60dc5710ae611740dc90ce838f071c62b8e1c98330f1c6a14c13962604fc0db812503ca064c5974735961e1cd463e4c0d8702302e0908718981303441ea4c0598d20adc66a4bf98d561b2416c4beb8a6e2fd22dbc06301b216da5f4c57122192f9e6248c4517e22f8c61c8c170bca1c8c1ad8c0b0f6d2f8625384d497bf1b743814bc1864e09ba197c313065d2eee25a85ae97471d2c3a88723078e35a25bcc39516f1216642c8ba30e052eb62cb8e46974748fc1704b81806a037c25b85ab037215da5b3cd6b0d7235a25adc32305c21bc442c4b3f9f0a31b2596d037208e0f7c7eb4b13a0e600d409f8512901b0e544064b0f873e0e545b948578b26215a51dc0b1090d0ece1e38a3b07652c0e1e383c919b129de1ca8a7696030f6c1ee8fc295630f1c1d74aa5997e2ac42ce8aa495db150c6394ae595ca0f6c1f08fc895cb40c41ee8fc495bf017440f4add87920f1c66e4ac781a6088a562c21301bd06660f3819903d12afe11181e2957308b43e84ab7878e0ed2551c57f175116de03083d506f515562798572804f0b3ca5a85ed059e1a9c35584af0b6e116c1fe83f10c1a009c2aa45b7859e0e0a2aad1530771009e01382cf26860ee41e791fb26aa1bd405282fa89eb4b2ca5b84f108b9117e021875708be355422f85551b89117e22f85b709ea2a7e1ca8bd08b6f16dc2aa8c0089eb13d433ec39518f516de2db85551b8d16de22f83330aaa19f463e82430d6636742db8bc089eb0e5427a8c70952b1d546004a538eaa363a27ec535153d13d619986b309ea13f4a74444b8bba121c8b3844b218d2946528852d0a76294a528cc090a6a294253cc395192127f64fe8d8a94ef0e146784a5b982e308c2978a5a94e70974a0941db8e6e0e840ed4a6d837615da534c7150a21296612e82aa8a1b143446f4a558e46397a511c0d107ad27a61f7843893af178c349497b8882377a4b6c4e3161d25a62be85891bcd255e1ca8c4c92ab0f6c48a4939872a327248dce1b0afe374a48ac6b326a24ed2486c4051afd241e1968fe8912f24e4455480b8e4a1a643a5467d985e391c74083330e4a1acc65c82430b6e1d341e183b905664bf4632445f83760eec1df832108bd15563aa804289fb1acc6d385551acd131e06985b088e30f248b083b488bf117c02181bb1a3243ac01280df089a169ca5b4339867215f42bf8dd4867338742c48dea838f138c2728e108107133426380de8087071c04180431b5508de44784708087010c0e38083046e13f419c8ac9072a332a19cc583038e020c19c8ae51c1206ec5d2871d0b2e0eec1df84df0e2a0f0c873874f11aa2134293814f070113f602181c701060e5427e8531194913f665285970cf908de02181c7010608da19cc4fd0a62382211bc39512d9010e0e38043010608dc5648e750672164c44b8e58838f202c0e348e98e2e13b444548cf87262b0244cc5f52901071e02181c71b65225e27288c11752216c1e18b5f0ac1202e1ca880a90674d0c53780349017071c63947dd881a145234cc84f0a4d198e09387dc838f1a640e344f58d66198a0e3c1c70086343a0e3c1c70af613d43d6c5930cf9071e27a8395038d)))) (q (q (ReplayFast.packedGroup 6 0x3a2e167946b1d070bf407d80b49863195c86486a4976f0a940cf4b7d844e09f412b42b596fa32ec11f8bda847b0ad4618823d176d3a0689586029cfb45440374e7b88fe4a1273cc5e1273d39de0f58049035139d60b2802f04e939ce07d81ea9ce317cc3534e6f868a0bfa735c0a505fd20b6195882c973b0adc9d58b9d20d50ff61fe856908c5397e27585131cab4c542bb4e4d803e480a722c4130a21138e25a84e29c7f1154a5b4e3d896a12b493b4009a012402c80180091e8900e601c8d2090bb13ac0de885c8d33138439291750b2e14ac34c4e398a8a145a07bc3e9088a501c2044049809203da71ac0530a2138ce35986949c63196c35b872321bd38be04783230f592b2e0e881cb1e6114be72f8acb0a5e38d2715c25922ae10b2714c4510801388e38a837c9c37127ca5d4e1986460b82407c8a9111245844074e17894a10ea70ac2650555384e2c5888e9c1b3834803861b20193836310861d20a5381e7038f169c131b6490986da915b127c4564e079eb607347b24e059e3e3c5c790849f044e22b61f388ac936b1a3c4da4ddd807637726fec29d00e137ee01d806a9bf300b420f4df5a6f20b626f9c3b724c537c6780855b1dfd379e25693fc9bc718e413743f587ea107a6eec28f00d1376e5d78dc69bb30074018841e9baf3c747878f111e2e41b478c4dd58206136c8d184d31ba7128c2444dd1a3c6372e00e91708ce717ac339860e9b9308cc18f826c9b4f04046d2c31906a935d608f81668097012c86b4d7381fe088a6b4c61d281e1f344408668849b1884126842a9acf4a342158d51801e00544664a35841e082c51a4d4b863a46bc8574d49a8d2184a692c5eb1a49351e24784c09a5f161c9e04a5ba5421c1451343ff8e2e15cc2bb83ff1ab129465288a5a913b1ba444e86029a5b2274a744d2b8be6193a694c3c3049e0df2693c87b11ad349633a860e9a4711642b84b27876a457ca64482d91122c9a3bbd4f90d250b06182949c820f02340839146813f03d48e640098d1e0c2424d846900120b9c0038005088a0afc3eb882c801311a4173868f061203d424d8009013e1ddc3e78813058206b42234d2180ae469a68fc08f01160bdc48c4d1d88ce51ba68dc36f24b1345e24e922e9a2b124428e922e95d7040c02f8aea9a270fdc86c93490be610f2683c08f063e037a682c49707d610a267bc11f28ad33d60fe91fe97c3040c2e68be099b31a847e54c9b81da01b2087c10f09d2149a64bc49f044e22b2629c5852959310e0d6918a8227044c087850287630d6c1d84c278d161b5a60bc58b0a112e06389838096b700ec9b69226964f319415982f8963b2104a124af186464de4a0848778e4621da56ec49123bd28361b7919293c702c4244415180b205424d2c51d2911093614a824c933b016489e4989863a499a4bec059287524be1b59486915b189c3cb940c90af05cc8ef863b115a004c0019274903f170c98d874e8fdf15fc45147db80a610723d6c10722dd19c62a2851289c70c749b044d58416161c2e2409b80a2014c0f140198e6a006404d83998162353a04dc7570135077604580910911062e04680910aed03661ea837e8137171c00c87350cfe026c2098af0813703641cc87350032076c33f88530136183438b85ef03ba062c01a90cf07a716bc80241dd8e6a19fc04d860d0bde1c5c06c8853184e00640ed88df011600d409d838f09aa04ec39a867f0c1a17bc46f811f03ba152c0d1409b8e6a00640ed867f10a6103c49787170136062c6278c16831715540dc8b1d0aed026e49785eb0e26006420780d90e6a19fc4298c2705be05b40ed827703920f4c01480d501ae1f6c1ea86dd0a960e3c271837f01ae16b4048808b011a05b40e48c970ce2062c0c6809b1df6410c80c903b1e9e3f1c822805701c64f0c0f98499061e207a338cc9b02da07240f181911a25138e06b85ad01aa023416f93a704ea314c9e1897d126a26244f189c9277627721e9c92f0e2e0064207840301b21cd433f8853184e0b7c1ae813b071e0f4c26ac12502c6152c3d643d38e26047c4ce81ab0bd60f4c33884e315ba135442b89e11776152c82144d599ea13547488d2d0fde39fa42bd01b1efa3fc4387c363180919c63388a0d10ae1c3a4d1c163070126761c0837f12af09841ea492f8e6a216633f860e8f5b16ac1e987ad13c22b7482147ad8ce228342c187ad0e1d135635c892f070a34a21cbc7150249076e20b895e81b3006439a867f10a6010c2f6860d082e103c5f380d908aa52dc53684f309a903662e3804300321cd433f85ed0c1a2f9c209885301b2017c0308063019e0abc925854b25ae069421f899d134a26e44d18acd024e4b1206cc40f082e33cc01a813b036e0efc0f480a708fa4d2c36392d680331cd433f885300320d1c6b68d390c2a183c17f808f0e2617bc2f68051014a1d5c92b80d90046304c5ad885880331d5c39a867f00322eb46888853184e010c1cc81db11ea33da0edc7350cfe006461388531a222eb40ed85eb072d23de47b839312dd16de1d0839511d50e5e021839919f241cc01a8b13027e14a468f811f0aa2010c2db8203072e150e399826511150e5e38c871b072e11ec4f08add22c90e5e5068543072e4f022dbc1eb033e03de07b80b6873316dc1cc41db8e6a0064613804303b616dc4ab47af9886) (q (ReplayFast.packedGroup 6 0x254a020c009012a01020e7c35505f503a69d78f58812f3ce47cc81cf1ec502563cb80d701aa0334048808b011e02343aa8753246e0eec2d783550d5215d417d829f019a03541aa891f123225c4495404180120a7c49640098082248c1de8041130e025448487550576035c06a8e970dae05fc01580d504de035c06684d90012249c50e8a03138a0cdc25d8ef6801300244c78ee68083261c1de80951d2e035c048808d128a1d4c3aa85af0aea2f9c0bf896f1d2e025c04680910aea05fc49b80d7019a136406a83d50dae09dc045808f0aba0b9c49f84690c360c5480f90151e92407437080e900823f82234c09101160204047808d202e3e9c7a590212046409418381f701ce017424b86e708d246a2173c08d012215d474b8ecf12661c8c35b82e68abb19642ef860e85cf022c046893b0aba3cdc1738fa89277262c15b89f48abb03541ea80910aba264c4c68593195115761d583ad0aba410249bc941128624ec4fb89368013023c4cc80911c1a022c046861d0c3600247d249999332187430d8ffe928b02544c38097128a3a5c51283bd143e035c06a8be7132e0adc36e899701aa023c1ea86b9078e406a4ccd0210c4240024c7c6211e05261e4dd892981aa0334045808f0ea63baa491c753088124160e78f3a877b0ef404a80d5019a19642f5949719fe09944828355012a0ef432c94970bd633fc37b8905920a0994045808f12460bec74b808f0ea62f9c512892d132e251415b829b1dd1248e74b80d701aa1b62220c4411259241613282ba877b0ef4045808f05fa2412484d3cd1451241606a80cd06a61d4c9c943bd920a025448483bd124624a249fc08b011e32fa491ce9701ae0354048808b011e00ac04687550ea60bec2d786d90aea279413a83c7124625c449d893f2a0e24da491c08f1d9e28744918a2092e30f1c0478333264e40c4503859313e924a61de938d12e124264c38909071224b2484ce97144a261c06a808f0056023404b8945121209d469c8a2907760ccc4cb83c5056e404a484c6590555025e045808f05ed025604a8929012e26ea482c0d507ad025e3a980968fbf3c543008f1e812f033400d809700f511de048808d0e2a15da04bc091011a11dc38a87df0aee025a3efc47701221c540468579278e1cbc3aa817f0da6263a23bc0d701aa0244047808d0eaa48dc35485af02fe15d44c7801b011a035432c83d70776035c3aa80910b5e15d45a8817f011e48dc35480cd01161f7c1509137217a066c0cc89991366243c484891308ee24124d9c0d507ae022c0468f3316064f0c57248ed870a0e4c4764929812a26ec15d87530e62035c06a8091011e023432c8755246e16bc3548575125205fc4c7c96f131e270c32d89c6931f02444c78a0b1442333c4fc498f8cb627fc508847713dd25be50e8a03143227c423b89c4925309943ef49238d72406a3cbc0d517ce0f52220c39112dd0aee0669248812b02544d98be7012a37c430d82bb0cb626ec3a980d507aa035c36d8995078e3bf215dc0d701aa285c4c783d5078e3bf43a986da85730eac0a8c3c912e10446048808f0d55025606a808f011a044404a873328f5025615d844102a2044430b8df101aa0244047808d0cb21e5c3ef82b90c9a17cca3d836704ca24a404a8f070a46279c491866513bd02560458081011a30ec3478eb11e1a02547694c3b811e02347768ecc925324a4508866514410ae63cb82b88fbf035c06a926c8f2f1d4c4dd42bb812202342ba82bb01ae16ba15dc091011a19642bb87150e2e19343ab82b981ae0354048808f246d054630b8df10122022c016801b02a20aec7538ec30882154c47a82b908423b0215cc3eb092e11ac15c42bb8222196415d4441812e26ea15dc0d7012200a4046816b0b620dcc61d8cfe82a30444048808f011a19640a88ecd1dde3afc778855b0f2d054608880910116023432c81510f2e0aec7568ea90ab63aba15dc659022237c4048808d05763b44783849d03f21f7c30b80d701aa0244040865906ce1ccc1b986511c123b8c144830b1196039c0748f051de90aee32c81110f2e035c06a8029057611040b5873306e6194467f8e090be61d4c51247978fbe035c06a8091011a1ccc1b9865119fe382438b85790ea627ea15dcdf107d6125c088861705720fac24b8617005202340b58797057524f630b842a85770d9c1b987d91d96156c77241518c2e37c4048808d1d763b1c761855b093a0fac0a882b9888620ac8ac842a82a30244761808b1d4e00b400d846508d6107c7604111937624f4779409781ae1d542d6409583ea04441f584970a46156c93d88bf2382207441087a1105218ec9fd81b30886056c15c82bb012a025c0a84ef381ae0354048808f005619643a992370ca209b406a80cd0116023c1588eeb85fa0d4a49ec72f01ae03540668091011e02341e091790eaa1d4c91a92370b5e0d5449e8eeb1de21d247794efb917e471c9fd4eed822249ec778493d8116023c17b8ecf1dda1994508893d056e263a776c9291a3e0adc48f4ecf9286288415b89949be326ec0468ecf011e3bb40488eff01ae03543aa8753246e16bc2ba8f030d5237c434789f49d7b09941a3867905553ae6209944925bd3ace01884f1037f06fc2bb4b5596aa4f8a5a7cb330b062d3a74cc44d0b4e15c274bc08f0122479274ac4190c25) (ReplayFast.packedGroup 6 0x11224f3c3e11e36279c7888085119a27b61138f1493cf0c6c4ef8f19076e0f524efc087288127769478f10939b021c0448f191e46128c9a549c984f23c524e3c0f506260a0c70d456f81e207cc2b749c5894e017c081934b0652431404880091e561bcc91b49c3892e12447918f2501222baa2b5c56b1e32445c3e688090d861a2c3478f23138315b486c456b8962017c190934b076e03fc2b58f1303de3c3c937933306ee24ac6fa42af8172187414291170f9a20244e0868b0d1e3c8c15790d89383485c4d9c49f092a126c7908f251e460fdc84d483b874237f22b7c6e30c3a0a14182856f010e02140068f191e22435412a83b706420b8c3e682dd10121a2c361456f860a016c466878722360894116886105c63c64361933121d21a2c68c42af850a0abc25c856f25163c4c0f681f3107515be255806526963c6411690d505ca3c52157c6e30c3a031c1828f25040a3c8403284ab07ee15bc4d98f1d055e4d2c78c91170f9a20f4404809f137f1b0c232868b08b926ce0ff81f710773ca42b68f108adf0fdc25586e3215a118c232868b0982485c430883a855f3c941028f210d5e0cac32c87030dc618740638305049e15bc78881ed03ea07e47898f0f1e5215a498382af02d20d9c9a082590be61f341ff883d08ca027a157c0ff0326086415790c11e4e4bd483a8bcc8adf1874063856d0ade3ca40fe8f0f023e26cc9b28f19222e1f3441e859b8b3613124d9d2cb181126667928617060a264c8de8491132b432479049938002003492e49918c2e12c403286490c6e3c5c7958305050a0024480927d01be3c9407f8ea5131a263e8648f22931b022424791bc931728347874901865222461ed8f1c906f3c3c0bd91b2904f3c440f58cf6842f11944138f1d03ee07ec7888f0f19ee085ca364827895a02e4062921d18560f5436f868b0d420e942608f1924be20da3f4c491120222444139159106a10ac04f83e5002a0f9c23287e91e3d240618486e501ea1244361868b131610ac8ac8839098a16cca36890093170f94863856d12033c440fb81f51e3a3c3c192837307ad1fa6256809106121b942488de71ab215b43458f1103ee07b40fa8f151e3a3c4c78787e91e2e189c13c86c3245609523f4c0610dca03d4192837301be03fc75282990c4a47a46e48f188797003c18486e501ea124402e8789235220f41e584c48fcb0a3c78a43cb8b0a0fac1f38900840b0a6c30d83090dca03d4248805d040a10ac411915910fe218441c86690cda49ac04f84c50b0a223c45588d311064a6c8ad83cb0b36441a102c6e5061203d430d849100ba003c102842f1046456443f883922b619b404f84c50796166c2c29162840b003c372830901ea124402e82051072456c04f84c50b0a166439283cb22c9081600a800f0dca0c2407a87e5067a0b8c30d849100ba1f1c43e82550cda3c5c78a82e51e32439c345926b1012209c3c48835013e13142c282050b3214c49e047e58c360c2437280f509221fa43f287ed22b2209c41e9339085e49ac04f84c507ca0fac2cb868b08ca3c8c6ac8f28930f208c3b99339000e01b24c1cf1b0c4b0c2407a82771c363c5c37284911e2a00ec036876b0ee61dd441387eb107a0cf404f84c505c60b941ed85851e323c74119933121ce3c4434580850d863484312859b22c925fe13b82a51e2e25c664b8f1492cf0f8478d4949894e25162e685ae928709ec78a47e7845a1f9c790828128191f9e11683131e2a09e41728255223e185c1b393071e461a3c3f38f25214200c48f1894187c23c4a3f3c6e50fcd24fe3a48f1c92773c543ef8d68926f002437086e31e4a3c6c18d88ae9267189c1f3849f086124b63a48f288c6b125407782990dca4934038462f8c6a18ba495c0a503d524a628990f72629249e2e085b91f7d248e66283931585247e48f83930742323a3f3c0f50fcd247e54b839514c111b69a98f8088d7119c7c1846b1e49119e23684671e4524661838d20921303bc8c8853691ff0f9c99c48f183de14740af48ed8922170426248eb804210f2397c04f0299157623385370d1e20dc41484448a93014c0a6453788ce351a281c04d00f513669c282fc89071b146954477802610a2234c69f28f50f4e3928b0a877b0e5448e4337872a254a15cc585090506660cc852d0a6e27720ccc9c90a6227320a8c09902660762071c4e10a5a140a04ac5eb1f41002600489528103104c0ee4041808227042bd89be808315fc2c289ec80130e54004403981ae0f4a004c00901ae00b421a4009801201044dd80390cb24e9c03380810e5e066419b408181aa00e41eb8be7012a00ac04682750102038c1e3815081c73eac3108fa281030ef44b34039812a035c06a8091011e023439887530f2e2f9c8bc8755246e16bc3548575010200e44c88a19078e4e62040c08d13f226545058593078e3eba01cc2770122022c040808f011a1adc7d38fb11f663cdc7da830d0796125c0718038812b254c06a8659012a2f9c1ea806705721cc417387550332151c0c9938b031e24a44d388ff1ece268215cc0d50cb22f9c1ea80d70122023c01593a703321cbc9e3847704ea1b742d883bd1332383415c8385207a156c4bf43bd870a260a0ccc0cd011600a400d808d0e8615242a3819904423ad219bc8ed11d60e2c4a442e78e621d0a04ac8f10726))) (q (ReplayFast.packedGroup 6 0x3c7c07983eb00ba123c0448a97085620748ac88291072456c222853706021a2c36f86b51e5a12d436c4a97897210fc929848526a60404153861700f62e1c78a801f04f6519c78b4a49a4a64d4c079848f0b7a12fc41c91591a0a148c28c8f0f1e4e0654a0e49f986020c0c18283091e323c5c7968233054a378a13cc279044e0c1407a84b5095e3ca479189f9128128a678781951e4d27e6044849100ba27e44119159224e456c12981fd03f20d9c78792711e2127e61f589f9144310ac3108f2a9233017478d80f5051e00ec036876b226a246478b8305044e271c1298f2d06ce12d42578f291e464d9c0fe81f91e1e4ccc78849199e3603d4147803b00da1dd441e87730fd61dac40d848d1442185c5128f2d096a12bc7948f230112341429185191e1e3c9c0c98e751aea0dcc7888f1d03ee2462512cf1b051e03d418489830dca4e1419e82e51e31288624680f5235a3c8c2578f2d0dca0f2e1e584c4943f0a5c50cc03b250528460b58f0e940f034c0198434940701ec4e1c0ff020223c64b38f12826f0a3409b4477893a270c794413788ee3c5c0be88f1026e0324181830706123c6478e8f2d1a0a10bc79186170d4212bc61548f180c62084412863b0eea4fe4478815d02be3c447898003017207ec0fe808d00d23c747948ea5064a03fc3128aeb218a3cac3088f24826f11dc78b817d026e3a940768ddd0ed61e4c0ae815f0026031c214413782fa04dc24880f50852003c8a28f130c4a150479541379e4a04dc24f849d1e5a3ca419389c2826f14a49178f1f009a34142148f2307ca04da23bc17d060a0dbc1138ec529161f243e6863b104a11dc0ae478f8c4a3c5c07f94cb0a063c9c78f830505023c541b7817d044e3b14a4587cd104a48ba312c32b08ce3cb41938639054a4e1413794cb1e32007c78a82f71e4e45c41728f0f051a14745b444678d5e18943c78f0f14223c6c503816d14323c5c15286250d5e1e3c7878a111e36281c0b68a191e2e127c07f85031e3e48bc41091590c7620e4233836706da3c741928a0288cf017c0ae815f268e07ec0fe808d1e3a3ca41928aeb01be3c942568467013d2866184849f1392189c1b782590f921f3431d8825287e0572508c625093e494c78f922f1042208c8ac863b224e20e4508816d14323c5c189862706de096c008815c9433494c78f82a701fe28641b38696943303fc9fc815f1e2202e40fe808d236e3ca425684a71b4e3c8c79286df0a6d28461539472940f03fca318f1f0c4a3c545038f17054a01fa503c2791266189c4119127281d1e3e796862501fe0644a318f1f0f1e3c9484f8f1500fe007415382a523c63c6c78b8f7706ce24cc8ab8ec48f1f06443c7941d1e3525fe78b89431c091e3e796849f0c4a03fc0c894631e3e0f9c2149159107212e44bf86e501ea027c79384c508d616cc2dc821d1e5251b40f4462581fe1e3c78781910c4a518c1f38f1e8f1f1474291878f1e4e3ca40ce941d094e3c6c4bf8f248c4b03fc0c88167003a427c03b8f250c4a0a9c78d49f987d6125c682842b02d23cb43138f17054a532c793851d1e1e18060c88dcb02cd05a6300878f02d23c3a3c7c51d0a463c9c794819d23da17442d492ef0a9905a607f819102ce35d40b493ed003a3c441b3831d06520c8c193909f00ee3c6c78e8f191e2e3c9413b80f5045a44a2300c4b51e5214642918f271e1e06740b3801d21790e6e1f384910012184412686011e3603d4373839b0c423c5c193878f095e3c8c29b92bf1a391e3e07f805f01bd1cae077806c873727e4215424d8c22150479391ed1e3e0f9c0ce865901fe124478a87df008e0a541268f17054201dc00f8bc10c2e51142158b7f1492208c1cd872a8c23150479391ed1e3e0f9c79686e10f1e3c522a0c05f0a823c7c1f38a071e363c543088f2d0dc21e3e14a89fe8c231f7c78a8f1f07ce1964004849109c63ca428c8429103a205c68e946f1e4611949fb86111b29150600480ff00be01343c7800f002a0fac7918a110a8212bc50c86211e2e287619380de943303fc02f8491085e147428c8f0f1e5206448b88d7527da138c86282771e220c9c78d8f1d03ee3c5c07a94149423013429486590922109479682050c363c6c39c8a11085e1474787819102d245c40b382e70542048428986510a5d2846370861b14211e3e3c78f2d0c364ce43708a11904621fc9328a0b852a3c523c7c0ff0922150421584290c42147428c8f171e1e3ca41938191096a4fb22a0c00901fe017c41191270a821e3c5058f1a8f1f03fc02f831d01bd15068ac88391046449c410885101fe124406e84b51e5214642dc8a0d1e361ce42a0816d00ee3c5413b82a11e2e188449782270f1e3c741b383d6941b03d437384c4940f081479686e701ea281c25a84af1e523c8c28c853721623412503c2051e5a002407f805f140e208c8938a0b81be0c0419183271e323c5c1168621050a0952503c3e701fe124468a842b1e1e18840c893ed064e3c5a4bfd1ed1e3e0f9c1028f2b0c4a532a3f4cf2723da3c7a312c97f0c4a3a922ccc2e504f20cf21e5c49f114246b421783cb1e4616643f48f289407506c03d49ff8c361f7c99c89f98d7e19a234bc2a10d2e01ea4fbc29f00dd27d61f588c51056456499c43fd859e046425683fc93e305d489c49ef80b61e24466882f002a) (q (ReplayFast.packedGroup 6 0x3c842338f2c8a370c9400f826f009a3c5432c87df052a51145c840f580be03fc004832501be129479284b31e5a1b842558f2309623ca424686590a363c6c381829b01ea19bc79391ed090a4d4c6be466f8e7216e4262883910fa19bc932861713d21f7a28dc05f01fe002419280df09563c8c2588f29096612941508da70daa43bc0ce81910eae1d4c26c8f271e1e121c11083d524ee1ce428d81e9076e52d44bd44c389861652760c6e124c935ce0ce85d91ae53afe21e83ef1e3d05f628e817d02bd3aee7628f149d630a9c5b4c3db1e35165607f8f1500be4d2c78c8595054e3c6c17b82e516d23c842338f2d065211dc06f816912692da602f80ff26963c6478a8595054e3c6c185822704ee093c75882530f8a457499d8ebb1e5a1a3c4c7459580be03fc9a58f191e2a01ec00d94cd04f63c6c17b82e516c9130e2618f17054a18f499b44c389563c8c2528f250962123402f80ff1d763cb42618f1b24a60a9c4a18b6889870c4c78a8227049e016c79180891e523c9414080f50dca3afc78f93531d62094c3e287cd0f8e20a441e915b28fa16542614ebf9e2a089c12780ff28c606447588f0f04a6449c9d84ebb865251e4259802d01bd3ad600486210c3a3c848f78f2c9d630d9c07f8f1706de3abe78791e30322488a756c3df1e253aa61d581b49d4f07ec02c83711c5e456c8b587c70022096a717c00b001a508a2ccc6e501ea0c0419283211e2e3c644e48f15222e434c2cc4e0d86020c6418d8f171e3a08b41b88e0984b61e649fc4a9b8dca2a6a197c49b065d302e0f781f10fdb3c3c323c3731e3908a604386491e42017431c8f2b01c2034c06880cd04523a9408180ff0a7e3c947898f1b09221b9c18182e50522446c19e87ed107a2a5c4768f26845308a43248f210c723cac30b80e101a600ec14b806d25061dac3b687731e461f3c32387bd0fd63c6c18182e52676092c19e868b0fbe1b9c1f88f2508f21172323c1091e4a191c24884951e4219247964647820a3c4c0848f2501c21e4c40d8617010e382479088a100263834062830d061e3c7479686410c8e302c787817302b20d9c8a94c0b86e6302c0b54e0d80ae23244358f0f03da07c47888f1d06e64cca704c1091e4a034c01d872b0c2e1dac3b9913510fe37c478b86490c7a3cb479582970dc219a490287de9be308a4185827d04a9379e896806c9ad304247928de301c2040475281051e2635a478b808701a603446f88f211bce09bc13a827711920c3478e812f86ea04ba6f8c1051e260404752817303de021c02b81091e4a038406988570a4637ec794876b0eea1dbc435883d08760c3c78e8f2d243a1b7c8da85ae9bcf00cc069843c9bc7123c2488dcb9e464c1c7904d6983de0c2c7a64d47895e128c7968f250c363cac15182a513063a92695c523142134760fe81f903e63c3c7888f1324e224647524d1590361e4c68a836706e63c3c0bc815e9a2b41fc8388f210c2e10ba67bc36706e64fe47874ccf8d4215dc2d84ca99e9a3c5a5bfc68b05c12da62429353170d2cd6009801502b61e6412a4add9042208c31d912702b6004412a49f184ee01ec78a802110a209ec78b48518c7a4cdc21e46c18c2e188436d86f51e5514fe02f810101bd0fb61b3837313e23c3a117cf2907da146479381931e2607cc28f8521226a09ac1b3816d00ae03841ee8f1d06e63c5c14380710ee21dd43dc883d045e21ac0068252845f07cc07080d3019e0c1461d83131e4a16f44638211097e163444788ab113608bc375862104ad0fb6794826b07da3ca440d816d01c2034c06882191e2607cc2178adf0c2e1b0479687570db50fb6135881b07da3c4c29f8f250212259a29fc5bd1b250fb60b682032516084c10c81931e4e16e428c8b3515ba48bc214885107da4f4429f4a1d82123c940828f1301c2034c78f9353231a1dac3ba8813107a51f425f85530b6616f42d48f28928b0a7c215915100e110ee043830d22b509ae030816d06ce12345e68ea5128a2dfc1358f21092e127c5b48f231e5a3c5c0488a1c84d7123421d8061179a25140d48cc51e4a3a9405e816d06ce333c796849b09423c8c7948091195249f41358f16999f185c71786491e323c5c3ec828723e9331605e80c70922123c24984951e423c8c7948f2d01224c1c27189911e3525165e68ea5017a0324246816d06ce25147928491091e12547908f231e5a48149838f1f0c2e19248c68f170ed60a1c89a8258928b123465f8f21093a25147944cbf9c2e10d439983fa995332a4794899500ce123425c816d06ce32fc4a281a8997f01849458b68995312744ca4c3b860a0c2c78d91c31e312f360c88bcd1e4a2d4478e837718763c8424f847706523cb261dc3fb21352dfe5bf81a902063c945e6c491091e263c7904b7f817a031c94581050922123c24984951e363c847918f291e5a26449834b69817a03242468497093e3c8c796809101be0c8c18e8f191e3608b414191f504a52d461ee8f129617064c0b34b0388564ce430b86211e5a3c5c1508bc1003e01da561c19d0ba235ca54bc1ef03da3c3c78881951ae914de29b896694933c9c0ca81668a6f03cc1f5848f00be0404929935314923ca4a0e853703e207bc0f68f1d1e1e3c440ca808d1e4e43149198f2d10724564215862726661ad61b98f168a6f2924794925326a6) (ReplayFast.packedGroup 6 0x3a9443e8dc904ee286478a487d86e63c3c0bc89448fd308cc3c2478f860e0c543c747b986060c3c3c7cf1b1e5a042425491b68f0b0404150831904de01ec795804d288a01343ef8f1505420a545c846bf81ea3c4c30fc3730c330f7478e43a985263c52115c10524850846248803b0e561dd441e876b103603bc1088f2d0dc2186c262927f235a3c8c25685971e510846248803b0e561dd441e876b10261e7c40d8319095e12d47918f2907d646b468285190a46147c30b861f0c323c9c7878211118e3c4c0c983a88423185c069803b0e561dc43dc876d0f7a1dac409879f01de0c6436f865b075205b40c98f1303e616f4108940b0b1a0d4c84982e30456092a1d4c1671cea35d408683731e224fec78e81f70ab60ea40d991c50885189613b8327054a0a8c31c8ea51e363c543128f210d7e24644a046bf864e1b6a312c03b0c7212e425990a90c4a3c7c345872b0ed61f3c409933b1e323e74791846b091e0fa4222466f8dc21b9479582a31e35189619384b30dad184678f83e713fd180615082a51e360814795415f82fa3c74248815f1e2e0c9430b89c30c023cb430d8f2b054a4cd2300c6170922057c78b85d38a823c6c1508bc1003e280a2a0c0f51281057e07a8f1300be057c31386211e5a3cac29b8f230a8204044b34541895e024419480de82bf089c07a8f1301e605d40f7805f04ae1f2431d815f02b2279c1f08523268e0c4c78d8f29011a3cb408090c4832316540be8f1d01ea3c4c0ba81ef0a823c5c2e987c90c76057c29181908ba7089ca068ec504ae3cb4180830509521b0478d454181ea3c4c0ba85410542259a2a0c325020603d478981ef0576429403d8aeb1e3e007c79483e704de148c30b85408b2b05f478e80f51e2605d40f78277052a09ec14682bb1e563c5c78d9253064a040434b807b1e3e11dc1b3801f07ce09bc30b851b1e4a2bac79485230a8351440af451ba4a63c7c1f38367064a11dc08080f51e260aec0ba81ef00be14dc791842b104218ec0af85231b4e0d3479484ad2375119e1b6822704f60c44129839b8f921f1c31d915b049b002c0ac419192923ca20bec0f516a105a61528319233503d60b48f2b049a03d478e84671e42146c78a839b1e4a16540c887df02fa3c9c85d801d0c2a478c674840b86da3c3a0bec24d1e2a064478f84671e42165428d81691e560e6c79280f51e3a002407f805f1d5e0db40be4191849a15041508f1b1e2a119c79080f51e3a47b42058f2703223c3c1b681378a3a04da2cac4671e42146c0b48f2b049a150478a839b1e4a002402f826124fa3ca42ca91ed1e4e0b9c39c85191b391656126854104c2119c790851b02d23cac78a839b1e4a0a8478d800900be3c7c1f3866e8a83146c12680f51e3a15046e88f0f06da2e122a0c1691e56146ca658f270e72119c79085411e4a429478f824d01ea3c74004805f06ce3c543ef817d1e1e45c41bc801f0e862f0ca228bc1178e186c796417d83f614740be81370f3a3c6c41283191a2e49f4794451b82d2282c7954467849a03d478e81691e56002407f84671e5212c48db8b688987174c2d74467849a03d478e8467085b1d24796424d849a35cc793424d82d23cac12684c31e4a12a4004805f0f5a0c742168f1a898709340b48f2b001203fc02f85411e4212cc06f824d06520c745b48f1c88cf12cc0b48f2b001210b478d8289863a14fa126c1691e560a248f68f2708161ce478b81911e1e0dbc126816d1e5a187413b8f15044e503c3e68881134a19b479086e107de426c792440b809a1e12144cf2d051205a47958f17049a09dc49d42899e3e05a47958f170c3a093413b80ff0dbe1b843718f251e363c543ef940f0f9a209444082891e4e067456185d71e52429c2508f2107ce2c0a144c7390cd5093678b80ff049a3cb403f81691e561874189819d03223c9c78782890e720dbc12c87cd1102102c8528ec11e49102e30e87df0cd5093678b824d1e36102c79084b3085b05a4795800901fe017c48080de881705a4795828529963c9c18285410c423c948528f1f08160644787851d06de38aa205c1691e560a14a658f270a823c948528f1f07ce188418280ff00ee00dc78a87df044e102a126c1691e56002418e80ff06aa1be4792824d1e4212cc29f416981fe130c79084670a363cb478e81691e360a9c929831d248e532c78f8f270b2a3c5c1b586011ba23c3c28e81fb02fa1e74412842d245e123436046018c020dea2cac63909b1130e07f84c31e2e0a94428802100f5130e2618f1d1d62130c78e824f01fe01fc0c889431e1e0dec1b88b8482d3119c7968eb102d212742488f291e4a1bcc85b416981fe140c78f86251e2e119c79689f902d248bc3c788231e1e449c308451b88ce3cb407a8f170a360a9c78a8f1b0b2a12a413c8f248a37119c796832908ee05a407a8f1701fe140c78f922f1046449c28d8f1b060a1e3c78786119ba20d9c75d451b8652465207ac0ff0a3601ec28d832501fe017c13b82a1054a3c5478d8f2b001203d406f8f210c2212a4792839b873615043f446118012017c79686110c361b8c792927d2176128c7948f271e461ce428c8d050d7e19b228dc32500be006c0268f151e3e146c13b82a1054a3c6c79580f51e420f9c1cd8f250cdf1eb479686e313fd146e00f832504de146c795863d0c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c8400b8301021a00bc1708f19061a3c741ec91b906ce49ec78740c3802e0c040118029005e037c06182e11e320c0c78d864104523c52320c6d7069609ba061c301002e030c36e82db8c82340a061c031074a005c180810d024213cc0918f0f08c63c4479186dd0c2e19247908efb018316c479440178602008c014802f1e2e0c4c182830b1e5a3c6c78c801701820b6c8dd86d881833c5c1858f1906223c7406083b7002e0c4c79680c31e52333c27985b081873c5c1858f1906263cb43508f230d160c4478e80c1076e3c441d280c9021a00c42ad93fb0f5220bc22483eb110e3c82060cf1706223c7418592c11e31005e78b83111e3a0c041ea83131e5a12bc79184b31e420fac25a8f29004630ec792830b1e320c1478d83111e3a032406180c1021a0e941db8f110ab64fec3d187a922b220bca3e8f1f1e2a089c00b803b1d4a494c5104c3b86263cb42548c3a906b00cc21c459b8c3a0c4c14582550f9a20f42cd4025805e284424a80ef0c2e00cc02c8ef3004a3c5c119863d1e323cac043830f0dc21e1c4358861106a1b0c345868f1e4612ac22e84650981009677980ef044a00ac01283131dfa021c0448f191e460c5c2558f150a7e037c752810504fa3c4c12a8173226a1dac8cc4efd8626016424a80ef044a456c3e3836f04b53bce015802503fa07bc0fd8f291e263c7425894cc9c130c4c29186271c111ad602c805b0d6a3c3a778c495093e126c7928f211e4602444574013864e00ec13b80ef05463cac0048ef300da46dc3b581050696206c3c98f13030a3bf47878ef700263bc436d4efd9e263bf430c4eff861a3c6277ec37314453bde78981ef24d2056478e836714453bbe0fd876f00b203bc21d8f19011e1dac40d800b002621ac18883071e2e3c6c7778ea51de24e1413b82a31e2a3cac77991b71deb0f740828f129de712cc1088f209de3185c32488a11e413bbe11982a1270a18e43c24eed81de01aa702c495062a456a64dc283193528a607784b91e4611ac24784be8f0712cc18e853f003600243c18f2a91db0024795424d9e2e089c790940d0f9a20949b4824d1e5214642918a28849b3c5c7908227281a1f2431d87c7093e0c4c0b6805b01ea3c4c1fc8f2501de22b47938195152e3c3c8ad836f049922b60778f171e42089ca0687cd107a03d47898e0511da1b943708f1b24a63caa0b4c109054e01fc0b683f91e52017c15d8eeb1e5a494c78f8f1502d23c5c11388ad1e4222bc18d893e915b250c4564eeb863a45ba774c0f51d4a3c5c1438f170c2e03d4752849f03123b9ca078f149dcf1f3489a88250ed610ac003806e9a83064c8b44c97854e0a84328497b81de127c1878c9703fe07f40fc81f31e3a3c3c7888f1306360234115897b0c2e350413b8e1b1e2e0a8c772cf2b04223c524bdc31b01de127c7728d4104ee386c78b837312f609d26a0c10501de1b541aa81930dbe3c9c28c85b91a8210ba772c61b0c4e3cac78b82a306e609ca64bc0ef093e0174187808710d61dac78a803b075201b261ed38504de3c641128be1861e30f215fc0ef0c2e27147528be11e2e0c64151938527d609bc1a88f151e3212d4256822505c600ec7968f23061e1a3c15f87d30ede0a4c0364be1938a3a9430b849101de01743138f2d096a0c7436b921d0d163c745f091bf01be3c64046822d0fa23c425f0c31100c23c3c0fd8f4c938b03d41538f13057614dc79184ad236e14fc78b831d0c4e3cb240cc08705ca446a1fcc4a7053603d478983f910323c6c5f089c513fd2f8678d8f2b1e423cb43718be1214a3c54148861097c33cac7908f2d0c363c6c02f81030012037c1558d0704c63c6417b8f1505ca2ff240cc05f1e56002407a8f13247218621fcc103094e0a6c790805f1e2a150478d82a724a60aec78f80df236e0f9c18e8f171e5a250c64b429b9dca0a6c79580210f0639d214dcee507ee3c8c1f78f1f07ca008401684b101ea3c4c02f83f91e4a121423580ef091e2a0440c9215152e185c14d8101236e14fc8df807b1e2e0c0478c827713bd0a6e792865900be3c6c373829b07b635f45c38f1d0e0601d486248199e4a03bc07a8f131e4e170425f8839103251bc78a43f99dca0fe40188be11e1e48549a1816a97c33b941f783f717c2040c010913701ea053c0d14be189122f82772c4b108693b8e18083090a7e3c6a13fc27f1e293b4e89387d89da351e479540f380e21dac3c9920e81df03bc0798eb09d9f0a1c3ae4ecd8c2e1b6a765c5411d493b1e19582aa8df31be426d4ec3a6f20b82760c0f101da3ac678980f51d493abe2168f289cfb3c5401d806e9ceb03d44784e2b8c761dc40384dd182f23a926d3c1751e2535ce8aa8d1780763c525e3c29b1e352f0e3ce882516052da60bc8f0e9607148c21749e793ce3c4a575c76b0f2649a2561c36d1e39287e1d48ea489b313649234a0392fa4514043800f1e3210c430b938493ff0f7c78e49e787be3c6a4d2d2051e3d0abe032800901be4d2c192831b1e323c5c78d8087045a3ad407682af2829166e189828b091a12c425284ab1e523c9479180ef0b3626324bdc02f12930dcc0b5493b8c3639f4217487d80f63a923f4c30f1e5a0c0c78d82291ad11ee650f8f148f1f00243c78f1d0f723c6406480bb0602196408491b7115e12a42518f211e5a3c8c30d83eb0fd2) (q (ReplayFast.packedGroup 6 0x2514791855b27f60eac78c94110d16279e22483eb0fa9251678888870ae6118a443c05b0d161a8455c8f1889a31344794849d0fab493c79044d1a49e3c842488f250db613442d747a984521dc408f8f1103ee030c78b805b010a048400b80cb0f5212442478f211e4618fc98347a980620484114811f1e2207dc042801701863c5c02d8771019600a4011848d01be1ea47948f252516472c4f347a9893a3c8431f924e8ee3008c01480e101de037c2548f248453008c0148f2d04520384077877101bd0f0634594111e3108a6796822901863c5c02d811f1e22021400b81f707821e1c893836b1d750f0624f849b1b9508a679680c31e2e016c08f80310c2e0f0439982290daa3cb478881f7010a005c06587a50e923ca471e81f7021a16c42a983c7036908a608f8f110786030c78b8017005e504478c836b04510f06796811f1e2207dc1e180c31e2e016c0428121002e0434018802f0e3217cca088f19045a0eac1e082c30d1e3c8c3d480cb0f4a06d42a990c712591ea601886d5892a127c792909b1e410f060428017021a1f548ae87a50f0206d424f849b0aa63c8486c8f22845307dc1e1805b010a0acc1d587d90782336c3e386bd22b5030e061816306e63c74114826507b60f7478d86d51e2508a606183731e3a008c014822901c203bc06f8f250952129c7574229805e09bc13b82291e42047c78880c306e63c740fb8085002e1ea4792849107b63c6c1508f151d4a00ec69047a9823e3c4406183731e3a08a4790802f04de1ea4796802300521eb45a847a983ee021400b80230052192c792877101be1de6945810911e11dc679284a71259192e24f82770c023a944c182a30ec6186c795422981860dcc78e812106f21c640188643249e10f479684b11259030e090802f04ea030c79080ed8c86192c38c40c3824200bc13a82db1e5a185c136811f1e22005c21280c3026e3a94076822903f23ca425684a71e463c943bc898281db127c086802f01de03b47928f1b0946129c1518f231e523cac1f5855b085627d440e8f190f4220a49fd856988920e945bf422985b604dc7528f2d093e09dc30b80850ec504de21280f5192e23c2061c121005e09d416d8f2d04da008c01480df01863a9430081031e49030e014802301be0384090802f04ea0b6c796849f04da09dc30b811f1e22021400b87630052008c06f81ed1e264a2c9b08982802f00bc18080170ee23cb409b827501863c3c09082da818700a4180802301861dc4796802f002e04dc13a86cf01be18e479586c504da08a479080c5021a15a43d48ea502f2056ea26815b1e5214742d78f270ba23bda3d4c0f50542040c03a8f131e363c940ba86e715211e7e67a815902c23ca428e85af1e4e17446d345698602030c3b88f2d005e005c09b82750d9e18e430b82291e420324018801d0f3a20942158b0307d60f9c7948f231e3e16c42b4856d25c250e420f41919e4a4a2c08481031e263c6c75281731bf904de3b88f2d04523c840618017019204341b381370c2e1b3c16d812109e63c3c2d88f29178633d209bc3670ee23cb41148f2101861a2c00b80c9018a02ec180810d006200740118029005e09bc13b879f1e360c0c1838f191e3a1a7c350837306ea1c647918f0f20e6048c1f58f110f523a9407a82a51e263c5495283ed026e1e5479388290322108422293531e491ea60bc8e2b02b11e7e15082a31e2a3a9479580130f1e3c923b8c2291e42030c00b80c901760c0401786af062a0c2478e8f1b0ee23c8c1f5877906e63c3c93b826f05420a8c7528f2b02f2186c4a247799e4209d4136861704ee325c78a8a191d491dc618a8f1d06020f5c061830f1e321a8c1848f1b062a3c7435782291e42005c06280bb06020434017836706e60dd438c8f0f02463c443bc861704ca19343b88ea502d2146c792477182f2056431d87711bf63c523bcc26f04ee0a8478a8ea5007605e48aa422984523c8c25586bb806210d2114c0c3002e031405d8301021a00bc21f822906ce1aec78e83731e1e19bc79683091e363c54352927728d209bc3c282771d4a05e401d916d02b119be018866e8d77005c01883151e5a19be324924e845310fc0618017060200bc13a877924ed030e00b8301021a008c014802f01863cb418a830f06123c7478c8f1b1ed2439c1db83a51e223c54114826d04ee0a8c1a282a11e56037c752878f00763c94108872b1e421dac25884ab0f3e0ff679493fb1e4508a600b80c31e5a0c3c78c8f69062a3c741db8f11074a04341b383731e1e049427982291e42442c86c8f291e464fec3d1914322720fb40bc8eb0845300c400b80c31e5a0c3c78c8f69062a3c741db8373024a13cc78783091e36439c18082291e46118c1fe90c701a6128c1aa8f291e4a09943378d470a463972114c01701863cb41878f191ed20c5478e83b706e604942798f0f06ce3c44062810d04523ca42d586410a3a173c79346418f520582114c55b0a4649ec35d8e428187005c180810d005e030c25984b5095e3c847948f23045209d41b386411e1e148c67a87a9a1a23412320c02f002e0c041148275023e04841bc83731e3a2bc477f430d823e0dcc1dd4229818612cc79084af1e460fac25a8f29002e03240868617085620743d08229074a4fec16d81231e2108a60618617095e3c8c25a8f290966) (ReplayFast.packedGroup 6 0x30c78781fb010e016400b810d006208b41b881e30fa6456c16191870d160cb44e0911f1e521f242d0863b0669078e3e391f70fb104860618f0f03f60f0c1598059021a00c40d58121036a154c1bb82af1e2e08b41978f2321b21a2c6eb87d1050a3b440f1432f821a030c78781fb024206d400b80870aa60ddc1578f1706e2167c7948059006210f430b832f1e5a26447564377896212ac794855b1e450abe00b80c31e1e07ec02c82b306ee4dc44308031055e3cb421b86170c8618f49a48f2b1e461b8c34786c286ef00c424681e3055f192421e41e3891a3cb424d8d131e4504860618f0f03f6021c02c80170f4a032c08fc48d0d7503c63d387d70f461f1c1168371057a0cb412940c3806203c479681210faa030c0788f2d063a3c6c1938f1705020ca478e83231e32491406180f11e5a0c9c78b805b023e3c441948f1d06463c641d5822d063a3c6c76081e301ba021400b810d00621f143e3915d0f42456c16181b5092e1a2c1574121818603c479683271e2e0c8c78c822d063a3c6c76083291e3a037408f8f110242005c30b863f0c5e3c84795828514321f2c12a40f1818603c478d831b062e0c6478e8f191e2e0ddc3e283870c2e0dac3ec438786ee1f1406180f11e360c6478b831b1e3a0c5c78c83871e420dac46143878186037421b4377823e3c4406180f11e360c6c78e83171e320eac18c8f17045a078c06e8017021a00c48ae87a1058606d4345868f055f154c2318f2281e3030c0788f17064a2242078c0c301a200740788277050621f2103cec10c4e50f478a41f9a37a348430b81f7807a3afa078c0310daa016c76081e30186047c78880850242005c0188787224e03c478e81e3023e3c4404280c301ba00c421a8f210c4e51da078c0dd01a20c8478c822d0fce503475280f11e41078e06180dd01a2047c7888121002e00c401180290172031c0fc81ed03ee3ca47898f1d218a03d4a6683251e5a3a9478d8f17050603c470d8f2081e30abc79586310879030e01880f1018610d479040c383c63cb41038029004603c406f80e101863c5c08f8f11002e189c24f83771e2607b46b3437781c208a607a8e1b1d49078e1038029004603c406f80e104523c740618f1700b6047c78880850242005c01883c10d16078c79183ad06ee134438c869f08d23c641b3822d223e1f143e3915d1052456c16181af070d0dde1148f1d06ee0f5a1d6c11f024208a478e83c103c63c8c30b863f075a3c820f1c69d0d42078c38c43c1840e00a401180f101be03841148f1d01863c5c0908017006230ac36c86170c7e1b7c79083ad1e46117423284cf22a63c941b38491098246ac12c43ad840e00a401180f101be03840618f17023e3c4400b84971ace07b478980f50eba3a921c3c68b0be6279a103c02901e2030c78b89c91e3614fc0d941e386ee51ea078c0c31e2e250c07841b3850e3a92078c0c31e2e03c41e08f19045a123402d811f1e220214090801703663c8425884ab09663ca42bc8f231e5a07e42ad868f0f0e1e244668945224e20bc30e8bb1223e15a47958681196a0e1c73f41b381863c5c07883c11e3208b4246805b023e3c440428017021a078c79684b5095e3ca479181f90ab60fac065915b0f1223343d29159105e188c31493fb0366341422183ad0a3e47120f1c22d091a047c7888017281a189c3e689df104a07e44f78f2907d612b479140f181863c5c08f8f11024203bc3b88f251e5a129425384a31e423ca42bc8f230c4e156c4a180f11d4a03ac7898d411e4e3ba46d140f19e2203bc79284a31e46129c794855b094a3cb407a8f1303c603c478d820702d21942103c0f51e263c5c0778f25094a3c843138b41040e2acc1268f14878312340618f17023e3c4400b83c103f207b47948f13096a12c407a8f2d1e423a943138ece8783123406980c31e2e016c08f8f11010a005c065878722b61e243d2912710c2456441783c11e5a221c25584ad1e42189c4f78015281a09dc4e48f1b14421a2c36186df06a9288601782e102320d524f7c48d0855221e08f8f11010a005c24680c31e2e016c06587a50f1220bc1e08f2d22b64564086802f1e46251417083a527f6221a4a2cf231e5a1234042801700b61e24417915b22b21a2c96b85690ab6221e79484b11e42189c3d4c3eb085515a62468031003a112422383e908ca107c78f43c1891a043401784b3096a12bc7908f291e46156c9fd83eb0ad108a60618f1700b6047c7888085002e043401783c303ee08a43b887a90f4a221c24684b3096a12bc3c48f211e523c8c417855b27f60fac1d583c10891221e3d487a504521dc408f8f1103ee0f0c0618f17010a048400b8029005e221c30b863f0c5e3c8479589f514323c64a0889450d161a847948f23093a156c4f74a1983ee005c0868031045a0eac4ef9117036a125c3e285531e464574231868b058527d6142828b1e3614fc7524945999e5042443c0290046037c3d487a504521dc408f8f1103ee0f0c0618f17021a00c401784d1128a27d479188872822431c78c85531d5127d60188229128a493c7908771023e3c44042801703ee030c78b805b0052008c06f84d10f1220bc1f586dd0d1611242a985b0928b08a43b8811f1e22021400b81f701863c5c02d8031024200a401180df09a21e2441787a90f4a0f0c086802f1e52))) (q (ReplayFast.packedGroup 6 0x3c4400b810d063a1dc40ad914122d606440b6836706e23c4c78e810507a206dc10d415b80263c44018802f010e022478c815b1e4506460788f1b063a1dc40618f0f03fa047c7908523002e043410340f181863c3c0fe811f1e42148c00b810d1d8203c475280f51e2606c47968191040f05d48a04191805e021c0448f191e4606443508e1883633b040618f0f03fa047c7908523002e189c4e480c08323004c78883b713fd03c676080f082b712bc35082e1037a118a078c0c31e1e005c0fe8f4c81834a346a88430802703040ad8f2d00263c5c0618f0f03ea005c014831d0ee203c429f8f4d1d4903c60ad8f2d01863c3c0fa8085023e3c8402c8017091a12bc25a87891e463ca441283eb0a4610a2060c0c31e1e004c78b836f1e3603040098f17023e3c840618f0f004600a4078848d092211dc06f928b1d4a229c78940f19e363b040ad8f2d01863c3c0fa8085023e3c8400b810d22d6148c28e8f291e4e12d42e785ae81833b040ad8f2d00263c5c0618f0f03ea047c7908017021a037419483231e3a3c641b883ab01e20f140da849d0aa603020adc0131e2e030c78781f5010a047c790849f02b6081c78d415b8322037408f8f2100263c5c31380c31e1e07d4086831706363c6478e822d1c1a0eac1b88e090a3a230c0ad8f291e4e1f1407787a11e4a51640da4191823e3c840098f170c4e030c787819106de04820c8c0c31e1e004c78b836f02b7047c790849f01863c3c0fa8017010a01643c488250f0e449c0098f170c4e04de90f825a8243047c79080c31e1e0434011802901c203bc06f8f25094e128c794927b1e45004e08f8f2101863c3c0868023005200bc009812101c203bc7608f251e360c648db8eeb239609d413784a31e5a3ca41b382a31e463cac30d927a824306ac09080c31e1e04dc18f832506323c6478e8f1b06da0f1209bc1371e5a02140618f0f03ea005c02c81ab00260484065863b023e3c84086802f04ea09bc1b3864b22d633d40928f250a3a3ca42798f27094e17342d44137810a030c78781f5002e01640d580130242032c31d811f1e420434017832704ea0d9c19a4121823e3c8406180230052123424f849d1e5a3ca419380df024a13cc26340138356047c79080c3004600a401781b1064a0e5c0098f1b024209b41b3812509e604dc246849d01be131c794413781863c3c0fa8085002e04344ce914d02ea3ac2090c0131e3606ac0d88325072e030c78781f5010a047c7908059002e04847968137093e3a944358f150ed605e46ee412182423c940d581b1064a0e5c0618f0f03ea047c790810d004600a431c84a90f5a3cac06f8f130322040c3b58ea50f2605cc0ad412184ca06ac0d88325072e030c78781f5010a047c79080170c96454c7964013835606c4192839701863c3c0fa8085023e3c8400b802f02423c941d691810c960a8478a8f2d00263a921d6c08501863c3c0fa8017035606c4192839700b2047c79081211e4a1244065863b021a0d9c67b83ed133a33d428e8f1302da3ca479381050ba2088a090c1ab03620c9408f80c3004600a40848eeb02420a8c8cd43978c2e047c79080c31e1e04340118029005e03840778ec10ee2037c7928f1b0242129c25182a323023ca4791836724f506c606181ab072e00bc1d68f2b03623b041ec41b1875a3cac06181ab072e00bc0d883d99e360a8c1bf918083633c741d68f2b0c723cb4157811f1e42127c1e3811f1e42030c787808503ea043400b916b0a3a3c9c2918f29133a05b402c87810f420f7c0d88f13039246721e2c11f1e42030c787808503ea043400b916b0a3a3c9c2918f29133a05b402c87810f4248ec0e483df233a3c4a1d6cf1d0356047c79080c3004600a432c8121064e0eb4246849101be3c9494581091e2627fc78d43ad8186047c0d5865902420c9c3b88f0f03ea02147908059002e0434065863b055e0cd667a8f29096a1e7a090c3970c9a1c5c092411f866a047c1578f1c823f030c7878059023e0eb42058f17078a3c440fa8017010a110c3c388610f021e8431e8f2b0c923cb409082630c2e0cd41b3810d126e0f641d280ed09e606d436183770d1643642d883fc888704841d6840b1e2e098c011802901c203bc06f8437894a3c921e2c12301d90e1e061836f1e1d048619a80c31e1e0e1c19a8367005e46046e4826d1e363c641928ec11e3a0f14090440b81863c3c1b783348783030c787802300520f021d6c031075a10f21e0d23902123c748db83711e2d0eb619a836701863c3c01780dd04ea0e1e1b78f16866b1aec2588f2901863c3c24681fd094a3c94077810d002e12ac7918089133a05b4069801d226e3742197c28319360014129432d8516264c46541e38f321f62090c08701863c3c00b810d005207ec0908f1b03c63c5c18c832f236e14fc0828ea51e2605cc157899d1de219bc79642af8186102a0f1c32f01863c3c1b8822d02423c6c0fd808700b2005c01880230052078c3e9915b05861a2c35e8f2d063a1e0c06f86dd1d4a041431b8f131e5605cc4fa91308243030c78781fb010e016400b803102423c441578f23065a3c5c1b8832f03c6456c1ef848f09323c4c7928f29247a06e4851432d865a0cbe25884b31d5d0cb60908f11024603b421b42af82423c44091803109560abc78b80ed08790abe25581211e22) (q (ReplayFast.packedGroup 6 0x3c409080c31e1e005c08680071e2607bc1034007820e032c0608f2d02b6003c79480f10242001c78b811f1e42030c7878059002e008c01480f509c63a9478d9201002a208c41291270eea0cbc0a98070802b047c79080071e2e00a401180c11e5a003c79484e31e36041c07a8ea50582185c0618f0f002e016409080cb01e2056c90084b501be004c78880311a0a10a479180150ada085c22d410781823cb40038f17001e3ca4011802904ee041c78980f509c63a941418f1a820f032c0608f2d02b6003c79480f10242047c79080c31e1e005c086801d03de215c08391408183003c79480cb01e204840098f11023e3c840618f0f002e043400e80230052048c78d91db1e4a030413b81371e2607bc42b8ea50a7e040425680771e4605b40449140826f03040038f1701ea06ca060c0cb001e3ca408f8f21000e3c5c31380f10242030c7878017018207bc1148f128247047c79080071e2e189c0078f29019603c409080c31e1e005c0118029139203040f78f1301ea49f475289c71e49032e09080071e2e047c79080c31e1e005c065813702463cb43138ea71e3a0c6c1908f1b1e3227242cc91171e4a1f34412936b12663c8c84e8f1e826f037409080071e2e003c794811f1e42030c787810d017203bc7608f251e360f0418e831702c23cb478c879b0c4e3b4a091c121000e3c5c0618f0f002e043419483231e3a3c640fd83712391032e09080071e2e003c79480131e22030c7878017021a15b479180890196048c79683291e3a07ec8d841238196004c788800f1e5215b479185530242001c78b811f1e42030c78780170c4e3a9c8e08f1d0d1e0c8478c40cb81ba04840078f2901863c3c08680b901de3b047928f1b07820c7418b81611e5a3c643ca8829019504860038f17001e3ca408f8f2101863c3c28e8f27024203bc76080f11e4a3c6c06e85cd07820c7418b85a91e5a3c6431387d9286e032a090c11f1e42030c787851d1e4e001c78b800f1e52005c09081ef1e2603d40c88ea51e5a0a1c70d412181863c3c0038f1706de047c79080c31e1e1474793800f1e52005c086812102463cb40ad81911b4e2672091c121000e3c5c08f8f2101863c3c02c80170c4e048c8ad91590f8e04da091c00f1e52004c78880230052022479184ad0ada131c06f4121801e3ca40098f1101ba04840448f230ada16c2090c1211e3603440038f1701863c3c02c8017021a00748ad899d0f8e05b40918f2d06463c6488f8277050601dc7524123823e3c8400b862713920962090c0071e2e047c79080c31e1e016400b831d062e3cb478c8627010e448c3ec410782da01f47524007801e3ca4003831f1e320c9c7968087002e0c6478d8ec101863c3c02c83251e3a07ec3c4882f019603742d840cb80263c4408f8f210aa615b44628f22800f003c79480131e22048c0618f0f002e04340118029005e03c400380cb1e5a0b6c0ad84b504ea037c1b3916b03f63c740d884c68197001c083800f1e5203c408f8f2101863c3c086802f02423a9442b8f130196185c2178821104a18ec3ba81e304da0d9c0bc815c83c7030c787827702ab05e403840cb82423a9408f8f21004600a4017826f04ee260c1518ee526c1001e083800f1e5203c40098f11023e3c840618f0f002e00bc28e8f27000e05540658f2d02423a940b98f130ba251b479180890eca192c30b826e8197030c787800702aa055c0078f2901e2047c7908059002e04340ad84b5019618ec3cf4007820e003c79480f100263c4409180c31e1e005c086802f000e3a9407a8f1303de048479682db02b609d41b3899c8243004c7888123023e3c84017860104da09bc9a086331e561e141028f1a800f047c79080c31e1e14747938107001e3ca407880131e22005c086802f0242001c0f781fb1e263c742e885ab036306f41ea4191896a4dba090c00f1e52004c788803101120004791806b095a15b422d87750b52119441e85b3097d001e02c899d0f121dfc1b38825000e09d430b88a0820f003c79480f100263c4408f8f2101863c3c00b810d004600a40178f2524fa129c78980df03de040c7528173020e147479385cd0b5215b479180891a2e1dfa083c11f1e42005c56f40f1804600a407080ef01be129c792400f80263c44091811f1e42030c787802f0a4603c478b8191064a003c1b3827504da0b6c13b8f2d020e3b0478d82a305423c547958ea5007605e449d410780263c440c8800f06ce00bc0788f17064a09d409182db251e3c640438f2d0c2e09b40618f0f03fa047c790852300b2005c086802322821e2432588251e4a22fc7918175020e3c4a007c0f11e2e064419280c31e1e07f408f8f210a46004c7888123002e04340178cf50f3a2094090916b010e02240078f191e4610c41db86171ed209d435183750e31048608f8f21005e3b043b881211e3606c4796419181e23c5c08f8f21004600a40178f1d055e064407080ef1d823c9478d8eeb06323cb409081b18c36185c79582a304dd064678e811f1e4204340618f0f055e33d48a180f11e2e07f42918059002e45ac21d8f19063e056c21640f1870e03c478d811f1e42064479686270362030c78781fd0a46005c08681211c5e45aa0d8c11f1e42030c787810d062e0c6c78c8f1d06e2078c67a419181e23c6c0618f0f03fa047c79085230026) (ReplayFast.packedGroup 6 0x1ec13b82a5049905f60c38f2682bf12bc144409f81ea001c0b381951e4e027c0be8f211e4a01f40af8f290bba14646c9415f800e05ac0b3817d1e4a03d404f8f211e2614dc79181e30a823c6c35f8f1724a63c7c080809101de2f344e284ad02be250c29f83012519078e78981f303da209c794417d813e001c0b580f51e26259c32c80171e5a3c5492986bf12fd027e07a8f132192027c79283e102d305a478d409f9e4612e42a08f1b054e494c080848526a627c45c3407d81ea3c4c00385c11491017603e81951e1e01748ac809f1ce9057e24891f2813f124492981010d2e3c7c78a836707ce16540af842a80bb01f40ca8f0f0c0203d478985371e46024402e81e30a823c6c29f81010d2e4cdc30b817d0a363c7203ec60101ea3c4c29b8f230922507403f807d04da3c6c06880d3003e0084411915906121b9413788611072027c30b89be84db124403f940900fa034478f801f07ce24f4137425b9e423c5c78a825b1e5a271c765425b860a0cac2578f23096a3ca404480ef091a037413c8ea50076246469081f31e2508a61958f2d095e3c8c25a8f2907d60224112805d01de1234003824f04663c5478c830305ca08a440c878722b6155c37387d722b24cec214842b0d2234ac290851f0a464a1c78783a70c8d08a606e82171a39086e78d86e71d8212cc2558f2d1e46086c1198f151e320a448c7421b89563c8c2588f2909663cb4760800704ea09bc13b821702423b2a10bc1fd03fe1fb2090c05701120c242468a9b1a424d4c01b83ef219d032e78a803b024212cc2558f2d1e46032c79582970dc22424103c9e91e3d056e258815b063204860c281b3024223b20adc4b11e36056c21e41e381de0c9418f83271e3a3c6479681fb010e38120adc0ef00660f941f783f71e3e3c8c247815b04ee4e145e08f191e5a1b942ae415b87de3c7c01e83f71e4612c4077806d12121b94796832702b506ce0c291b6836316bc7944185820a3c4c0c28f15000e06c48388f191ad228420d8cf150076041478981091e4a015c0708c0b03620a4c795806905461dbc9c28de31e3210ec6b487ec8363041478981b10c3e3c3a0d8c0e11e2a0a5c038876b0f26041478983671ad244e478c8f1107ba4e141198f1d068a4cc20d0c0070a3a2524787418985060c1476080070ede1f1c038832f02da05ec1b3816482ef0fbc7608a0d098a3cac37294791e59058625c8283060a3b0430b898d13323c8a0aecf0f03f620da0adc775107a1dac409848f21523c7c9a9803d12120fa404f84450dbe309c7964153a1563c7a09bc03b06123b0470d806d1e2e1dac03187cf06124cec70d8f191a0e3c5a091c3270c724faa00bc0171e56048c25c928b11e1048e78d86f30952048c480815301be023c78c81371e2e18e436d415380be018475281a502f623ba09bc2811e4e240476086f30952054c89a876b07c23c4c07a813682a73b3488b41379d4a062403841238de612a426d8f1b0bae2502075c98b1d49005e79586f309520424075861702d218e431b8ea51e2e3c8426b84db002e17547934017850e062400b8f1f08f23c8c24b83eb085620943ba8e7c802f00f41f38189050e3d5c0378f0f0ed6018440d8015002e10aa090c2a327d503ae2548f2b0de642ba05ec373127d019e03080eb1e26019c7608f1b01de3c9405e80e1001203c477588af23963cb47908f29023e0a7c68b893a823f001c28c816703263c9a05cc0091d823c6c0778f2500ce03c44578f21017a02ec7878b690172148c79491cb00c60a7c78b862106de3b9c12c40b996d23c3c0048ec11e3603bc792806701e222bc79080bd017202ec08f8f292396129c0318f1713ea188459a8add0855047e5b48f0f00123b0478d80ef1e4a019c07888af1e4202f408f80c11606018c3108f16823f2084412863b0eea513400189f681e33a947608f1b06323c5c145831d1e5a187418b8f19222e44d43b587cd11021f243fc831b1e3a03ac78980f1020e05b40c98f2706d61ce41d1866b00de091c78a4107800e059a078cf0f1d823c6c18c8f1705160c74796861d062e3c6488b91350ed61f2431d831b1e3a05e4934800300dd030607080ef1e4a00247608f1b1dd63cb445780df1e42128c99c83eb1e4500ae3e7832501823c64347802b1e4218f478a933b1e36032e151883504dd030624d80cb1e360a8c0609384819708cc044832b1d82030483883730d6a3c3c43581f51e22030e17f93308183206c30b863d0f523c82015c7cf0d1e00ac99d8f148057126c1f5881b1e3624f415183250f9e09cc61e8f1506e60b8c7878d690699008e8868f10802b042477540139d4a02f406380c9002a005c009831d2395005e003802b003600b404880091e463cac24b8f210c6e501200ac0631951004e7898f1b13fe3c4c75280131e2e123400785af1e263a940b9814f0b9a4a5479381a1243a1924790851d1509004e05e80c701923d32007c32706523c5ca238f1c800f00a4011803101863c3c08f8f2100263c44003848d093e127424b84911e5a3ca47918f250ada116c851946d1e2617340418f27064e0c7419481771e2e3c6c78e83f9288e3a92003c0131e22030c7878017021a008c014800f1e52048406580c11e5a056c25a80df000e3c9494591db02063c4c78d8ea502e65152003c0cb001e3ca40608f2d02b6)))) (q (q (ReplayFast.packedGroup 6 0x2e637e835480ff03bc0128f2b00fa3cb402d8f170c4e3c8430b93071e4601647528f19040e1a3c25c849b007a11ac1f480f70aba17fc905407d8dea078a037c27d044e00ec395824b0f821dca02fc06501be00b421e405b8c2e009479582a306324e1402d8f250dfe0bf41a8405b8c2e009479582a3270a3c6402d8f2d06324fac02f8f2100b23a94a34897b1e5212b43558f230d1e01647528f1505460a4c5ca405b85461362012c0591d4a002401286171416016c78b806303663c5402f8f210c363cb400a807c80bf0c6402c8ea5019610da02dc025001218743108f2d1e420c745234025804a26bc012806300c2258c02d405d96fa00ec6f3405b804a018c78b80611f5a3c3a012c0591d4a0a7c02d8f2d0012016475280251e2e0c4c02e91bf01be3c64078831b222e3c7489a876b00e205b40838f0f03f60dc44d9832c804b017c02d8f2d001201647528007236e12340128f2101da3c9425184a70f1e3c8c79483eb267220943ba80bd1e2a00ec03f806f017205b40b240bd80b23a9404482170ec602f405c40ed81de01fc78a4067904a1dd43954025891a0c640048007115e12c425584331e4a3ca47918067006e433c134802480cf01647528319001222bc79286e101de1cac48487730eea3c7c43f883d0cd2131426085ff0b72119420d8f270a1603b202fc00900b23a9402f8f1703660c6478a806700fe3c8445780cb1e49019e02c8ea5000e02e403380c182da059a04fc23504dd01fe02c8ea500764a0c79184a300fb0844792405f80b63cb400480591d4a0c4c02e91bf01be3c640789117226a1dac02f8f21093e1d7202fc0591d4a07dc036405d8626002402c8ea501ba123402e875d1e4222bc79286e113da166a02ec0591d4a001c05c80c100ce208c0b691272436059202dc00900b23a9400a831d1e4a037c07784b3095e3c843dc8f2280b3017c02c8f2b001205a4796805d1386150478d831d00b61b2c06f405d82ea3c8402c8f2b001203d478981871e2e188403f80d101a60384080810313ea3c6c792805d060a124403e94351acd01fe0ba8f2100b23cac0c38f170c4205a4796800901ea3c4c02f809f00fe3c6c00a831d02be3c9406f8f23092212d41f58f29085642c4463407f9e2e05d40b48f2d00b23cac004805f050a01fc06f84a904b63c9203fc1691e5a03d403f8f12813f016479581691e5a002407a8f1300be1b7c02d8f1b0dce027c792405b82d23cb402d81e3863a0d520c3c1690ba63cb20bac1691e5a1e0c73a416980b23cac0b4861b1e42187478b861700b605d40688a0704dd05d602c8f2b00b605a430b861b1e4218740ba8f1682fb0b9419e417580f64cdc475416982d23c9402d90a500b23cac78a87df052a2e44a228b9282d305a479080591e56081478d81010dc2016c2818f15052a18420b4c05b00b23cac0b480d3094a12ac7928f2302ea140c2429353288a1f7c6bb417582d2016479584a51e4a1b840ba805b04fe4cdc78b417581ea3c4c2588f29094a3c942de805b02ea2f143ab8bb882eb12ac79184a51e4a034c02d80591e56140c3ef848526a651145cd416980b23cac0b48bc702d201647958009020246dc13f8f1682d30164795800902d23c5c2a08f1b020246da0b4c1691e5224fc25080591e56002407a8f130ade3c6c18d853e82d3016479580091dc603d47898169018e07c40f68f1d1e2224dc2b541699cea016479580091dc6017c08091bf0a7e3c6418d8f1d222e1f148ae822d01ea3c4c1e382c30d7a277c106829a80b70164795800901ea3c4c02f85411e36040402d80ef1e4a00547968169094a22bc18d834309b63c743a48f2907f217340be41698a823c6c02c8f2b001203d478981690a7e0c6c30c41699e4209dc2a08f1b1e2a0a8478b80591e56002402f805b01de3c9400a8f2d0c3a503c3e68825000e128c2538f231e5222fc787824d02cd016e2a08f1b1e2a0a8478b8227020209dc02c8f2b001203d4789805f000e05a429f848d00b6031461d831306220c2c7928f2d1e3a3c643c1815f096a3ad47908f231e520fac2de842b1042208c42f912704ae0d9c69585a50ab6277202dc0591e5600242a08f1b02d214fc24682a11e2e09dc07a8f1300b63cb43c184b51e423ca431081f31acd016e02c8f2b0012150478d81690a7e12341508f1700b63c5413b80f51e261874a0787c702ea456c0f98f29094e2a5c2588f25115a3c9a0bacf2b1e2e1874357808913623c8c255865082d3150478d82a11e2e09dc02c8f2b01ea3c4c180831d06360c5c7968f1d1e3218740f889b313bd027e25480df00ff0ca44ff405d860a12443108a0d107245643e3922080b303d47898059054e259a02cce7501ea3c4c15d81691e4a03bc04f8f0f03de016408081871e5a125403d807f02ea3c5401081a300ba3c844288f1706de0c4c1cd8ec480bb05a4792809f1e1e109402e85950499061e0b48f2501ea3c4c3c1815f1e4214dc791416982d2196400b8f2d013e3c3c07a8f13020605d41fc8f2909423c540f7805900be3b044fc818703c60a9478b836f1d8a119c3e38f1d139a456a0f1c10300f6008484d418793f23b0432c80171e5a027c78780f51e2605d41fc8f29094207bc79081870a46007c026897d1e3e24cc1f38f1708620a9430b8a0306ce09c20c3c659002e3cb478a8103226e) (q (ReplayFast.packedGroup 6 0x124c25084991e4a3cb479183292291003e02e8f0f091a016c7908065004a016475289b31e5a01bc794849309323c947919149260e003c36691e11e2501be4d98f2d00c7017478780c700b63c840128ec100b2018c792801313224d7a031c0591d4a031c02d8f21004a000c78b848f1e460584983405d800e018a02dc00700b6031c02e806382ce09ac0b5405b80063c5c02d8f2500c2009418280591d4a0a0c760875c80c3189c31080171e59017601280031e2e0164075405b884a00940018f17060a016475282831d82271c12d84911e5a1d7430b86211e56016c78c808f0646037c0308f0f00ba237402b886b22b63484900876b0f8e0014038815704a501760fd80631e39016e0018f1700b23a940128283060a1244760875d0c423cac30b89c71e5a109412d8007045a016c78e832900ba018c7879243011a02447888f2303da0fac7898b0b1856062434587d310560b0c0d7844880c707f479486f1243901760018f17045a021c24880591d4a009418282831d82015c003886b22b648043b587c700e2094c0b6815700fd016e0018f17045a021c24880591d4a009418282831d82015c003805b10d6456c3b587c700e2094c0b6837100fd016e02c8ea5004a000c78b830505063b0400381fb1e1e016c12991350ed60304038405b80060dac78b400380060c9478e802b87b60092001c063004a016475280031e4a4524791805b1e420a64015405b80063c9403184a501be00b40048f2b0c7a4952015c0031e4a018c0158f29094e341c06f8f190012005c796868f0012005c79684a7004a016475281371e2900ae24b808900063c9403180251d820164752805b1e56005c79683090056345c690402b80b23a94003821703fe07f478e8f0f005605943b588d080b70fac0128ec100b23a9400480df09523cb430d86e3130e4ce443f88250cda1dd441d400380c6009419580591d4a016c7958009053a037c02e821b1e4208147968229096a12bc13a8f291e460d9c10b80031e1e019e1b988908007148c3208d050006019a02ec0591d4a3cac01286e7053a12e4760832b000e01747908649096212ac79687031e523c8c5cb826504be05ac03e812080bb185c24680591d4a00943738ec1040a3cb425a84af1e523c8c8d69159104a20e43ba8a0d118e37f42d98f1302da088a02dc02500b23a9402d8f2100ba185c31c8f2d00de0a6402c8ea51a2e1caa037c6e5092201647528ec10ed61dd440d883d0795017602d8f21004a0cac02c8ea51e2a00ec147872b0ee61fac512805d04de08a49f5405d80b63c84012832b1e2a0164752828f00761cac3b987eb144a3cb476086250dbe017c02e8f1880bf0c0c0be405d80c6009419580591d4a341c4b389191e25016e0128ec100b23a9402b80070c7a056c78a8f2900760a3c249805b1e5a20d4184827506ce085c9838f230112453405e911880b718f4259805e804b01647528f1b004a3cac02e806f1e4a016c78b83190c7a032a03ec1fd1e1d016e02c8ea5050e3c540378f251e360174032805b00b23a9403e876b226a37c4a078f191e5a12cc8df407d80b23a9401d872a80df3c6c02e806500b6009479580591d4a005c37f84a51e5a46fc26d8f19061e01bc78b822d00fa09dc12a8f15226a00ec3b594710bb63c4a03ec0251e560174252806f1e2e01948df8f19045a1bfc00b8f2d00b60d541a7831b05c63c7403e87c522ba2f8415e8f231e224c1c7968e71138224b203ec05901b63a92037c2a3063218f49f5405d804a3cac02e86ff00de3c5c1518da480df3c840128f2b00de017437f807d1e4602e478f83e7002e3cb44a18970817311e426b407d9e42009402e80171e5a127c79586ff00b60fac215881d12e2457413b8355069e0c5c1718f19045a2f8202ec06f1e42009479580591d4a3c9407780b91e32023c8db8f1700fa017205cc2b301723c8c7908f2500de009479580ed1e2e0a8ca348123236e1ab44da8f2c81db016c02c8ea5235a208c89380db850e445a05ccf2501b602e202ec05b00b23a9418b91bf06aa018413b8f0f1e2a0dbc02e40b980de02448db8f171e42016c05c8f2d01da336478c40ed8922016475280ef06163b3a06dc06f012246dc78b8f251e42009479580591d4a01f637a807d1e5902e602c8ea500fb0c4c14380591d4a03bc70d406f9e42016c012806f01ba02e4795406f81ba036c06b8f2b00b23a9413b82a31e2a3c5c01d806f1e5a503c3e69135104a1daca388f130e563c948e584a31e523c8c45f936b023e3c3a037c0591d4a00ec0038017096a3c9479480ef24fe34ac1b3805c80b7009479580591d4a001c02d8f1700fa09dc78a803b01e23c8431386290c463cb400b86f513123c9417180ef09220afc037872b1e521dac3b6881b226a204c3de8fcf06be03dc2578f2301120fac6828b5b0a3e148c695878b0e220d9c4448117223e03b207bc6271e5a0c7436040f1804a3cac30b80f11e4a4d748559307091103c602c8ea500fa3c5401d82770c2e03c424684ab09663c8c796820701eb12e4235890907d21cac358876b10261112078c0591d4a01f478a803b00b63c5c13b86170e561dac89a892f1e3a0c6c02f40ed98ca156c22440bd82da01fe0b38f0e80fb016c78b8617004a3cac03e8f2d0c4e3c84983807f1e4a4d74855848880ff0094795807f062e) (ReplayFast.packedGroup 6 0xc1c78e83031e320c2479683051e2e000c0698649025e41fa000c0051e1e000c07080591d4a0004063800b001a4a2a005cf13001e3c6c005800307be288c78e400f8002031c0028f0f0006038402c8ea502123c94006c00d1951002e000800b1e42031c0028f0f0006038406980d1019a01647528367001e3c5c0088495091e3cb479183f7002604147898173226227d4768401380020d9c0078f17002212e400180cf00b233140854011800a3c3c00180591d4a3c9494581091e26229c78d400f800600343bc8f24801b002c79080591d4a124c24a8f291e5a19240ad400b800a3c3c00180590922127c24e8f2525163cb40098f288003016475283a9000a3c3c02c8ea502f20014787800b00ba002c01187730fd61dac3e780051e1e07d4788800d004a3c5c00080111e36000c9458f15001e3c6411980c2801f000c070933b00be1a2c36f86e5267e3cb2005c00d0002003c0014001800a3c3c00180e101a201647528087010a02fc000800b1e323c4403483b70ed61e4c8fc8158804b001478789431e2a089c012876b226a0dbc12940259e2a0164752803b128600aa011c00301c201640388ea4802300147878003020a3c4c0f7800f81c201647528057245100360028f0f0006038402c8ea51e3a003c78d81051e2605cc0068f1706e2494478a400d800a3c3c02c8ea50006003c78d81051e2605cc0068f1d01c23c5401d8011119201a40058aea802301647528f150076000c0028f0f020a3c4c0b981091e4a07ec070805704ee372478c843b0ede3bb2007c0591d4a1f9402c8ea51a2e00147878f1d03f601647528057000603848a78f151e3a016475280051e1e05e402c8ea50016001478781fb000603841b68024801b00147878f1d03f6000c07080591d4a0d9c0078f17001a002c0088f1f1e2a008c792928b02123c4c78d81730049008e0448f2300063c540428f11001600041b380051e1e07ec07080d300b23a9425c80231e36042c012817b007a1dac3c992051e4233d479485d128d900f602c8ea5051e00ae00180e100d900960ac912f1bb9008e0028f0f000601647528105030a3c4c1328173033e0a4c4724011801a002c0008367000a3c3c0fd800301c2016475280111e3604147898173270601aa008c00d0016001478781fb000600449458eac80230d9c0028f0f00b23a94008879302f20562008c0591d4a1dac14c8062801b001478781fb00b23a941b3800d229a3c6a007c005049e0dea002c00702d6003c78d800500ce3c5a002c00f1e360014790800702d6059c0b6800301c2034c02c8ea505060044030810b043201c43b585af045d00460078f1b060a01647528283000a3c84003816b02ce09ac00180e10eb9003e0028f21000e05ac0b3826b02da0d9c00180e100b23a940068f1d06e63c5c14380710ed644d4940800301a6034431386c11e59003677a8002800b001c0b5816704d605b400180d300b23a940028b0b240a00340858a1d131d0036003816b0006034c65f4005800e059c0018059000a4a2c0d44005800e059c0018059000a003c78d4005801a3cb402c8ea51e4e12e4003816b02ce09ac0b6800301c2034c195810b04320a640388775107a001450681771e563c7c31b9307145100367938011001a3c6a008c059000e059c001800f820a06a2006c0591d4a12e4003816702da000c069832b0216086431a80058b7206c2001c0591d4a001c012805b1e42008c792800d000612c42598f291e5a07cc0fe8f131e1e00145858f270b7218d2002c00d00b63c8400184b11e5207f478780070181000e02d8f2100b23a940018f17001a001478781fb1e3a01949a58f1900221dac89a8d1a800b008c792800f00b63c84032802500063c5c18280591d4a0a0c003816b06ce00443b59135223e094c12c8f19000a185c04793072152037c7918f1f064603d4796401180463c9402d8f2100b23a9401280031e2e0a0c03189a4801b008c792800f00b63c84032802500063c5c18280591d4a0a0c760806f1e32004478f803d00c634843b58089001a44d4791825309564d2c1b58f1c8023003c02d8f21004a000c78b830500b23a94760805707de00448ad8089131d004602d8f21086a1f1c02c8ea500ae0094760800f00063c5c182805b1e4212ac79180890f021e8414180dd00de3c640158f1d07ae4b041b383a5076e094c788801106ee06d2037c0231e4a003c02d8f21004a000c78b830500b23a941418ec100ae021c11689df26e2456c30b87d70ede018c78f83ef260e493c21e8f231e5a037434782c3078e468478e4063807a1caa011c00f00b63c84032802500063c5c18280591d4a0a0c7608057094a008c00b800901be0c8c78c808700c6456c4ef876f0c2e49e40a940638046016c7908065094a005c00480df0652018a011c05b1e42008c30b8e1680bb07bc789402380ba3c8c796805b1e421294032806f00c64d2c78c868f00063c5c116800f004a0c1402c8ea50506001c88b87c50f9a4574414880905861b0c1d286df09ae11942238553035e008a037c02500063c5c1828ec100ba3c8c04480591d4a003c02d8f21094a0a0c0fc40639e3a12940ff81f11e52130c789405d80b62652007c05b1e42003c796849b131d003e00780631e51003e01280031e2e0c1476080591d4a0a0c02e800f02ba3c7402d8f2100ca))) (q (ReplayFast.packedGroup 6 0xb04609439b8582313a1cbc2c11625020e160808286bb0b041ae438785824d2a1bbc2c1237d0dce16091ba86e30b04944436d85824aba06fc2c101bd00d6160803486d70b04839434d872631ca1a4cd7506fd0d0e16d92a68683432432b433d8b16160c58c4335a4c615d2197c39318d90cb61c98391147d0c9e3f0887320d6181415985df0d4d0c963b4882d0dd50c7e1ca8c7686270e446384311872a31aa01dc40d082a00ea187c0fb06a50c2e08f90e086134b4c71f871708aa00ac6f98574860f363c4868dba86070b0414d8d23006900ee160841f25c206f401d430187e2107a17dc39518e90b9638c82db85821912166c2c1296a4b2c165829a8587103428841cb858202c417e930106820d240f481cb099228ec22784ad089a0b0c08c8ce4858700bc165910c820b041418b835485830b044dc8395129d0b06a0f8975070a253a140c2811db905862f38160857f178432d860283c3014c0f042b58d4a1aac1918df4847b104ca2540ff81fe0674281851681d308f415a4097812e03a20e8ca131d36212475141cb811a037a04bc09703a2072c79742bd898e177215dc90f0d66244a157c795102e102214fd0730a290a7638c829b89e613c401a420d8bda08340794297807a12bc953410b80ea08640854295a0ea3a4c732852b1c750a4674285971cad0a3e5498cc885170e5465e42898bf60b343534285859e0bea141c5bb1d1d09fe29684fc84fb13cc092427981160bdc49a4275811e52ba139c5f90bf606ba138c119256109b67b9858b0b122ca2135c45704b7169c2ba42599262161c9684257890e51942404255859a17ec684424d859a08e205cc0b90cad08d65e78e44845f0b342fd823884530e4c51b421b89761bba10bc3ef0a2108468528dd4829b006c6fc4021806200840a6420d8da249da103d0db0a9108164678cc283ff461465041fd878e22ac8b287fd0e1232820fdcd5f0b0e2c520fcc58315f907de1058d2e83eb0e5464341d5a80607541d08b0683e707cc5258393170507ce1c8839d14e107be74689591d2107b62f686810c1d078e1518f6905ed074e1ca8a6a836b542463a41b383564b6a0d8c3c7076106be09e8145006903d632d80f483431c942e5419188a23aca083c109020d012e0c6804a81fb03f473d4189a8622e8a0c3c5b711ed06166c885971b3d05f6864947f090d03e607c928482f703e4a2f417986324d820bbc05107e211f420f41758ada431a0b9c715070105ae2c2888e82d3170c4ed855e82cf0cac25c86ee82cb165c40f41618bc217a440a415f8d6e03c20aec4eb19f9056e134823882af050c0d441558d1a1cea0a9c54521ed04de2c081ad112d04c68648480825f0f6c44f41238b1204c2090c133182d047e20d842100a2121a08dc11b1d421ae4751411b8d661adc74f411788a2103c244410789521be2081c1f303e2199a07bc0990b1a421417940f58bc2523c693862a81e71aac35283230db503c623786e880b71adc02d40bd8a1e02f2077c24f1d8d032e0658be5070a2f42076c6b7076a349c31640eb85ae08e2070c0530a1e436c0a540db86b60d92065cbd1019603aa067c1bb1a31032e0658bd1024e1d545fd875317fe033c0a18ae10b0e03843aa8bfb0cf62ff445587230d6e2c345fb40cf8ea62ffc3aa80db17f5032e398812701961d543a18bfb0a52151c0678bf481d70e4c52740e187222d9206dcbf5018e033e2c192c309c22fda065ca4f07262f4204fc37f07020c9404f40c98b1e5212063c65901922fd4065867b018e2ff2065cb6507222f42064cbeb1801031e35b8583111e4e9446985b9291d0316121886f0fe2074c30240c3878e45d2060c11b1b1902fe88a8750817b014c567842081730fec21a408980a24892043c1e7009e0792042c0cd044101fe15b8ada80fb1a549d183ae80e3013c05a406f80660b6416f8323248101b616782fc80d712ec374406789da150a032c6c92459018e20a851480c339042cb8e6880bf2ad4736405d8f7e17947c8405b8cb6178444e4059a5ae0fd4352405782764c9201ec2cf0d5500ee01a85fb05ae00ae22a86aa804b2d3c2c585871c4d008e01a90730fb9005e4a3888d1c4d004e240848901fa02ca008c9e10e95003e389837c801b11f45ab400ba6b24d6ca468dc6800f014462740058da61b6c25786aa800711f49c04001800a3c3c0098ac3001e3c5c00680051e1e0164752800b1e2605cc000800301c2001c78a803b0fd201a478c876b04661e4c00893471ded004e0078f17000a3c3c02c8ea500163c4c0b980010006038400380131e36042c1848303060e3cb478c8f1d002e08cc6fe80110ed646947884013801e3c5c00080051e1e000c0098f190fd23c52009c0131e3a003c78b800d000a3c3c02c8ea500163c4c0b9800301c2001c11980111ae63c42009c00302123c9400680051e1e0164752800b1e2605cc00080c9018a038418a8d171e5a01a43b58eef286500469b2892b2661003e0058001000e0c441858f1d1e32003c78881eb26c9003e0028f0f0006003402c8ea500163c4c0b980e101e5003602c8a1e8017000c02c8ea5020a3c6c3f280010006041478d83071e3a0c0c78c83091e5a0c1478b80c9018a001478780591d4a002c790800d0ed634540d085231e4e0644794400d8006016475280051e1e03840aa400b8002) (q (ReplayFast.packedGroup 6 0x1002311c9fd1b89188634790688c3f0a6414982871fb503c635980f080bf2ad402f461d99d6196c674461b8b1615f45a3405f9c9e167402f46199b32362c2958dae8c2f36646c593191b5d1096212891a8c234e0497d82bc8a4314846f2857b1bdd14ee2c2857f0b1a2cf21b6cd6f0fde360a12dc1bb14da096c14d836d010d135626a858d0a751816302858d0afe2b9a302cae30b02300a300c60115f615f457b46018b16160464945a190de22149f1889513ad167e0a185a087e313ac2cf83f10aed17d62c0857f164917a656b858117550c5e9808383062e3b0a2f3c3db0dd51776442807e8bb7020475c92df027a05141d545318e4214c495045d98c061c2c283452f89c214ba2ebc6fb1841175620181668ba7084c49545d18e6e00622e6c0f905fd0dce9e583731cd6037a2e5c0190eb1010647a80408a5b31bc2968c6c897f349433f84be8b7b2f542c18bda8b73468c92982fe89ab2bd42bf8afa836713540d989308b6f31742c18c5e8b63050c5f381af0b4b0b2c7244469868e11a22d0c21503d602ac99281530a8a16469f2851682d316440b4459f89d63074a42459b8d1218522ccca1b05f916560a3813f075515e6764839b147515d69778b7a82cf059c980456f86d60b2ca0945498a922c8a293c0290a4d055e2a28156859b40141664279811e09e22b6c31b216515ae27687dc82d315ec0b4452f8b06201a02ec6b900b9129667d892882a316340a8420f894a14ba104c2091472083c5a4453b8b02320a29ac5350a5a14ec53f453594fa14d46a24569a32e04c2131c263067e0aa22afc0a91cdd157617f82fd067e0b8224bd4fb0cad1176247845d262a125a2a9c33f055502b6056805484bf097c2a945579576161c51c44e5997a160c64c44258afa109209bc4e50b3a04da2a9c2cb04710e1e1c3836a84ff09fc707853b155915262bd8b248a83150457b858915e915062c5858d18fd14fe29f8b310b0e389229fc5830b162d32264c96d09910e1e165838689331eac24c45378156353a293c3b9058e037a249ce07159624147cd406180c2164c502443b8876124c6f643e98a2e4e041f445239aca32542c48c84870f097ca0941e9836e0ea40f483bf03ca049405285d928020e1a290c57f0b0a39a225fc34712be12fc17f451fa6020bfc0558ac68a3731ac2c68af2893b162c24e4503812a060227ec3af0c9d13ce02481ea84df4e1413744e383f22bdc2c38c9489a316148b081a081c7054c51e4095872a025426880e30cf9136601a8163027609f226bc29b0ae1134632f8c76893f127c6f785891c4113161b584c48993517428084258b1237a218cc18d02e509be137831905f1025604a842487430e541d040e38eae038a262c1af0ce1130e0328702897f03f425f43a18742298a25fd28501f6331a071d4930cb2109458788530e6e006400480e3175a34440d7803502c6130429484be8983068c0d28075044112fe212873700320e545798c7318de082c2cb8d2e81c71cdc1c7871d02da0d9c1ca8c6d18e6038c63744b38a161c62258c0090cb21854307841907550d7630a840f06b912be90c8b00847b2eb4209823d0c1a12b62f881ae8957133c26480de894f034c11044a5894a382c29a8a9c894b14ec2968aa889470f1c5d444a1872a326224fc5830b0a373a24ec1332585109621282fa89370e546534425884a197418f44998f62399a24bd485095a123a249c5891c3d123e2758e54891b0dac38c43e387c62dea23cc05103d507c6275871882b30dac9a0410f963a234a071c5830b2e22ac4609165278241dc425884703e2068407184e1284a043c292852702b2434447f447783260e02234c2cb05f1119e1e780de88c7112422bc5130a2210340d7444989da0dac0d784150a2d0eee2fb87170bea06bc289434986920eea044c4810112121a212c425161d111e71a8512884b111c3ab9493072a10941328659025a0f0c636806718de31cc39989a30b2e14c48ba88d910d21354579800922c60f4453783d982860f62212c39504ca1964639842518dd07e62c581f882af08540ab4447872a1d7c17d442589c2165c2988733084a003c1c083c3029e1a62212c71d0e6633fc32784250d5e14944279430888b0ebc67f427d837209f2221c5df22f510f61e18902887716142c18dcc886f0e546524433872a2bfa14ec3af053910c66068c50885f35e42028d88885b31b42be8c7088570cf458b833d0b0e3612205c4590d4906160c285930b3a364a0f0c1e101620fa2192c6b30649102610a81e5223a068a1fec6cf0da2037a16fd37905bd0fee1ce839114bd0cb61968b73073a297a1fcc39118e90fde2c28d7e87db0cfc1a280de87d7034411043e9a5ea144c277910d03d10f7e1ef8b7283c34bd4289851709de13b488681e087cb1154500416782ce3b221c5c38b070a0e4c53a438b989a0e2c52f43df84862d920f0c1e1083d0f6639e802287af05c495843d198e6161463543cb9b5a15ec6d143c5855a48c415543c185f20bf407d8354858335d459740678e2e019a05cc71701710a7e160829e84eb0b0413a429d85820a7214dc2c1053509ce160827282f30b040bc41af858206ba1d8c2c111c50ebe1608898875b0b04419406585820192003c2c1000d0056160801480470b0401143ab85824aea1d4c2c119e50e9e1608ac4874b) (ReplayFast.packedGroup 6 0x1ad20d1d395042a11e41d5839b09ae15dc2e785a703be0fb425781a285d31e2c39d88b120ee22cc44288b514da0ba4950436d8e6e001400c87590e6e001400c820f004e17b474b8c5921b6100c28182150f1618a423c873b024e0e6c45988b911624b5c07988410ed241dc35784b506060e9c28486c0841f083c20180050a060e841b6878905a61c7c24f879509410db6296852318b2436c201836d042a1e2c39d92a1116622e44588841110a1da483b85d10b1e1094802847909ad109621284c90d3d135e1cd84d68ba317442c4853920f1174639d88b120ee22e43b48d7d1d6e1d7a291c52d18b2033c201852300a601440f5821506d9148e92b871b0e7622cc45888b5110a223c83b82e887431744002436d8e6e0e82169d2a1072a148a107c7370302001400c82d30bda4a94201850306da083c1d0c3a1123e16243ca42d385a61cdc2f3c0050032200a169c0050a06524c62c90db0eae085416984790f1614b41cd873b25ae22e4357876925420e9e3b885e70849026e00d83a70135184610a8cdd0286054c2a284ef0a2e10640f5808b0c221bcc87c8635221a09742b740d181a209ba264c57d0b12300c26486b512d201fc69e41b7836e04ec0b1907b0249021e2f885ef0d9a021c09d803485d31ad417485591af511e60a084788eff184c2cd85f1075602ac2ae40878156021c17e82ff076e1dfa366c1e503d606dc320c0ab075508c61ca82308c53436c2f681eb03ca02ac97c841d25ae03cc1f984b517d10db63438c5921b61b3432080dd18ae03cc154807307350ba62c4836c85a713c43ed88f2800b524c39b87a70eb21e9c00285030a3609363c588ab20ee0e5463c8c7b0f020f6c98940058f2e1e9c0c08737254a3a5c61b85ed083210442628687005e097412687990c520b4c23680052582388c1bd804b0ce10b4e3cb8e97186e104420c84c5005e060495287370f4e1a1c12e862905a617b43cc83d506f649bca42858f05d2146e1ca851a8f4f140c3ab87a58f421e8e32e878e8f430e547b6465d872a19721dec39f077913561ca84d4895b106430a40718e3212b4289404f809e01c23cfc1ab03611e7698492ef035e15421f8c1bd07e1093612e824c8f372f4c64686a119111e6612e80ea8f2f1e2c2a085030a5a4a823cac88f11662f5c39d47938a5a4eda3c7c78b2541086e199821a8f171c8438f849a8f131cdc4064541872a15022cac7170b2a14523c3c61304de003a3c2c9e916ae12da3c1c4110a211e0635993a083b30d8c0ec44a589d612923bfc6130c2a352400747798a9606a23bac2cb02b11dce33a8e1485bb1ccc87382dd21220b7c06e80b88c9b066c3264771884a548c35a476f9ed231241be476b8e3a3cf2252c4a5079913fe1cb836b006a143c0f44231996e323464e8c79190213fc11847659412548c5ac465d9a1a31ca19ac455285e00f407984b5066914b61ca852c80db3a2c028806c89530ccc5b543c188aa50bc079865d0952095a133c6b70bce4d8a068d38504ce0f02038c64b00e203441704763a3ce07aa3afcbed1a7e2d2a3aec26902b61d269608e228e73022c0668abe82ab1c840aa41cf811603340e7472b811e022c06680d5039d1c462f98c308df3113c06f457f8df22d1c2bf8b288df316342c08dea89d313a487146f58af62b52379c36b0ce118d633887170c691bbe5b085871d211ba604184868dcf0b3c724457195de161c61c4189915641dc0c4429b853611442bb857103be484424346e598ce141a371cb5d0b1a37fa2b9ce551ab24c542b946e18e4a1c8c72946df87a6356a36ac0c31cc51b3612e82610c811b2e38b85f927711b2630393570bc23a7a363ce8b009e01b2361d0bf289d14d600d85348d8353d469846bf8702063415646bd88160c0c2d7c6c70b5d1a761e191128d1f1e5c007462780ca1a9a29ac02d08420772037c2db00de00d2088c69d0221102e313808f05b6102c01a427f964e34a443b420f8e6e14d4528827f041e2adc35b868e8d7742cc15446b59e6a15f42c48de48d63178431646ad896a03ca351c45100251a8635b8b4a8d3f14e45a58bef156e30422d0c4b90b411a7638b818a82e305c472f425996c209647484697a60e485495846958a22111c8cf46918b123cf2314c5ed047218a2347d0dd16951a360dc82da84bf17dc12f4109821249844c083528d17144c38a88e88d1312ac12b466f98ae0d4a324c6490c11191e3238514846701cc154400581ba034c002835304660aa2278c1bb09e211642bb466d80923182335cba11d3d14e629c8a5c8cd3160c6c344fb9152108c7ae887309f5197e2fc806f80de18f232ec0d101a61b6a326c049033a07aa18ec31d06a5086603a8219034d192e74182f88c37186c70e8581166519269ab81d086471aac19186a48c8f1c5c088836a891f05c424746458b0e378231fcbf90d4900c6018863e8c87064401c8034833306644ec8a0f0a5627aa320c2d9000918fe22c81be82bf1c8c0af463d88a61aaa1e6c3cd0ae518ee6db8dbd164e370a31cceab050e124a310d05b0c4240a2236d3fd01e511ae235846d1efd18de14b91fa8c6b1a1c30740a7814e0ff2319cdc71afe12ec6d94631819a03541a8462f9216540a15dc1cd057518a661b839b23c9001600286a686470c8c16c46278d4e1aa404882da8c4b014c2104401a6be))))) (q (q (q (ReplayFast.packedGroup 6 0xb2425584c2800f098c40185370602050c2ff800725de39346ec840a800f14dc04a878b0cba1cec4589077117221ec1a3800d0bfe0aac17f824f04ba0a7c6ec800700b21abc35880610e95098e00680950cba200c1a393b5116621bc1318d5527c6100c15885a10537223c1ca8bbe84c705c44018347001a098c27592d313a248442614263812a05c44018347001a16ac04d82b1055651ac12e813b06d60dd422b819d072a2bb4596413b81b214bc13089a2813701cc2c04021872a3222006cb0f0e6e00342e34015853600d2006c00d00420e642ff8737001a00840e5809b06220854992813b02820a9c05886830e6609941d785992602098c00a83410dd10c461cc8758854f0a9c98041cb8162050c0e58762801b008404a85ff001a167c29693b511660254091c52d0622048c5a14535872a31ac2c48c6c801b1cdc00684498cf21d621c3c26519f21ccc4d1807308920e1c1d64449828607841fec19512c50c060a185d2801b1cdc2ff86830eae0034169c78b012a0b4a006c0210bfe1cdc341853727960d1c3ab8143045e0a24130825d05f20bfc170836b053e2e944f4800d0df61bc42d584b706e50a2632e81430f1602546aa8b5508060aa40718517032a05ca117c6cb0de20a243528301053d064691a83fd0e21008639b85c7012a17fc11784490e6600840b880898a6a1e4c2a480890ad206441e7812c8ad30cfc132873313460aa403983af01ba04b2044c0950f2615242ff85350ad2020c22680888b331c4436886cf0ad3020c06f83ed0152042a010c44904ca1ccc4d18679045e1cdc2ff817102fe15a41a282a707da08843bc80210c4a1cbc6e9848a8ad308bc29684490cf205c42ff817f04ca1ccc4d182a900e60ebc2cc85690cad166604a86af0d3a04b22b4d0a70ad1112639b85ff0d061d5c117878b012a14b427192a0845f08bc399867904ca05c44018545052e0ca4047809101aa035c5f3923707aa10d400786568653151414b82650e660eec09680dd07aa097c224871881bb0374194937a854b09944b1422f8e6e17fc341875702e217fc39b8683068e1e2c04a865d072a1cec45988550b9e08bc152826104ba166463c8b552542100c5df85d70f39173e5f3859a845f02541a382a900ea01cc1178c7916aa4a842018bbf0b434c240cd92ee8b3723d44ad88fb12c2252c621895c83c7097415288f50322078c32181af0152058c110819e8b331604a3584528b0302bc0a2841500a9114e1b5845701b21c4c1bc8401006a06bc8eb819f094e4dbc96981c288031034920845308010366297816301b114be1b582e4845f51ac11783a186d6115c0ca837b17020e841ea44e5872a3304655852f1939059e3c587890e7622cc45c886f0ed20e5427285670caa160c201816719810b4e3c482d28acf327464c85d50ca9062e0c58e9901bd15261ca860089c70e5427145418e2a1c4c288823908060acc2e442b5805e09746284111898e044422a84eb056a1a341e6409b811a00b406a80d701360772029c4870916014c0f5430b88aa0c2a278c4f10cbd026e04d842087530b6c28191fb0751148e35686a4898f4b8c38b84c68a371554106421f9146087c51340f18d664c4c07885a111a5005600a94fb1475140e92086a705ae00d20a0c1410acd131ea178bbb1c7d014e029845308410ea626383a8849b09349e244d5960a162c64e44c98486421a263c2d7077112d603286a8807713ac01d90e0895f17a42c386f4893f127c2bd85811699127e73685871689123e247857b0b022ba2247cc250b0e2b9a205c065081510962cb886682e30e54002817118e9013e027859882e305c4188424d86be289a0b8c1710f4205c40c0809504990dc617f84a706e10db61548d5306f9093632e93b682e3146c5878181012a4edc294842502e20014126812d0786458c2c783d7072a31bc5518c70849b02543ab824c82e3146c5878181084a05c4a49836d072a02549db852918ee254c73c84030a22145c38b84ed0f3206ba1b6c73304ca04b41e1848e82e3001439b842502e213542c6836d03a9123e181876a82e310940c08395000a02549db852902e2316c6388af3026e31ba212c1810a820fce04a8792874f01d406f43a18642189a1b6c545091e4f3a181c6af0e2103ae2fd80ea806313ac01842e98a7615220adc5f702b50b0e2bd85f4857b17e431e429789da0b0a0f4c02f03d1038e67e80e2841b4014181419781ba083207fc19701fd0596392816480bb1c8c02e41c188060a7a036ce8b00da1b1c00e92ef03824b7207ec03d052e116a002c0051a4a2c3a07cc0f9250a03f415e4231898e526a107c181000a040458741df89d64d0205cc0d3267e02e2080cd390cea1dcc1328677055a040418e4005800a524a043c20f254100161d08087000a060439b81df0c2219720efc3a1010e00140c085030e6e18440ef420f872a1eba0efc78f072a0f42043c52d010e524a0d1c71313460eaa043c1a3000a060439b81df00321d642cd86130e26185461b8215272a021c3bf813b02c62edc4d14087a72a0854043861283bf0e84281878b0e7622e43b493b703be16245a141df872a1e6a0d1c52d29261cdc2f3836d18b2436c002820f0302140c39b8019042a11e43c5841d158e0e6c39d83f30d0e22cc45c884110aa1da4174855d034608c49db83a70d6e) (q (ReplayFast.packedGroup 6 0x17c7ba41c1985e30e4611847b175222ac1e183c721e22fc45af918a8363050c97a8547180103260a18007019214a428b92f5080607043a9847b036107060a192f50b56145c201851309da13bc38b871509be072427b816d04ee001c2ff836703822cdc20f874708f200dc0288213221a010c337821b043e0e8c57687f70f1a04e40008f7505d63de210dc5ab0f5e1484121877b0bc209fc391886d0ec2017c1b08f74838316ac4f0847b111e070444d8cd71986086c64740c9800e0a6c3a980c913c211ec44788d30586330c65693c107ba45d2161c753115221cc121932103ba3702064c75302864bbc2758403174a03240d8ce7918aa077466840c9858613ac062877b11a621b43fe82c91abe39440d883c70e4a06ac064874e859316146ef80c31a850a6e0a185ff053616ac16485470d3633f47268dd90e2e0dac3a3847900a2084c88680430cde061465742c9853616ac4f0847b111e21940e08cd71986314c64741c18bfe315412184031ff60704341429b82864bd497784eb0a8e100c14d8c5519ae0ccc31992fe85370a6c44d80c50587330c2c28c8e85370fdc74986332091001e19b8006843f090c62a8663043d0a2e17482c30c89098e35c85c8823b310461a8831183d031643780c5023a1dea003c00729250226357832680430eb41d7875c800f001c587400d872a12845ea86a11271001e00680950112001c296878b0e7622e43b4887b0eae098a003c089001a008400380950a5a4ed445988b90ed2099439985ff072a1d5c1458a9f0cfa0ccc824888f1c26245425c842d15e631e4278830a85170e5449c8bd516961abc359871118f10226006802101120254296878b0e7622cc1ca8c6d18e608b62c1888e82af131c22f40898e6e152c2968277012a1ccc13288030cf2404424193b51166223c04a852d276a22cc43787370a96001c1b384e308be0b74814822d223e1f143de839518f216dc15b93ab27c6011c124400d961e0b4c3ab800d0f16025432e873b1166001c0ab808908060a6c16981570042001c39b816904c209743ce84ab18410226459886f011218220b4d30925de066c15682a90dfe11d42454089916621bc2ff917f0caa1d9c2c3828a801b0b4c0ab8021012a1ccc13286791346003404481690a520b22169cb0f000e055c01087370bfe0b4c2a2819388c6097403c868301730aac15680b300ea144c9308e2281670aac156804b00ea49841bd40798a8a118c12e802f052e1ccc09683bb02d203740418a6f04ba258c399801f032602e493080b3055201e422542d385a6197404a878b0e7622e43b4887b04c717fc39b868304c50b4e0ab80210e6609944d181690cba0254164c395177e4eda0b4c4eb02d24d0c53781ae82d313ac03183ac82af0084003809502ae0b4c3ab865d16f21c8439d88b310de1cdc76c8143072a0e7c164816914b618242bd84030ae905a6390873b117621a445988550eae1cdc76c8143061e100c07192ef09be05a41f1430f8e7622cc437873716aa180c9508a990bbe15ec362942f07c50b4e0108157012a0a9c164c3950eae19743c5873b11660b241ca87570286100c9778c7318e215ec44742c98e7622cc3ff886f16aa19543018c79197a177c950857b196613ac1f292e1005632c463142a7828615ac39982650cf2019c2a189a30bee0f620abcb0f000e008440180038286151410a815302ae337423185170e2e01d420481eb0006117c16b86aa8513050c39981c104ca10544d18023075e056c096819308be0b720c9c15b06421e641ea402180420fcc29a80218042001c0b88087842a050c27981568043064c144878b0cba001c04a817102861cec010840325de021a144c00702e22c3c0eec1430cf20994156864d0d150086459886f0caa45fc30480210b0a30cc1218cbc83830994399814301c6145c38b84ed2106388c23b819501ba07ac18782a88327001c0e08171161e012639982651346012415481dd0512142c1d68479032615b41bd4289828643dc0d4856d1c4501260a1804900e619340f590f700f2420a0eec14301c6145c71184771ce649820e0c737000e17fc3418171161e050c09180730c9a164487b4123855a0ac41308353216639ca006c2970e660032003d493000e2c3a044c7330a8a0a5c006c3bb111609a42314007801a001c1328089068e0aaa044c0070e6609944d1800d0bfe200c0448215272a167c0918141075e33fc864919713c5048e40180890bfe167c29681228113200c0038733012a17fc0b8808902e209940068545052e0ca4347854280b709941c382ac800f001c3ab8b0f000e016c3c5800d012a17fc2cf828880b72c3c0b881c1011602440ee8487080612e433e805b063d07060b8878b001a02540e082898a5a4ed445c887b0ed2098e33e831f0d6e1ac407794e88217133405483450215070604d800d000e151414b84c504ba095415582ad06560704201867d063e18bc69682be8383144418c851682cf09842a94007a7962c3c0e08167068e4c040038789024702549da81231165059e0e080070f121e2c04a873b116622e43b482d3016213940b382630baa4bca131c8b90ed222cc43783950acd070600384e30f1202549db40078f160254131814310060d1c29b865d0e7622cc43780071aaa0a249f1825d0381001e1318803068e0c04006800727a6) (ReplayFast.packedGroup 6 0x426969942f0056274413a40d989d6018c2b592f503e2042412e8261006a17f442e80d882130e040ca82ad0dfa0aa202ec0cb000e00fc07e805d021204742a38731052e118c12e837d070254840c682a908ea46249bb80eb0a1904762ff8801001622ac83b82df1872312c611883118890426003803f0196017407e810903ba151c4e585170a26118c32c84031742433412e809d01d6458408e41dd8b5617fc4f0800b0d0603244548f8b080621cc28b852903ba4c845ae81f71d1907762ff800b06c60b7c5f14109893e20045df848f0e62090c13f83ca80bb03f42ff84eb03ba079402e85470e62272c231851103e2196412e84030bbe2e040078603031a0f0c43684a5055241dc44184750212121c21f81e11742047431d41e18bfe078431d862f0d2507862ff811d0d2616ec2c386b90ecd047663c8243023a311a02ec0fd03ba078402e41e584e60f020f0c5ff01fa1a0c0ee869709d6078438980b304ba06bc2068e2883c315c42ff80fd0d06002c0ee8145027a13ac17286d302360b747fe41dda5ea151c3ac40fd81fa07063ac81578a8e2cda079c5ff001604e2065c5ff007e055c2a38731139619640798145033606c40e085110e2e0dac12e8173031a22a43f082390552032c159832b043e0bbc635809915e507062ff90bf083d06c629d828a833713ac98483f51ac503ce2a38b37139619643a987310bfe4bd4676851709be1c5c2768403083e01cc0d484a708b603cc0cd8ba1219a39e463c82431881066e10d860482af00fc0038156827304e46e0415791fa22ac83b88a90fc236cc6ce8c7d1afe2c7c60091750132090c1ed82f2827322a4439932105ba300207ec67900ce1ccc13289a3055a01cc1d793430a8501762ff8683001604f40a281270166093c12e82610192100c984819b05620d4c02489d103564ac4106843f04b201746e040fb89da0892064c29b1cf2311205bc9271fe902b66618cad018631a2024c4eb079900fe01f85ff0092072c02dc1430a8e33f423181e1059629ca024c03f0602050c2ff80490a8e1a6c67e8b370ea64bd40f08e4d13d21c5c276836b09a616ac07e846101561b4c17f82fd096e0dda024c03f0286001c2ff80490b56278402d8759068e14dc17c80ad02ce2964158836b21ee06740f280b7068e16fa05bc3d515c902b61a382f90a6e050c11780ad05960b1c37d829f0de21e141b940ad828607847b482a925820b0a02dc5ff0892016a02cccad06b232e2024c03f0602050c2ff92f525de13ac6ec8e4d174a0124056816707aa07fc3ac83470a6e0be426b839b1ed209d402c40ada5de39346ec8683068e14dc17c822f09ae440c17040499d7a1d6201fc049007e19644e58007015a04e405b89e1019203ec6d981570e2e0ba41b54157828643dc28a8529080615ec45493c110e6044412186070bc23702088ccad07ba2ea207dc2a70511032632c89cb1b5102de0a180ad0cb2272c2ff84eb02ae09f41d681110015012601f86591396001c02481b10381012601f86591396001c02480b70e2e137c32c814308f6278406480430f320dac03982b102460cac37b86a50d4e10fc1599097099232e2064c0b70cb202741b58073055a099432c807305620cac23d88a90fc2050c2ff800b0696032402a809305ba0bca064c1430a160fa205bc14321ee145467e847b13c236cc29486592782080c32681eb08f202dc07d82b08093001c27580c900920f32064c14325ea151c6d940498356050c97a854709d62e94003804901920d6c69d404982864bd42a384eb174a06ac06481fd03ae17846e081dd009107fe16182ac83fb161416481ff1a8503266478cad18d216142cb81fc807f032401f813884c730e46118c2f17e215ec2514139800e0bac600403f8192001c09c803e844b1c5c38a8265025a039e06e83d4807f050c2b580ad007e117c1d2825d01d500fe056803f018b02741b5403f86160a9c17589e10286145401f840304c60a6c06288d303de15ec6ab80c31c8d02b60a18073082a02b204ec25d0e92504a01fc30b054e0bac4f085ab028611940e4827706ce14540318403053604ec389830f044a097411c82b3007e330c2bd8cb8807f090c3bd82f11fba3dd443a803f0fc60bb40738305013a1df4129430f8286018c09d87130a2a0c8c227909d08fa0ec418780df04c20e84488430f80ea295a09dc13b0e310c2e175828905bd0bae2a38cfd08c61c5c174c25d2826388c960879908bd0b7e2d585ff13c21a0c7fd82dd848631f209cc0c90bfe055c0888138848b1b546b5411182864bbc20a827d0046097415384eb25ea0444389824505ba441411c837b19161cfa13ec16304f90b760a192ef082a4bd42aa92b10046113412e83b104720aa489082c3832a0dea131cc7919a230141314245a85e16bc969411182864bbc20a84eb25ea15ac08887190bfa09741be838107aa065448841398192055c0a192ef082a4bd42a384eb039213dc0b68277000e17fc1b382890d060b0c38982d30da6046c7fe8f8f0486091409c83a30ff61e42169d2d308aa148a161c1430e3204ec16f86d3023640b47fe870f1f1d04ee2fd813a8537315473c8cd08193050c00380c9036207042a3869b19fa2cdc3a987310806137c3a381ab053622ac73c90f1185201842b0429b8b561ebc29085e10e463a041af836104fe))) (q (ReplayFast.packedGroup 6 0x1514005868300ba0f5c02785a701660ac413083a680bb15fc09c404f828a151498483d7083e169c85f80b306f20a840bc81a6807f17fc2a28265003a051409e83af0006077c01f804f00960a92027c265055100fe399823124c20c7471186950cad00762a280030eaa17fc0c9801c80631a0c12e80b8803b4f3c3aa85450a2e100c00185ff0afe007400580c8803b19c427687170e2a151428b8265025a107c06e80730d7606a2001c003010d004e009805d0ea600740318031009e04f40a2803f000e01d41a3806d015a09c42069211184101b6321825d03660aa4389804b04720dec032c2c507a901860d7825d055a012c1c0405d802600740318031009e00fc3ac85470e62272c231865904ba0e041be818d07860aa41f691890b4a4c240f8844d0806177c958858f0c0621b483b862f0ea1013e139806509da1002018c063003a004c01f800700ba00c4003875311fa22ac83b8347028a013c030827113c237044ac8dc480c3274405a82fe809f01b4027845c80631d4c032813d028a00cc01886bd0dcd00c6018806c80bb001c01f8013003a018c03081450bfe02a402e85470e62066c2d285b106d642fc288405d8da60172054c007007e004c00e806300c204f40548731018a013e019804e818b05140d7809d26f2192a054c8fd00da046c27581bf087e132c6e24061827a0514139806500c24a7c31b834280c313b40198031036201b42a389cb0cb21444201839b0d4a1abc4548e7910e6018430187051ab5019612a81ae80c7004c00e8145027a0ebc02c82650e6607041a3867901f6150c3298d01042d0166399825f091900760098059003a15ac031806525de145446f84ef015e00d4056809c80cb018c00980591d7a00742b58439007e001c3a983470bfe105403280ad005e13bc42e90ed08c616ac40089e10e3214a408c80a90e36001c3a988ab118241dc43481ef0b8612e4975870281531bec3788487096e02a42338526815b11a401a4065800e01643a98063003a004c75e803f00ca01d640089e11b8208dc6e2406580260d1c01f92f500ca0d1c52c816705c20be2032c41503c60aa40ca837b07aa441419092b108fa0bda031c01d0ad6004c02c8347007e17fc032841500ea018c12a803506d605a203ac2cf050a02a40bb84b480c713ac0318108803b004c02c8ebd0ea600fc00388fd003a22a4455888920ee01d49778dc100da028e2ac8dc480eb23f41a384031a6e196473c866a803b004c02c8ebd0ea600fc003834700ea4bbc00e806d059e0efc142952102f649cc0cf406d9b3a2c7c6d481371a75007600e807300da0ac40e2865913c216ac47e8dc11156178483b8a27015a0d8c7af8b1f1b5206b469d407591fa17fc6ec8e4d00ea0b6c01a839b007a1a9401886af13c2062203ac0511a9d016600980590eb2151c28b851308c61054037c25d0ade0272032c09b04aa191a031c71302750166009803f000e17fc26981c100b21b4c031854725ea33b42d584ed0a2e107c3c2807300a206940d482ff07d608aa031c6d30bfe0176269800b0d06046c319906480b317fc3ac854725ea33b438b84ed0a2e11b420f84a700e606a2009c0cb007e001c07e805d0ea603642d5880100b2049c031806502320514009840d035e09743a984030192196403787130d7d01be3a98403081a03240d7865904ba08e415682d100ea1a22032c801115641dc45187f313c205cc056836501b61c245b38d5a80c701640a280cb01fa09cc0318799035e0dac200406380b204f40a280d9019601743a98007007e05cc037809d027a0514037825d04e603f40318511031e0dec60489d509161bec3808d0080c709743a9840302e90166003805d0ea6032c01f80fd01b2278440085ab00b222ac460907710d207bc031811900ca028c28b84810a524ada051c75308061054064836b0cb2097415682ab0f862f7a032c9e1115641dc0f788c110d222a443985150a26100c29486c90b8a028c0888cb880c720044608869115641dc45487e110e615ac4f0824502e6098c9ab84030a2e237c29480930b8a0f84179405980ba032c062806300b21c5c3cc836a80b3032c02e80c500c6001c3a9803f01fa03644f088010b561454289852900ca177c38982db02c6475c1bf81ab078601640518f7506c2075c5778c39041629541ab40a384863002032c403000e1d4c4008753000e019403a834b056219640644063882a018c38b8065099e028c24540658c4e019416a86f90d49031606c805d0ea6032c003803f023a05cc062856b023a1d4c07e89e10b56119427b816d0a2a144c09d84030e26070c12e8261006a114c7ba810d0f8606747a180e51f7d070e3a98169006a05d640082390566098c06490870cb23b1a0b9c8011156098c83b8243015905a60e191d6823b01cc20a8063003e1c5c31f844f00aa028c08e908f0d4e1bdc37882b0823b05cc488924281b3032c02e803f01b204740b4827102ea2744206845113aa12220b4c13d028a190c12e81690a1e12920d9c37d262a4414a42411d89d609cc08440d989d601743a980cb000e00fc07e85ff25ea15ac977852908060364389810902ea047445488ab118236cc43990770f6621a436480ad04860d8c0d98aee823b15c417a86ef03f6090c08e935682eb09c44e88049242205d412b411d90da1ff41ad82b71561) (q (ReplayFast.packedGroup 6 0x14e6c780530b16162458f8d7f042a02c466a406380261d5c01e80790026000c3aa800700c603ca053c5ff060e0302031c0070eaa363c2ff800b0186162c6bf8053163e085422f814109e206ec0db826b0751014e6c7857d1b5100f6009875700f2014c12f812d079e0f0c39982651346004c3aa8003000e363c031803d0216166404180a718fa17fc451884300e6074458f813301b6100c6e38481087e203a06dc5070dca137c0c540739152371c1928dc4807b001c009875518fa004c3aa80070bfe000c183873304ca268c09683cf1b1e018c12f80db0cb222a44518873108600f43248363055a1b94039829c807b17cc01e90c919fd018e12f858b00c6020c58f80a7842a05042bc4063867209b40dd825b25ba0ffc864849680a7004c3ab8079025a0f0c00987550006001c2ff8d8f00a6031405388ab20ee018c6e38d9d0e4a2ea498991651b52037c0e840638bfe228c42187f3060e018c29480f1024e04cc58f82151ced03c62838d6109c214f2053c3c3014e367460087251752303c8b28da91b8a037e2c78308814f17fc18380da80a7001c00180130eaa1ccc1328079025a363c1e789a30bfe162c0648083163e085422f81410be6014c0538502819316246bf40c38b121014064407980261d5c03c40c18bfe002c061407980f2004c3aa8007018231f469d8dc11b8e0f1c1ad87230bc21adc55b8f3d11a621bc45284f9057d030e73c80db19a1030600987550006030a03cc0130eae1ccc13289a3002601e43aa8003000e294c06f86591a7631f46ce83c706b61c9427080c11e7a110c84940c18eaa162c2c48b1f1afe085405881410182111206fc0070006004c03c8a530eaa09943998d3b1b3a371c1e3872501be3cf435786b30e22371206fc7551b3a1c9413287330b1235fc07885991b89036e86688a306c621c442185d880f3004c3ab80130eaa001c03c8c7c818b1d5463e4079800e004c3aa85ff00f2002c6e38d3b14aa02a66e08c01078e1adc03a4079800e004c3aa8d9d000e000c00980790eaa363c69d800700261d5439282650e6630041e380db1b8a17cc06286590c9e02a435786911afd031612180c481b7090c1ad840726f903161e38b9d00ea0c0c6e240798eaa371a03ac46f169500c6269841b0a9600c200ec10f0341004e00987530006001c1c780790006004c3a980c2802701d400e84030026000c06d80fb01be01640628dad1b2631cc2f084e10e521adc072857d067a367c05889e31d924f6c21f84b90eee36ba02cc583021a22a4455865b00b1037e6c2840308ca03f46c48d81133e31b44cd80de81fb36246c0842b0b2e3b2425c8e3081f703ec0018d8c81b7000c03a80db01fa1cc408381111b5a31cc5fd824304fd04462c188a910e60434a6489bd0b062c82086c5831b2e0426295806c820f000c03a8d8501fa36246c08c6d17ea090ca648b1110d903d62cb80f481fb363407dcd9b1b6203e6295806081b701d400180da81cb178412640df8cb617843948a27008e08ec1af93c509ce13a206dc0070bfe371c00580c31b6637042c1805c81b322a40978f3c8187001c6c740b59c1e32747128c151a9a38dc061835b056e234c3ff8ab080f336cc6ce80618b0601b200ec75900f2018400e80d9018a02d46d640d98b06546c460884701b213846cb40d98b0614042958d96803b000c3ac807900c20072065c597161245d2062c65b1b59007600e85831b610306864817d091102e615582ad00e60ebc27e888b0ca6041c1f78130815317cc32f888a80f3000c03a8d8d00f202a471080b5857e02b6436886f20ee226c13340a99b023624418915f057d01e632d8d8880eb01843ac406d8e4a165c4f98bc880c7108c1b184fa809f1adc26840138006013c00980c100c210bc32d8b7100bb22a445580598ed241dc1334013809e000c0308b710bfe007402c90cd00ba14a400940598bfe22a4451951b10e6210c02c805d0a5236247c38c7680b3228c42188a910e6546c301870b00c63624283836300b1018e301870b0a02362200ec5ff1152228c43988431b7e195402e85290039018659b867b04ca0ff4156404f8bfe000c00383070836134c319804f0d06002c827404f800e17fc001854b009d017632c82e70015016659f8cbc809f134c20d8b3700630c1c1c78633209500766c68f8718f5004e454887309f6181c2f08d888007004c3ab8013000e000c00e809b0a8a0a5c231825504ba17fc2cf875506521b4c08d800b0d0610e482b9069055a01bc3388061009615047cb851d1cc500760038013000600743aa85450bfe167c0058683009e051402e81af06d601642888403055600c413085450a220f5c2d390bf01be0de410c405d80663934534806080b317fc005836b0a22100c02c80318afe00c202cc3d70b4e0fb2027c545279e145c2bf8403006339e46e0401d8a8a17fc13283bb0b3e0074018814500b2077c07d851101f20bfa018c5450ce2145c2768233083d00763aa85ff0b3e15141dd82650e660cac1a2801d028a01640ef80fb0afe22a4288869510e61da42018cff0cae196435793e30dd60644751401d86561d542ff859f0a8a099433893cf0a2e1a2c711857f24a60f0c0d4820323e1000e009801d0bfe000c03c87550a8a00c4231401d800e0074009403f96c61634701401d807e1d5400e80030bfe) (ReplayFast.packedGroup 6 0x7e0018015003e1d5406a80cd11ea151c3a98be719f20d5401980211182216c1c8859a806723d4004891d1a3e12bc10f401f8eaa00cc0018015019a006c03b808b0052023400f814b04461ce406d809705263aaa00fc033002a035c00185ff11ea007c3a985ad01aa0334048808b011e1cac0f9835501ca4eb47cf83311996156c7f54033802a000c48e839311cd00563aa8015018d00861c88bbe802b1d4c00a401f8076039a00ac0330b0600540838033000603c200ac731013e1d0c0018021006600542ff80cb003e00cc00185ff072203045df40cb8b0e15ec065801f8286007a065cad5018303a4342409f8066000c00a8547021e03c201dc39101d5005601985830006032c00181f3013e00cc2bd85850e62037c07f8391018203ac2758a6f002a0e7453040158bfe00ec00a8c7881d70e7453340df800600cc2c380df0af6161401087310bfe039c2758ba501d600ec18b40eb94820e4c5ba40e7948a0e4c5bd409f8066160c001809f01970fec0658b76813f1cc4001803301fa13ac024809e81bf036c515839315a1037698c83dd13a5031e001811c806700cc001811d018e000c06e80eb0a562e2a06ec003171100ce398802101be151c2ff8003003e1d4c3a1868501d20eec0a18033028a0562019c731006609a42d280e706f9007e2a387530e621d0c34283bb01d233b428b84ef09da03cc00f82691c9a0df406e83d50eea153c180835527a503ce1b58051009a0bfc17e81050351032e1c98a4281830e745324021818200843a9808980061cc41a781110e860224065811907222cfc48385bc819703c45c7408981120474063c0cb07222cfa044c659023a223c56c80f3113618644548b97018e02245a54111822204765c78119872231ca088c52901e6032c087c583020f0e4463640ff8cca03ee1c88c7a81970e44447886511a6032c63740f381d603c62c18b8881d701b45c540b7815a4c82010c0df0bfe1cc42a3874300061d4c34280e9069e03042d58021016e0e445768cc117b60ccc7f540b78b560d3c5b68ba717562ef4199859d1fd5008606f85ff0e62151c3a180030ea61a1407485ab069e0304010857b01d616d47f580b709522eca075c5ab069e3fa47fb805f0666334a010c0df0bfe1cc42a3874300061d4c34286590182289c8668ad911461c3420187f30a22145c27784ed024e05140d78365004209a40758c78816f014c10880ff016d030600180c081d3151c1dd84eb1ac503961ce83911499037e1fd8003147e0e4c5b940db873a0e4451640c38e461c9470540c187be08fc1208bd0817b17fc074823f051a0a4c1208bd90b263be2029cfeb05323b7a011c02300a5020e7de82871da9014e30f82811db5008e146827b05263b82001c0030046061c3aa87530006008c014801b019a088c9c881490bfe035c048808b005a136c029842111c2121423580a680a7014c01188f50179014e01180910ea6035c06a808f246a1b6c354403d9136234c1334023807a1d54041803d0046014c05ec753000602f407e81850c5e1b7a05ec7530006099459b867b0a52019c05e80c1072631e4576898501e22ebc65140c187261ebc5df873d078902f600180fb00062a9459b85290ea62a2444788d32782047c1ee806d0ea21acc5564023807a008c029c7530006153459b80e501e5008e01e800300920a9406f87530106008c1a6805307262af2029c0bd00a6223c469889b04ce041a05ec06d0221008e1a685ff00061d4c39882b500460124152805301820e4c63c801518dd014e32d80c2809335d402440158d660684469886f11f24f8c2018014804713ac07885850b0e043c06d80530e7a005405e80230372012206fc03d0ea6000c08c854d166e037c0794119807a1d4c0018083023204745478a89150a1c942cb8d5c823f01b4555411d89d6000c5478a89150a297c2f186b30b0e1c942cb81a114624f844698ba5087e1ffc53d879f0aed005697784eb0e7a04fc00a411980062a42088c3931955043e1c98c8c81b70e4c5824083807a1d5406d803d0ea6000c04180e4820f0e4c0368ca681cb000c06f80e500b20d32078c393198103961c98c7a81bf2a4402c8a8881b700f43aa8003007a020c3a980f301e2036c07e80e500061d4c06d80df01fb03ec07e857b069903f61c98c7081f72a1c2bd8a8881e7000c1978a8281e3000c01e80830ea61cc42ff803b0182036c06f80e5872631bc63d8b2118e5037e5428a8916422a42053c0a718d5036e54680c3872631da060c3d1014e16141c98a88814f0e4c540403b89d64b4c97089d11aea42d41bf803b2209020e39882650be610c203cc7250b3a15f46ad4073995a0e4c5574063840a161c2bd81d51592158a029c297072e10540a38516807b000c2e3401380260e4c6618583193d004e56085831541000e00187550079000e0018be7000600f43a98007002626dc02989a700b22682029c003000e004c01e87530012035c06a8091011e17fc47a8547139648dc1ea817f19f21aa4020814d12de22ac28885e121e2137c7118a270b36039415182430e5209e201ec003000e26ea009c0d701aa0244016808f04ca26ec3a9867b086a48dc328400b9b3a376c6e2400380261d5c0098755007a17fc005807900c6000c0038d8f00a6029c0858073059e4a7c15e83cf08ce020c227811f0901)))) (q (q (ReplayFast.packedGroup 6 0x55418a8495108212f40818113133900c60298049002e000c1c78031012a365421d8dab00961092029c0031b72000c6ca80031b56012400b805b166e14a4029405b8b2e000c00b804b009210ec6da8d870a560222029c0030876012c5da8164809712ec6bb4049800606d400b801502ae272c2a38659000601246dc8db509321adca4788d70ed236ac0358d76809313ac223819a8067000c01940178006005c019c7550369005e0018db9002e000c0da4017800636540018dab001a005c00a805b00661194001872518ea26ac4d48db51b0e1adc41885830a56138406e801d11a604a409a8361014d010e21b8e5880571cb474340178eb2005c01540338e62099433d89a3017100ae0018dab1b2a361ca4880dc802f1cc400680150136151c231825d00de144c1be83810a224de402582f905fa462423e85a52562163c398837d0786055c00186e10e9e236c4088dab0e62000c58d820b06d9005605e8759001a00ec00a87310d02545400b82b50c1e1d0c0b385ef01c2153416084191a1e13fc1ea40158056005400685c709a6349439886812a2a07b415a860f0e861b4c69b85ef0a9a0d1420c9285006a15741a483f108ce16ac3c2402b802a171c00bc7310d0254543a184130a99005600180530106082401980150006020c39280530b2e0a3c1ab85c50786218c83b8831025a248a00ac5331515003600b8b0f002a1d5c03c8017041e005c00a80c100f2010c024852d00fa003404380a3005602a463c80950306255433e40a9872a005a051c57d0a5a02549da88b120ee22e43b48395196e099c6594087812a1e3a024c049010d010e00b804302e1027e2a284c506d61e0a021c0790182005c04a801500fa01fc006852d276a22e43b488b3276e384c2a4804300ce02661ca84d480cf1d941ed8066801b14b404a93b511721da4006407f8a8a08d203cc09f002d019e37589150d6e2d62024c143082638e200bc017002a00fe3aa8734802f02d403f8101002e031400a4017807e005403f87551b8e1d546e087551b3a1d543928a95002e01246c78d7f0d6e162403c8f3d1b520f0c1e389031a7501261368d8f163e35fc3a286b71e7a1ed41ee8150802f2a543aa87250092363c35b84e100f236a401580670cb2214c0678dc50bca34ec4e7801680cf02a403a843d1a7501263928d8f163e1adc2c58e1300f222ac79e88d31b52220c1e38043014634ea015c5ed08aa00ac1698523032e52dc04e82d8807f00543ab80150eaa31f403f803f0cea019c5cf403f802a1d5403f80c10a8a08d404380990afe00fc27593cf00924c2422387130e361044262825d047202cc32c86e3056600f435b888515b6030c2c68aef16c201d416b83c71629030e6038e0100ea0b5c60c40999b8222ac83b87450f6a2c7c6008dc71afe0ccc1da809901ee0f740ec40c1802a02f63aa85c6816b1d5c00a407f800600543aa8dba808717b41e040179a7601fc6e24015802e005439a40178086005c1ca8c72808702d400b80950cba4ed4459888f0b06010c5a140b5802e027e00182fa802f005404f8db28027004c00b409f817a00540018dbb016a171c0018dbb1b3a00640368529013e0e3a05ac57b0b06161405a40bd802a02f46e380c102023702060cd9d1642013c2bd8583016b35fc6d480b51b1d02f600a8025800636ea009c025199a004c33f885303b6324426c40b589d608d4209855116de4bbc071879d028a1a8a04fc67f10a634445d68035035e058c2604043802a010c107407d8cea17ac6488542808708d42ed8550802b010c08e80150ea603ec5cb401580860054398807d013e15ec2c180b5020e151c0248312816b1cc45c48b8d0a8e012204fc04300fa19cc04f839118ee198402e409f97262c845c5407d8086000c038c3f9172101262759309082201c2021c0150ea61cc402486810ce6272c3a18529013e364c5fd8d8518e636b46d884e10d6e127458c92a5008636bc03e8d34813f00540248681139619cc3a9809f0b0602d42158d8117ea362495288311b16010c46985dd1a6102d62c1853f254a010c05a409f8e62012434087430a521d4c04f806d1b35029e0b088a4813f0054024868113961cc433980a707a6027a053c10d1b11027e35b8b211e7a0f0c1e38d33254a11ca044c5c32636523a024c003009236ac00186690006361c0848d948093000c6d58015000601242bd85871b42057458d4049802a055c00187531b7236d45908d94802b0cb43a98049007600543988681100901f62f282b706b60f1c03e40158e621a043a180150b2a106420980e10cda048a041cca507262a9a024c04900ef0d345444049865a00ec34082e70a9a012401d868105ce14a439880150e2e17b45a9805f037a12b41d5404980761a04173854d0d020b9c29480150092017e02f8bbf0af6161c114405f80be01b451a405fa78201dc02f40498092343c4ab8b80802b1a0417380150c1901de15c80a708261852029ccbb07262aea019c58700662bfa01dc00318ea0e4c54540338726155a010c08304f60a4c76b401f9eba030c29c8f3c802b1cc4259400788b2148c28d4003802a001c63e8391000600540038b98802b1d4c00f801500061d5439580390041007e3a9801f0bfe000c00a875501aa03341aa872b1a3e4eb4044402181ae16a400d80cd00f618c405e818500a5) (q (ReplayFast.packedGroup 6 0x600480cd0116023410e88e11ee200047c782bb1ec10016002803f000a1cd40038673000e002c00786150b96003c00b8007000a1d4c972800b002a0044006831b06aa084c23c81a31ac500360068007001e005c39887430a8e147c0054015801a00143a980d0801f001c0058005003e008400b816d001a001c00581c9000a0b8c39887530e82003c012831b1a960d54a0b949501a6084c05291091812274401384f50c5e04740c2801520c617047ec4025802e1cc40028021001a001c0058753001e2dbc61689a30c26190417f400f8c1603444d1800f06360d541ea83010426274436184790599003e98082ff05f202ac19083d50596003c92b4021800e002c0028011003f006434340159e1622f47aa40118ea61cc4006800501a20df2007c41108320042005c00500161d4c39a400b801a002c00a873304d2003c0ad4015801600340038853000a1a1c39880d117ba003e1be82cb00c9002e0028007001e1ccc0058bf30e69002e0058007001e19cc2a540138db22792005c0070016005a007c7590e6200340028007003e004c3a18021001e0df41e780152346525417f4015801a00140038015003e1cc400987430042003c1be83cf002e268c00583c31656184c61b85df0c5e00940d481270e5e185c17e82b32739009645b837080434e146a482f880271cc4002800f004a0e040078731000a0034012837d079e0f0c0038017003e002c0a78163032a063c010805501420d540118012804b4e1461683b8801f00340028007003e09bc3988613186e003c3b7918905f100861d58a2e803f0054398800d000a001c00b800b040e007c3a185b9035222dc2e6401f801a001400380170016005486d873124ae0344028804d07020df423b82fd029e4d94103816d05c6000c1b38037003e2b4c010839107ba2bdc57e869915f1007e31c8eab0926025c113824b0f761ef489a876d04a602ec0344015801a001400380170e62007c00a80110bde184a00ac0af002a0bfc245831b282d007e20784170021002e00587590a8e33b42888411035d005e002832c802b2dbc3c3401397122e2c34c8b8e802300d40b189a3185a0dfa005c7171d2a0daa003c00300e200160038757001602540068007068e1d4c008895f0cfe00142af9301082614b42a5903504420f847e940118016001c3a9800d000600440e9802b0b0616142c386ed03ea072c21940118016000c003875300860254298802a8017001c3ab800d000e0d1c3a9800b10b2257c33f8d6d18360bfc38b85ef0be20aac7b48051006a0c3468783b7024a00540088013035e018a00ac1270126100c0398e5119e204f459d8e11079a082c0e393d08023002c003800d10b217c44af834705fe01442f78035183619fc1558d6d1ed20c3468783b70ea6004400c84be8023257c20188590e2e0d1c17f867f1a4a104c23f83cd0e061abc008400b800e1d4c01240078016003400a80171a4a007c00380050bb600bc0858939014600cc04c400b802a003400f80171a4a001c3c58095000a176c296802f0e7622c483b88b90ed2002c08580310942162c051806700670854058930100a6079c0a08117067e00d40dd809d031500c604a8266805f005c6928015000e00142ed852d010d002e00a800d002e001c00285db003e14b4692878b012a09542f68c3712d6100c20780350e76058c02988b311720cd4420887b0a92002c9f8852d0f160254005849b2a461adc1e1837b049e18b4385850114f1002ea128b42800f007c3aa8dc7002a003400f80171a4a00bc003800b0eaa046c01880c91b1d00c63aa8a551b1e15f42c58da9163e0854058838303ce0acc0d581bb076634ea005c007003e1d5401780171a4a367400586150cb200ca005c6d30236295420189e90062188c6e085e51b1e138463e800b212614641af8ff2800f00bc00a801f0eaa003400b8d2504aa30dc02585ed00ae09b419c821508f2001c20e40578bda25ac207803500a60cd430d4053842a015a025c01f0eaa005c95286591a4a00ce02e8dc0805f0054006801f0eaa005c2a2807f00661fd420c8411013e342c165806f02a619c42b9857f002e349400f80150a8a1fd43aa8a55001a00cc3aa8d250236106404f802f09620362019c2550bda3a5404f40318256363a008ca55071e00444698b1d1b1d007e3ac800d002e349400a87310d0254540f6860f13961d0c0b385df0a52007c563805105fa0acc5b884030062366c095806d1c4900c65b88403006236040198e5b0d664e72019c04b1b2635c41ee82b880632dc4392803109c250943db8845111238cc63c8361084500c65b88032803f17bc2ef871708060d7420b81631a1e0f0c294800d003e00c47278e5d1cc232ac70785830e461ae43a688d310821404284812112da049c59c92ed07a900c63928d8d006220fc83b917505061d32018c4e10a525094282853f024e07a418b401f878600c46c0804b1cb6392c3598583003e1c1c79e404b876a364c11688d280931c8c076403187861c9401888d31082012402584e10a0a2294093836123ae07e45e581bb07a9012e6c2842b159a2e9418b40498062234c4209425006701b46c240318e4a45d41da93131d11005e0198017002a05b40018367009210ec02980311d0a395c50a8df71d3a0a5471680950e3a1cec27082911466199c459886709ba) (ReplayFast.packedGroup 4 0x165c05f80ef009100360008c4d071a31f4006875518e500360008c4d071a31f41c48b730d020e2c4a985b3001a160c1e8823d18d900360008c4d07122dcc692847118ed002e07c80048013000486085290a8e33840308004800f0004677838518f500166378001070a338a001c4e10e46160c2cb852b0342007440588d311aa2364420884d10d24c7c29285c5008a05bc21382ae800300040028755002d0006002800100061d4c00a4003800a000c3a980111a7200143a980070006004474b867f01ae035436e81991d2e0024048808b011e02342a580190c423ee47a98085121e07347e94007800a000c3a9801111ea020400280030ea60044004801917ce1e9400540018002001406b80d5005a000c006800f1d2e005421a8013000a000400680cd01aa006c03d808f039e001a00ac3bd0881003e4b28391124900360078005001a005400bc33713750056002802d003605fc20e9514801f00140168003001e1ccc1328157002217ac33a888a802325941ca8a16801f00140068081001e001402080090f4626ea007c6811395003600280031359002e4cb89eb122e04dc4fd4001800a00ec0c38673065a001401d8e9701aa061c3a980d70dae00a400d86810eaa30fc173803902920004294805f00ed001e06680d701aa4fac49083510045))) (q (ReplayFast.packedGroup 3 0xe2c3aa8ce712ee25cc2ff800919d6187439185e1016e02b401e800500b20d7c11d8247057e22940b580f5084e13a2007c00114ed0036005865900020e2c1c28391170a1a0433d8ce919d61c8c2f080b7015a00f432a805d06be100c45284df09f21594670400b800225344a88c4d07120e345b98c7d07921c9c0068c750016196433d8c770d6e510c2f08b2702be02b432a807511aa235c46d8049008e21e43b4836906de089c12882490c561bac44987bb07ce12441f0833b103621ac3ad84290b460454100400b800231341c48b73071a31f41e4838b0eaa31cc0078547001631b2007d0c118ee001435b85e10cb6) (q (ReplayFast.packedGroup 1 0x31f2001c753000e002c007800d00020e2c1c2875519ce00440028003001233aa001c6b7009e33a44bc8cdf000608f467040118002002c1c2800f001a) (ReplayFast.packedGroup 0 0xc0008181001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41259 : (runProg 6 (evenMask 217) (s41259,get4 s41259 0) p41259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h58 h63 h64 h79 h82 h89 h94 h100 h107 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u90 := (R (R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94) u122 122)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41259 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7577,(R u1 Z4 1)⟩,⟨Z728,Z4654,Z728,Z728⟩,⟨Z1706,(R (R Z5256 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2576,Z5748,Z2576,Z2576⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u28 Z975 28),(R (R Z4838 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5364 u90 90) u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2707,Z5835,Z2707,Z2707⟩⟩,⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z4947 u90 90),Z1129,Z1129⟩,⟨(R Z2157 u58 58),Z5471,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u128 Z2924 128),Z6866,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u28 Z560 28),Z4342,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z5084 u90 90),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u62 Z2358 62),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,Z7147,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,Z7672,(R u65 Z23 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z4712,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1762 u100 100),(R Z5282 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z5769,Z2623,Z2623⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1002,Z4866,Z1002,Z1002⟩,⟨(R u7 Z1997 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z5866,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4144 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2206,Z5495,Z2206,Z2206⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z594,(R (R Z4476 u36 36) u100 100),Z594,Z594⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5151,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u63 Z2418 63),(R (R Z5681 u36 36) u100 100),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3443,(R Z7309 u82 82),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7786,(R u1 Z41 1)⟩,⟨Z879,Z4757,Z879,Z879⟩,⟨Z1879,Z5303,Z1879,Z1879⟩,⟨Z2652,(R Z5791 u107 107),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3873,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1047,Z4887,Z1047,Z1047⟩,⟨(R Z2053 u36 36),(R Z5400 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2843 63),Z6756,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z477,Z4240,Z477,Z477⟩,⟨Z1212,Z5031,Z1212,Z1212⟩,⟨(R Z2267 u36 36),Z5538,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u128 Z3114 128),(R Z6953 u82 82),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R Z647 u79 79),Z4528,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5179,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2472,(R (R Z5700 u36 36) u100 100),Z2472,Z2472⟩,⟨Z3495,Z7419,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,Z7843,(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,(R Z4788 u90 90),Z948,Z948⟩,⟨Z1922,(R Z5334 u90 90),Z1922,Z1922⟩,⟨Z2673,(R Z5811 u107 107),Z2673,Z2673⟩⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,⟨Z1075,(R (R Z4925 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u57 Z2086 57),(R (R Z5444 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,Z6807,Z2884,Z2884⟩⟩,⟨⟨Z519,(R Z4288 u90 90),Z519,Z519⟩,⟨(R u28 Z1291 28),Z5052,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2318 u61 61),Z5572,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4606 u107 107),Z689,Z689⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5204 u90 90),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2509 57),Z5725,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z7505 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7613,(R u1 Z11 1)⟩,⟨(R u32 Z770 32),Z4662,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1735 u36 36),(R Z5268 u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5755 u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z979 28),(R (R Z4842 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5368 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2718 u100 100),Z5843,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u71 Z370 71),Z4096,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z4963,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u58 58),(R Z5477 u107 107),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z2941 57),Z6878,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4388 u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5128 u36 36) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u62 Z2365 62),(R (R Z5667 u36 36) u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,Z7167,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,Z7683,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),Z4724,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),Z5287,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2633,Z5774,Z2633,Z2633⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z4871 u107 107),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u71 Z2013 71),(R (R Z5386 u90 90) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6715,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4176,Z450,Z450⟩,⟨(R u71 Z1175 71),Z5010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z5501,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z6898,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4489 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1459,(R Z5161 u107 107),Z1459,Z1459⟩,⟨(R (R Z2449 u79 79) u107 107),(R (R Z5685 u36 36) u100 100),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3449,Z7352,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z7795,(R u65 Z62 65)⟩,⟨Z885,Z4762,Z885,Z885⟩,⟨Z1897,Z5308,Z1897,Z1897⟩,⟨Z2658,(R Z5796 u107 107),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,Z4894,Z1053,Z1053⟩,⟨Z2059,(R Z5405 u90 90),Z2059,Z2059⟩,⟨Z2855,Z6764,Z2855,Z2855⟩⟩,⟨⟨(R Z487 u90 90),(R Z4256 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1224,Z5036,Z1224,Z1224⟩,⟨Z2287,Z5545,Z2287,Z2287⟩,⟨(R u63 Z3231 63),Z6975,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z652,(R Z4556 u107 107),Z652,Z652⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5187,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2479 u64 64),Z5709,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z162,Z3762,Z7851,Z162⟩,⟨Z958,(R Z4792 u90 90),Z958,Z958⟩,⟨Z1928,(R Z5338 u90 90),Z1928,Z1928⟩,⟨(R Z2689 u36 36),Z5818,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z3986 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R (R Z5448 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6818,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4298 u90 90),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u28 Z1343 28),(R Z5064 u107 107),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2332,Z5579,Z2332,Z2332⟩,⟨Z3335,Z7073,Z3335,Z3335⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4614 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5218,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z5729,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3547,(R Z7518 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7628,(R u1 Z15 1)⟩,⟨Z780,Z4680,Z780,Z780⟩,⟨Z1746,Z5272,Z1746,Z1746⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z5759 u107 107),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z983,(R (R Z4846 u36 36) u100 100),Z983,Z983⟩,⟨(R u7 Z1984 7),(R (R Z5373 u90 90) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2738,Z5848,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z398 1),Z4110,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z4975,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5483,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z577,Z4404,Z577,Z577⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5132 u36 36) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2402,(R (R (R Z5672 u36 36) u100 100) u107 107),Z2402,Z2402⟩,⟨Z3418,Z7199,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7702,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R (R Z4739 u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,Z5292,Z1791,Z1791⟩,⟨Z2642,Z5779,Z2642,Z2642⟩⟩,⟨⟨Z293,Z3858,Z293,Z293⟩,⟨(R (R Z1022 u82 82) u92 92),Z4876,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u71 Z2021 71),(R Z5391 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,Z6730,Z2826,Z2826⟩⟩,⟨⟨Z458,(R Z4190 u90 90),Z458,Z458⟩,⟨Z1195,Z5018,Z1195,Z1195⟩,⟨Z2248,(R (R Z5522 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u121 Z3048 121),Z6919,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z620,(R (R Z4495 u36 36) u100 100),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),Z5168,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R Z5690 u36 36) u100 100),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3455,Z7369,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7812,(R u65 Z68 65)⟩,⟨Z935,Z4774,Z935,Z935⟩,⟨Z1902,(R Z5319 u90 90),Z1902,Z1902⟩,⟨Z2662,(R Z5800 u107 107),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R Z4905 u90 90),Z1060,Z1060⟩,⟨Z2076,(R Z5410 u90 90),Z2076,Z2076⟩,⟨Z2864,Z6773,Z2864,Z2864⟩⟩,⟨⟨Z496,(R (R (R Z4267 u36 36) u90 90) u100 100),Z496,Z496⟩,⟨Z1231,Z5042,Z1231,Z1231⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5556 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7031,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,Z4570,Z663,Z663⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R (R Z5196 u36 36) u90 90) u100 100),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2487,Z5713,Z2487,Z2487⟩,⟨Z3519,Z7483,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3778,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z967,(R Z4796 u90 90),Z967,Z967⟩,⟨(R Z1945 u54 54),(R (R (R Z5355 u36 36) u90 90) u100 100),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2693,Z5824,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4004 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4937 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R (R Z5452 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2909 128),Z6826,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u28 Z549 28),Z4316,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1358,Z5071,Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5654 u36 36) u100 100) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,Z7080,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),Z4632,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5735,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z7538 u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7656,(R u65 Z19 65)⟩,⟨Z802,Z4696,Z802,Z802⟩,⟨Z1758,(R Z5277 u107 107),Z1758,Z1758⟩,⟨Z2616,Z5764,Z2616,Z2616⟩⟩,⟨⟨Z267,Z3826,Z267,Z267⟩,⟨(R u28 Z987 28),(R Z4859 u107 107),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),(R Z5377 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5857,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4124,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z4995 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z5488,Z2194,Z2194⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z6889,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z585,(R (R Z4472 u36 36) u100 100),Z585,Z585⟩,⟨(R u28 Z1409 28),(R (R Z5136 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2408,(R (R (R Z5676 u36 36) u100 100) u107 107),Z2408,Z2408⟩,⟨Z3427,(R Z7293 u82 82),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7731,(R u1 Z36 1)⟩,⟨(R (R Z859 u82 82) u89 89),Z4745,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5296,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2646,Z5784,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1038,Z4881,Z1038,Z1038⟩,⟨Z2030,(R Z5395 u90 90),Z2030,Z2030⟩,⟨(R u63 Z2836 63),Z6744,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z466,Z4226,Z466,Z466⟩,⟨Z1201,(R Z5026 u107 107),Z1201,Z1201⟩,⟨Z2255,(R (R Z5529 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u28 Z3091 28),(R Z6932 u82 82),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z632,(R (R Z4506 u36 36) u100 100),Z632,Z632⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5173,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2459,(R (R Z5695 u36 36) u100 100),Z2459,Z2459⟩,⟨Z3472,Z7393,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,Z7837,(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4781,Z942,Z942⟩,⟨Z1914,(R Z5325 u90 90),Z1914,Z1914⟩,⟨Z2666,(R Z5805 u107 107),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),Z3885,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z4915,Z1070,Z1070⟩,⟨Z2080,(R Z5422 u107 107),Z2080,Z2080⟩,⟨(R Z2875 u127 127),Z6789,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z514,(R Z4276 u90 90),Z514,Z514⟩,⟨(R u57 Z1239 57),Z5047,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,Z5567,Z2304,Z2304⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z7054 u82 82),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨(R Z678 u30 30),Z4584,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5200 u90 90),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u128 Z2499 128),(R Z5718 u107 107),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3525,Z7487,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3787,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z971,Z4811,Z971,Z971⟩,⟨Z1951,(R (R (R Z5359 u36 36) u90 90) u100 100),Z1951,Z1951⟩,⟨Z2699,Z5829,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z362 71),(R Z4058 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z4943 u90 90) u107 107),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2141,Z5461,Z2141,Z2141⟩,⟨Z2914,Z6836,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4324 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1387,(R (R Z5079 u90 90) u107 107),Z1387,Z1387⟩,⟨(R Z2347 u125 125),(R (R Z5658 u36 36) u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z7125,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),Z4640,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R (R Z5250 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z5741,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3585,(R Z7563 u82 82),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z7581,(R u1 Z5 1)⟩,⟨Z758,Z4656,Z758,Z758⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z5750,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z4839 u36 36) u100 100),Z976,Z976⟩,⟨(R Z1972 u110 110),(R Z5365 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2713 u100 100),Z5839,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z367 71),Z4084,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z4948 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u58 58),(R Z5473 u107 107),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z2927 u118 118),Z6868,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u28 Z562 28),Z4352,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1393 u89 89),(R Z5085 u90 90),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2360 62),(R (R Z5664 u36 36) u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7677,(R u65 Z25 65)⟩,⟨(R (R Z809 u79 79) u96 96),Z4714,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1764 u100 100),(R Z5283 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z5770,Z2629,Z2629⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨Z1003,(R Z4868 u107 107),Z1003,Z1003⟩,⟨(R u71 Z2007 71),(R (R Z5383 u90 90) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z5869,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z431 65),(R Z4156 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5004,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z5496,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6895,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4482 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1418 28),Z5152,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u63 Z2420 63),(R (R Z5682 u36 36) u100 100),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3445,Z7323,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7791,(R u1 Z42 1)⟩,⟨Z882,Z4758,Z882,Z882⟩,⟨Z1893,Z5304,Z1893,Z1893⟩,⟨Z2655,(R Z5792 u107 107),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z312 7),Z3874,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1049,Z4889,Z1049,Z1049⟩,⟨Z2054,(R Z5401 u90 90),Z2054,Z2054⟩,⟨Z2848,Z6758,Z2848,Z2848⟩⟩,⟨⟨Z479,Z4244,Z479,Z479⟩,⟨Z1215,Z5032,Z1215,Z1215⟩,⟨Z2280,Z5540,Z2280,Z2280⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6956 u82 82),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z649 u79 79),Z4532,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1553,Z5181,Z1553,Z1553⟩,⟨(R Z2475 u64 64),(R (R Z5702 u36 36) u100 100),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3498,Z7440,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z7847,(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,(R Z4789 u90 90),Z950,Z950⟩,⟨Z1923,(R Z5335 u90 90),Z1923,Z1923⟩,⟨Z2677,(R Z5812 u107 107),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),Z3978,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,Z6812,Z2885,Z2885⟩⟩,⟨⟨Z522,(R Z4290 u90 90),Z522,Z522⟩,⟨(R u28 Z1302 28),Z5054,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2319 u61 61),Z5574,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3322,(R Z7068 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z699 u94 94),(R Z4608 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5206 u90 90),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 Z2512 57),Z5726,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z7506 u82 82),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7617,(R u1 Z12 1)⟩,⟨(R u32 Z774 32),Z4664,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1736 u36 36),Z5269,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2589,(R Z5756 u107 107),Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z980,(R (R Z4843 u36 36) u100 100),Z980,Z980⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5369 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2719,Z5844,Z2719,Z2719⟩⟩,⟨⟨Z386,Z4098,Z386,Z386⟩,⟨(R u7 Z1141 7),Z4964,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z5478 u107 107),Z2164,Z2164⟩,⟨(R u57 Z2945 57),Z6880,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z573,Z4392,Z573,Z573⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R (R Z5129 u36 36) u100 100) u107 107),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u62 Z2367 62),(R (R Z5668 u36 36) u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3410,Z7170,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z7684,(R u65 Z29 65)⟩,⟨(R u1 Z819 1),Z4733,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1788 u36 36),Z5288,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2634,Z5775,Z2634,Z2634⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z4872 u107 107),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u71 Z2016 71),(R (R Z5387 u90 90) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6716,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z452,Z4180,Z452,Z452⟩,⟨Z1182,Z5014,Z1182,Z1182⟩,⟨Z2243,Z5503,Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z6899,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R (R Z4491 u36 36) u100 100),Z599,Z599⟩,⟨Z1461,Z5165,Z1461,Z1461⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R Z5687 u36 36) u100 100),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3451,Z7363,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7808,(R u65 Z63 65)⟩,⟨Z887,Z4765,Z887,Z887⟩,⟨Z1898,Z5310,Z1898,Z1898⟩,⟨Z2659,(R Z5797 u107 107),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1054,Z4896,Z1054,Z1054⟩,⟨Z2070,(R Z5406 u90 90),Z2070,Z2070⟩,⟨Z2857,Z6766,Z2857,Z2857⟩⟩,⟨⟨(R Z490 u90 90),(R Z4260 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1227,Z5038,Z1227,Z1227⟩,⟨(R (R Z2289 u100 100) u107 107),Z5547,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6981,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z653,Z4562,Z653,Z653⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5188,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2480 u64 64),Z5710,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3505,Z7463,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,(R Z4793 u90 90),Z961,Z961⟩,⟨Z1931,(R (R (R Z5352 u36 36) u90 90) u100 100),Z1931,Z1931⟩,⟨(R Z2690 u36 36),Z5819,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3988 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z4932,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R (R Z5449 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6820,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z4302 u90 90),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u28 Z1346 28),Z5065,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2334,Z5582,Z2334,Z2334⟩,⟨Z3351,Z7077,Z3351,Z3351⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4616 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5220,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z5730,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7519 u82 82),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7634,(R u1 Z16 1)⟩,⟨Z795,Z4682,Z795,Z795⟩,⟨Z1755,Z5273,Z1755,Z1755⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z5761,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u28 Z984 28),(R (R Z4847 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1986 7),(R Z5374 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5850,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4112,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),Z4976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5484,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z6886,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z579,Z4408,Z579,Z579⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5133 u36 36) u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u63 Z2404 63),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3422,Z7262,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z7727,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4741,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5293,Z1803,Z1803⟩,⟨Z2643,Z5780,Z2643,Z2643⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z5392 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2827 63),Z6731,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z459,(R (R Z4208 u36 36) u100 100),Z459,Z459⟩,⟨(R u32 Z1197 32),Z5019,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2249,(R (R (R Z5523 u36 36) u100 100) u107 107),Z2249,Z2249⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,(R (R Z4496 u36 36) u100 100),Z621,Z621⟩,⟨(R (R Z1471 u30 30) u61 61),Z5169,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,(R (R Z5691 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3456,Z7382,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7822,(R u65 Z70 65)⟩,⟨Z938,(R Z4775 u107 107),Z938,Z938⟩,⟨Z1903,(R Z5320 u90 90),Z1903,Z1903⟩,⟨Z2663,(R Z5802 u107 107),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1062,(R (R Z4909 u36 36) u100 100),Z1062,Z1062⟩,⟨(R Z2077 u100 100),(R Z5412 u90 90),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2872 u127 127),Z6778,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z499,(R (R (R Z4268 u36 36) u90 90) u100 100),Z499,Z499⟩,⟨(R Z1232 u96 96),Z5043,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z5562,Z2295,Z2295⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7032,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z675 u30 30),Z4574,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5197 u90 90),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2489,Z5714,Z2489,Z2489⟩,⟨Z3521,Z7484,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z181,Z3780,Z181,Z181⟩,⟨Z968,(R Z4797 u90 90),Z968,Z968⟩,⟨(R Z1948 u54 54),(R (R (R Z5356 u36 36) u90 90) u100 100),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2694,Z5825,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4940 u36 36) u90 90) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5456,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2910,Z6828,Z2910,Z2910⟩⟩,⟨⟨Z551,(R (R Z4321 u36 36) u100 100),Z551,Z551⟩,⟨Z1384,(R (R (R Z5076 u36 36) u90 90) u100 100),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5655 u36 36) u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,Z7081,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),Z4634,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R (R Z5247 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z5736,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z7551 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7659,(R u65 Z20 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z4698,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1759 u100 100),(R Z5278 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2619,Z5765,Z2619,Z2619⟩⟩,⟨⟨Z268,Z3827,Z268,Z268⟩,⟨(R u28 Z988 28),Z4860,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1993 7),(R Z5378 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2745 u61 61),Z5858,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4126 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R Z4996 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,Z5489,Z2196,Z2196⟩,⟨Z3018,Z6890,Z3018,Z3018⟩⟩,⟨⟨Z587,(R (R Z4473 u36 36) u100 100),Z587,Z587⟩,⟨(R u28 Z1410 28),Z5142,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2411 63),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3428,Z7294,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,Z7778,(R u1 Z38 1)⟩,⟨Z873,Z4749,Z873,Z873⟩,⟨(R (R Z1816 u100 100) u107 107),Z5299,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2647,Z5786,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1041,Z4883,Z1041,Z1041⟩,⟨Z2044,(R Z5397 u90 90),Z2044,Z2044⟩,⟨Z2838,Z6748,Z2838,Z2838⟩⟩,⟨⟨Z467,Z4228,Z467,Z467⟩,⟨(R u32 Z1202 32),(R Z5027 u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2258,(R (R Z5530 u36 36) u100 100),Z2258,Z2258⟩,⟨(R (R Z3092 u58 58) u64 64),Z6933,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4508 u36 36) u100 100),Z635,Z635⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5174,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2461,(R (R Z5696 u36 36) u100 100),Z2461,Z2461⟩,⟨Z3488,Z7396,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,Z7838,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4782,Z943,Z943⟩,⟨Z1919,(R (R (R Z5328 u36 36) u90 90) u100 100),Z1919,Z1919⟩,⟨Z2667,(R Z5807 u107 107),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),Z3886,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,Z4918,Z1072,Z1072⟩,⟨(R Z2081 u100 100),Z5427,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2876 u127 127),(R Z6793 u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z515,(R (R Z4280 u90 90) u107 107),Z515,Z515⟩,⟨(R u57 Z1242 57),Z5048,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z5568,Z2310,Z2310⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4590 u107 107),Z679,Z679⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5201 u90 90),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u128 Z2500 128),(R Z5721 u107 107),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3527,(R Z7490 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3789,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z972 28),(R (R Z4814 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1954,Z1954⟩,⟨Z2701,Z5830,Z2701,Z2701⟩⟩,⟨⟨(R u71 Z363 71),(R Z4060 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4944 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2145,Z5466,Z2145,Z2145⟩,⟨(R u128 Z2921 128),Z6852,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z555,Z4330,Z555,Z555⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5080 u90 90),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u62 Z2351 62),(R (R Z5659 u36 36) u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7141,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5251 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z5743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3586,(R Z7564 u82 82),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7602,(R u1 Z6 1)⟩,⟨(R u32 Z768 32),Z4658,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1729,Z5261,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5753 u107 107),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,(R (R (R Z4840 u36 36) u100 100) u107 107),Z977,Z977⟩,⟨(R Z1973 u118 118),(R Z5366 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2715 u100 100),Z5840,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u71 Z368 71),Z4092,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z4949 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),(R Z5474 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2939 57),Z6869,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4362,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5090 u36 36) u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u62 Z2362 62),(R (R Z5665 u36 36) u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z7163,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,Z7681,(R u65 Z26 65)⟩,⟨Z811,Z4716,Z811,Z811⟩,⟨Z1765,Z5285,Z1765,Z1765⟩,⟨Z2630,Z5771,Z2630,Z2630⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1006,(R Z4869 u107 107),Z1006,Z1006⟩,⟨(R u71 Z2010 71),(R (R Z5384 u90 90) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6713,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z436 u89 89),Z4168,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1172 71),Z5005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z5497,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6896,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4486 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1447,Z5153,Z1447,Z1447⟩,⟨Z2423,(R (R Z5683 u36 36) u100 100),Z2423,Z2423⟩,⟨Z3446,Z7325,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7793,(R u1 Z44 1)⟩,⟨Z883,Z4760,Z883,Z883⟩,⟨Z1894,Z5305,Z1894,Z1894⟩,⟨Z2656,(R Z5793 u107 107),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1050,Z4890,Z1050,Z1050⟩,⟨(R Z2055 u36 36),(R Z5403 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2852,Z6760,Z2852,Z2852⟩⟩,⟨⟨Z481,Z4248,Z481,Z481⟩,⟨Z1220,Z5033,Z1220,Z1220⟩,⟨Z2281,(R Z5542 u107 107),Z2281,Z2281⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6964,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z650,Z4536,Z650,Z650⟩,⟨(R u32 Z1554 32),Z5184,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2477 u64 64),(R (R Z5703 u36 36) u100 100),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,Z7441,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7848,(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,(R (R Z4790 u90 90) u107 107),Z952,Z952⟩,⟨Z1924,(R Z5336 u90 90),Z1924,Z1924⟩,⟨Z2679,(R Z5814 u107 107),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z336 7),Z3979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z4927,Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R (R Z5446 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z6815,Z2888,Z2888⟩⟩,⟨⟨(R Z540 u79 79),(R Z4292 u90 90),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5061 u36 36) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2320 u61 61),Z5575,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4610 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1659,(R (R Z5210 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z5727,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z7513 u82 82),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7622,(R u1 Z13 1)⟩,⟨(R u32 Z775 32),Z4666,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1743,Z5270,Z1743,Z1743⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5757 u107 107),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z4844 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,(R Z5370 u90 90),Z1977,Z1977⟩,⟨Z2731,Z5845,Z2731,Z2731⟩⟩,⟨⟨Z387,Z4106,Z387,Z387⟩,⟨(R u7 Z1143 7),Z4972,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z5481,Z2171,Z2171⟩,⟨(R u57 Z2946 57),Z6882,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z574,Z4396,Z574,Z574⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5130 u36 36) u100 100),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u62 Z2368 62),(R (R Z5669 u36 36) u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,Z7171,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z7687,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4735 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),Z5289,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2635,Z5776,Z2635,Z2635⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4873 u107 107),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u71 Z2018 71),(R (R Z5388 u90 90) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),Z6725,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z453,Z4184,Z453,Z453⟩,⟨(R u32 Z1193 32),Z5015,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2245,Z5504,Z2245,Z2245⟩,⟨(R u57 Z3034 57),Z6900,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z609,(R (R Z4492 u36 36) u100 100),Z609,Z609⟩,⟨Z1464,Z5166,Z1464,Z1464⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5688 u36 36) u100 100),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3452,Z7366,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7809,(R u65 Z65 65)⟩,⟨Z888,(R Z4768 u90 90),Z888,Z888⟩,⟨Z1899,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1899,Z1899⟩,⟨Z2660,(R Z5798 u107 107),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),Z3879,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,Z4899,Z1056,Z1056⟩,⟨Z2071,(R Z5408 u90 90),Z2071,Z2071⟩,⟨Z2858,Z6767,Z2858,Z2858⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4265 u36 36) u90 90) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1229 u96 96),Z5039,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5548,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6983,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4564,Z654,Z654⟩,⟨(R u63 Z1566 63),Z5190,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2485,Z5711,Z2485,Z2485⟩,⟨Z3506,Z7464,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3775,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z964,(R Z4794 u90 90),Z964,Z964⟩,⟨Z1937,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1937,Z1937⟩,⟨(R Z2691 u36 36),Z5820,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4933,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R (R Z5450 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6822,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4306 u90 90),Z546,Z546⟩,⟨(R u28 Z1347 28),Z5066,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,Z5584,Z2336,Z2336⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5224,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),Z5732,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,(R Z7521 u82 82),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,Z7636,(R u1 Z17 1)⟩,⟨Z797,Z4683,Z797,Z797⟩,⟨Z1756,Z5274,Z1756,Z1756⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),Z5762,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨Z262,Z3824,Z262,Z262⟩,⟨(R u28 Z985 28),Z4852,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1987 7),(R Z5375 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5853,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z405 1),Z4114,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),Z4977,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5485,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),(R Z6887 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z581,Z4412,Z581,Z581⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5134 u36 36) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2405,(R (R (R Z5674 u36 36) u100 100) u107 107),Z2405,Z2405⟩,⟨Z3424,Z7287,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7728,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4742 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5294,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2644,Z5781,Z2644,Z2644⟩⟩,⟨⟨Z295,Z3860,Z295,Z295⟩,⟨Z1027,Z4879,Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R Z5393 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2829,Z6732,Z2829,Z2829⟩⟩,⟨⟨Z460,(R Z4220 u107 107),Z460,Z460⟩,⟨Z1198,(R Z5022 u107 107),Z1198,Z1198⟩,⟨Z2252,(R (R Z5525 u36 36) u100 100),Z2252,Z2252⟩,⟨(R (R Z3069 u107 107) u127 127),Z6928,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z625,(R (R Z4500 u36 36) u100 100),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5170,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2455,(R (R Z5693 u36 36) u100 100),Z2455,Z2455⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,Z7827,(R Z87 u82 82)⟩,⟨Z940,Z4776,Z940,Z940⟩,⟨Z1905,(R Z5321 u90 90),Z1905,Z1905⟩,⟨Z2664,(R Z5803 u107 107),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),Z3883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1064,Z4913,Z1064,Z1064⟩,⟨(R Z2078 u100 100),(R Z5413 u90 90),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2873 u127 127),(R Z6779 u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z500,(R Z4269 u90 90),Z500,Z500⟩,⟨(R Z1233 u96 96),Z5044,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2297,Z5563,Z2297,Z2297⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7033,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z676 u30 30),Z4578,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5198 u90 90),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u128 Z2497 128),Z5715,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3522,Z7485,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z184,Z3783,Z184,Z184⟩,⟨Z969,(R (R Z4801 u36 36) u100 100),Z969,Z969⟩,⟨(R Z1949 u54 54),(R (R (R Z5357 u36 36) u90 90) u100 100),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2696,Z5826,Z2696,Z2696⟩⟩,⟨⟨(R u7 Z344 7),Z4012,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R Z4941 u90 90),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z5457,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2911,Z6833,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4322 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1385,(R Z5077 u90 90),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5656 u36 36) u100 100),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3359,(R Z7092 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),Z4636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R Z5248 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z5739,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z7558 u82 82),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7667,(R u65 Z21 65)⟩,⟨(R Z806 u79 79),Z4700,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1760 u100 100),(R Z5279 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2620,Z5766,Z2620,Z2620⟩⟩,⟨⟨Z269,Z3828,Z269,Z269⟩,⟨Z989,Z4863,Z989,Z989⟩,⟨(R u7 Z1995 7),(R Z5379 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z5860,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),(R Z4128 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z4998 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z5491,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6892,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z590,(R (R Z4474 u36 36) u100 100),Z590,Z590⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5149,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u63 Z2413 63),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7779,(R u1 Z39 1)⟩,⟨Z875,(R Z4752 u90 90),Z875,Z875⟩,⟨(R Z1817 u107 107),Z5300,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2649,(R Z5789 u107 107),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,Z4884,Z1044,Z1044⟩,⟨Z2045,(R Z5398 u90 90),Z2045,Z2045⟩,⟨(R u63 Z2839 63),Z6749,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1205,Z5029,Z1205,Z1205⟩,⟨Z2261,Z5534,Z2261,Z2261⟩,⟨(R u128 Z3102 128),Z6937,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z644,Z4522,Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),Z5175,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2463,(R (R Z5698 u36 36) u100 100),Z2463,Z2463⟩,⟨Z3489,(R Z7398 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,Z7839,(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,(R Z4784 u90 90),Z945,Z945⟩,⟨Z1920,(R Z5330 u90 90),Z1920,Z1920⟩,⟨Z2668,(R Z5808 u107 107),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3927 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,Z4919,Z1073,Z1073⟩,⟨(R Z2082 u100 100),Z5429,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2877 u127 127),(R Z6795 u82 82),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z517,(R Z4284 u90 90),Z517,Z517⟩,⟨(R u57 Z1248 57),Z5049,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z5569,Z2313,Z2313⟩,⟨Z3318,Z7059,Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4596 u107 107),Z680,Z680⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5202 u90 90),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2502 u110 110),(R Z5722 u107 107),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3528,(R Z7498 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3795,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z973,Z4816,Z973,Z973⟩,⟨Z1957,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1957,Z1957⟩,⟨Z2703,Z5832,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4074 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z4945 u90 90),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2151,Z5468,Z2151,Z2151⟩,⟨(R u128 Z2922 128),Z6855,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4336 u107 107),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5081 u90 90),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 Z2354 62),(R (R Z5660 u36 36) u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7144,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5253 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z5744,Z2556,Z2556⟩,⟨Z3589,(R Z7566 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7612,(R u1 Z7 1)⟩,⟨Z769,Z4660,Z769,Z769⟩,⟨(R Z1734 u36 36),Z5266,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5754 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),(R (R Z4841 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5367 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2717 u100 100),Z5841,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u71 Z369 71),Z4094,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z4950 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u58 58),(R Z5475 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z2940 57),Z6871,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4364,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1398 28),(R (R Z5127 u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2364 62),(R (R Z5666 u36 36) u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,Z7164,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,Z7682,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,Z5286,Z1779,Z1779⟩,⟨Z2632,Z5772,Z2632,Z2632⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1015,(R Z4870 u107 107),Z1015,Z1015⟩,⟨(R u71 Z2012 71),(R (R Z5385 u90 90) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6714,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4172,Z440,Z440⟩,⟨(R u71 Z1174 71),Z5008,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z5499,Z2212,Z2212⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6897,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4488 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1458,(R Z5158 u107 107),Z1458,Z1458⟩,⟨Z2429,(R (R Z5684 u36 36) u100 100),Z2429,Z2429⟩,⟨Z3447,Z7342,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7794,(R u1 Z45 1)⟩,⟨Z884,Z4761,Z884,Z884⟩,⟨Z1895,Z5307,Z1895,Z1895⟩,⟨Z2657,(R Z5794 u107 107),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,Z4891,Z1051,Z1051⟩,⟨Z2058,(R Z5404 u90 90),Z2058,Z2058⟩,⟨Z2854,Z6761,Z2854,Z2854⟩⟩,⟨⟨Z484,(R Z4254 u90 90),Z484,Z484⟩,⟨Z1221,Z5034,Z1221,Z1221⟩,⟨Z2284,Z5544,Z2284,Z2284⟩,⟨(R u63 Z3228 63),Z6973,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z651 u79 79),Z4544,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5185,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2478 u64 64),(R (R Z5705 u36 36) u100 100),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3501,Z7457,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7850,Z141⟩,⟨Z954,(R Z4791 u90 90),Z954,Z954⟩,⟨Z1925,(R Z5337 u90 90),Z1925,Z1925⟩,⟨Z2681,Z5817,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),Z3980,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R (R Z5447 u36 36) u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2897,Z6817,Z2897,Z2897⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4296 u90 90),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1341,Z5063,Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z5578,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3328,Z7071,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4612 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5215,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z5728,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,(R Z7516 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7627,(R u1 Z14 1)⟩,⟨(R u32 Z777 32),Z4668,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1744,Z5271,Z1744,Z1744⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z5758 u107 107),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R (R Z4845 u36 36) u100 100),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z5371 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z5847,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z4973,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z5482,Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z576,Z4400,Z576,Z576⟩,⟨(R u28 Z1403 28),(R (R Z5131 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2401,(R (R Z5670 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3415,Z7172,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7701,(R u65 Z31 65)⟩,⟨(R u1 Z825 1),Z4736,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1790 u36 36),Z5290,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2640,Z5777,Z2640,Z2640⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R Z1021 u92 92),(R Z4874 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2019 71),(R Z5390 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6728,Z2825,Z2825⟩⟩,⟨⟨Z456,(R Z4189 u90 90),Z456,Z456⟩,⟨Z1194,Z5017,Z1194,Z1194⟩,⟨Z2246,Z5506,Z2246,Z2246⟩,⟨(R u121 Z3046 121),(R Z6918 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,(R (R Z4494 u36 36) u100 100),Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z5167,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R Z5689 u36 36) u100 100),(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3454,Z7367,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7810,(R u65 Z66 65)⟩,⟨Z917,(R (R Z4772 u36 36) u100 100),Z917,Z917⟩,⟨Z1900,(R Z5317 u90 90),Z1900,Z1900⟩,⟨Z2661,(R Z5799 u107 107),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1058,Z4901,Z1058,Z1058⟩,⟨Z2072,(R Z5409 u90 90),Z2072,Z2072⟩,⟨Z2863,Z6772,Z2863,Z2863⟩⟩,⟨⟨Z493,(R (R (R Z4266 u36 36) u90 90) u100 100),Z493,Z493⟩,⟨(R Z1230 u96 96),Z5040,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2291 u107 107),(R Z5555 u107 107),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7005,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4566,Z657,Z657⟩,⟨Z1590,(R Z5193 u90 90),Z1590,Z1590⟩,⟨(R u128 Z2486 128),Z5712,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3517,Z7465,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3776,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z966,(R Z4795 u90 90),Z966,Z966⟩,⟨Z1942,(R (R (R (R Z5354 u36 36) u90 90) u100 100) u107 107),Z1942,Z1942⟩,⟨(R Z2692 u36 36),Z5821,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4002 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4935,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R (R Z5451 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6823,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4308 u90 90),Z547,Z547⟩,⟨(R u28 Z1349 28),Z5069,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2339,(R (R Z5653 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3353,Z7079,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),Z4628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5225,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7535 u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7642,(R u1 Z18 1)⟩,⟨Z799,Z4688,Z799,Z799⟩,⟨Z1757,Z5275,Z1757,Z1757⟩,⟨Z2613,Z5763,Z2613,Z2613⟩⟩,⟨⟨Z265,Z3825,Z265,Z265⟩,⟨Z986,Z4857,Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5376 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5855,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z410,Z4116,Z410,Z410⟩,⟨(R u71 Z1158 71),(R (R Z4992 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5486,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,Z4416,Z583,Z583⟩,⟨(R u28 Z1408 28),(R (R Z5135 u36 36) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u63 Z2407 63),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3425,Z7292,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7730,Z35⟩,⟨(R u65 Z856 65),Z4743,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z5295,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2645,Z5783,Z2645,Z2645⟩⟩,⟨⟨Z296,Z3861,Z296,Z296⟩,⟨Z1032,Z4880,Z1032,Z1032⟩,⟨Z2024,(R Z5394 u90 90),Z2024,Z2024⟩,⟨(R u63 Z2830 63),Z6733,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z462,Z4224,Z462,Z462⟩,⟨(R u32 Z1200 32),(R Z5025 u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2254,(R (R Z5528 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨Z631,(R (R Z4504 u36 36) u100 100),Z631,Z631⟩,⟨Z1487,Z5172,Z1487,Z1487⟩,⟨Z2458,(R (R Z5694 u36 36) u100 100),Z2458,Z2458⟩,⟨Z3467,Z7392,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,Z7832,(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,Z4777,Z941,Z941⟩,⟨Z1911,(R Z5322 u90 90),Z1911,Z1911⟩,⟨Z2665,(R Z5804 u107 107),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z3884,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1067,Z4914,Z1067,Z1067⟩,⟨(R Z2079 u100 100),(R Z5415 u90 90),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2874,Z6780,Z2874,Z2874⟩⟩,⟨⟨Z503,(R Z4274 u90 90),Z503,Z503⟩,⟨(R Z1234 u96 96),Z5045,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2299,Z5564,Z2299,Z2299⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7038,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R Z677 u30 30),Z4582,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5199 u90 90) u107 107),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2498,(R Z5717 u107 107),Z2498,Z2498⟩,⟨Z3524,Z7486,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z188,Z3784,Z188,Z188⟩,⟨Z970,Z4805,Z970,Z970⟩,⟨(R Z1950 u54 54),(R (R (R Z5358 u36 36) u90 90) u100 100),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2697,Z5828,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z361 71),Z4044,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4942 u90 90),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2136,Z5460,Z2136,Z2136⟩,⟨(R u128 Z2913 128),Z6834,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z553,(R (R Z4323 u36 36) u100 100),Z553,Z553⟩,⟨Z1386,(R Z5078 u90 90),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5657 u36 36) u100 100),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3372,Z7106,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),Z4638,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z5740,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3582,(R Z7561 u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7668,(R u65 Z22 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z4704,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z1761 u100 100),(R Z5281 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2621,Z5768,Z2621,Z2621⟩⟩,⟨⟨Z270,Z3829,Z270,Z270⟩,⟨(R u28 Z990 28),Z4865,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1996 7),(R Z5380 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z5864,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),Z4136,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R Z5000 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z5492,Z2200,Z2200⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4475 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5150,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u63 Z2415 63),(R (R Z5680 u36 36) u100 100),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3441,(R Z7308 u82 82),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7783,(R u1 Z40 1)⟩,⟨Z877,(R (R Z4756 u36 36) u100 100),Z877,Z877⟩,⟨Z1871,Z5301,Z1871,Z1871⟩,⟨Z2651,(R Z5790 u107 107),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,Z4886,Z1046,Z1046⟩,⟨(R Z2052 u36 36),(R Z5399 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2840 63),Z6752,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z473,Z4236,Z473,Z473⟩,⟨Z1209,Z5030,Z1209,Z1209⟩,⟨(R Z2264 u36 36),Z5537,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u128 Z3103 128),(R Z6950 u82 82),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R Z646 u79 79),Z4524,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5176,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2469,(R (R Z5699 u36 36) u100 100),Z2469,Z2469⟩,⟨Z3491,(R Z7408 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,Z7841,(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,(R (R (R Z4787 u36 36) u90 90) u100 100),Z947,Z947⟩,⟨Z1921,(R Z5333 u90 90),Z1921,Z1921⟩,⟨Z2671,(R Z5809 u107 107),Z2671,Z2671⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3974,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1074,(R Z4921 u90 90),Z1074,Z1074⟩,⟨Z2083,(R (R Z5443 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2878,(R Z6803 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z518,(R Z4286 u90 90),Z518,Z518⟩,⟨(R u28 Z1290 28),Z5051,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2316 u61 61),Z5570,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3319,Z7065,Z3319,Z3319⟩⟩,⟨⟨Z683,(R Z4600 u107 107),Z683,Z683⟩,⟨(R u32 Z1614 32),(R Z5203 u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,(R Z5723 u107 107),Z2507,Z2507⟩,⟨Z3530,(R Z7503 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3799,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z974,(R Z4817 u107 107),Z974,Z974⟩,⟨Z1963,(R Z5363 u90 90),Z1963,Z1963⟩,⟨Z2705,Z5833,Z2705,Z2705⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4076 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z4946 u90 90),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2154,Z5469,Z2154,Z2154⟩,⟨Z2923,Z6863,Z2923,Z2923⟩⟩,⟨⟨(R u28 Z558 28),Z4340,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5082 u90 90),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u62 Z2356 62),(R (R Z5661 u36 36) u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),Z4652,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R Z5255 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z5745,Z2560,Z2560⟩,⟨Z3591,Z7571,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41259 ok41259)
