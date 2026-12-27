import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s15071 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 8191327250706466537534) (lf 141841429446674) (lf 141841429446674)) (lf 8523358271) (lf 7047274597) (lf 119860995244116)) (node (lf 10604437650) (lf 581701) (lf 136905708208312) (lf 6051225691885624573972)) (node (lf 864779649745649808) (lf 696403) (lf 3473749) (lf 828750302701420570)) (node (lf 11879686285) (lf 140202699612367) (lf 1785946) (lf 828759099599880230))) (node (node (node (lf 147339658625037) (lf 8560289163674697580624) (lf 147339658625037) (lf 147339658625037)) (lf 175926222913568) (lf 109412288176133265261609034) (lf 5534689831825006821388)) (node (lf 981871590655615122) (lf 129207314784459) (lf 140204243271870) (lf 828752501322055700)) (node (lf 15235113123) (lf 119311307530389) (lf 3252619) (lf 828753601639006240)) (node (lf 11745452199) (lf 123709958062240) (lf 94568469331996) (lf 7674737338654227218470))) (node (node (lf 11879456909) (lf 13624713411) (lf 110621361574202983892762670) (lf 8781316788803793485836)) (node (lf 720662262378037388) (lf 112713499443340) (lf 3195157) (lf 936849887495585812)) (node (lf 126455515504802) (lf 991321) (lf 116558702215196) (lf 828753601907441700)) (node (lf 105564995944592) (lf 128108474425541) (lf 9371810775139363586092) (lf 7305793455477668479024))) (node (node (lf 14161207443) (lf 117111747289221) (lf 1859763) (lf 828753600296828940)) (node (lf 10671579287) (lf 16040730831) (lf 3506485) (lf 828753600967917590)) (node (lf 10994520702001000833058) (lf 6241869909) (lf 126456722931776) (lf 972878685588357156)) (node (lf 1414197357364863018) (lf 128108608643239) (lf 9371900854828492554298) (lf 972885284000301124)))) (node (node (node (node (lf 1335443) (lf 7674755369545411149892) (lf 1335443) (lf 1335443)) (lf 140200686117039) (lf 8121032805) (lf 128657088397396)) (node (lf 50031738724379) (lf 663621) (lf 1007707) (lf 7305604288900155785236)) (node (lf 1008911880453079184) (lf 14295916739) (lf 3318163) (lf 7969714100451206758426)) (node (lf 3288719403) (lf 1144037465621479582) (lf 128657893703776) (lf 855785095410728998))) (node (node (lf 918820095555379332) (lf 106115691389105) (lf 130857656139946) (lf 6124985642184786214924)) (node (lf 1286173) (lf 1053962173398212802) (lf 3350935) (lf 8560027921910960783380)) (node (lf 6778363941) (lf 118761551708308) (lf 3187075) (lf 891813892027105312)) (node (lf 16040452263) (lf 15504023779) (lf 8634031075386093895708) (lf 8191327237512327004198))) (node (node (lf 14027202705) (lf 14161600707) (lf 140203773485231) (lf 7231817308207136849932)) (node (lf 4228128799) (lf 5436465223) (lf 3244315) (lf 8560172037099036901396)) (node (lf 3288653861) (lf 1794139) (lf 128653330300956) (lf 8560036937906308562980)) (node (lf 2523156) (lf 127558718603460) (lf 123156845821996) (lf 8560181059691454447664))) (node (node (lf 1220629) (lf 954875284410613892) (lf 16712130791) (lf 7969759128750899150860)) (node (lf 14966579351) (lf 14966972615) (lf 3440955) (lf 891813891356016662)) (node (lf 1053944579064430763) (lf 6241820749) (lf 116561923440716) (lf 7674728330355460833316)) (node (lf 105015911276715) (lf 135805324288199) (lf 9371864829330008408128) (lf 999907981276201030)))) (node (node (node (node (lf 10000375941) (lf 8560226106682844512324) (lf 10000375941) (lf 10000375941)) (lf 864796144299262110) (lf 136904835916005) (lf 126458870415456)) (node (lf 87421711769747) (lf 860241) (lf 2089087) (lf 6125039689778361270292)) (node (lf 11208532131) (lf 981901281160872082) (lf 3424613) (lf 882806692369694746)) (node (lf 7449468971) (lf 1843297) (lf 1867876) (lf 936849888703545382))) (node (node (lf 1302673) (lf 12953526433) (lf 7315742797) (lf 7010429357724455305228)) (node (lf 18143888187405) (lf 42336231399437) (lf 3244301) (lf 8560036929110215540756)) (node (lf 125355869642914) (lf 6376071239) (lf 3441021) (lf 7969876233336327274528)) (node (lf 4362477615) (lf 15772475619) (lf 9371927859933582409756) (lf 1071957877793341482))) (node (node (lf 1812111379) (lf 1613893) (lf 1144045712696983726) (lf 6125039685380314759180)) (node (lf 6375596059) (lf 6375989323) (lf 3211553) (lf 8560289130689348747284)) (node (lf 7046832167) (lf 122610245001371) (lf 116559775957036) (lf 828759099465662500)) (node (lf 20804255766) (lf 127558718357668) (lf 128654404042796) (lf 936853188446388286))) (node (node (lf 117108525670533) (lf 843847) (lf 25233924200) (lf 909828289194442764)) (node (lf 1297071879269629980) (lf 6510223437) (lf 3547567) (lf 1044936278686892054)) (node (lf 26941055131661) (lf 6510338139) (lf 123159530176596) (lf 7969885242734605287460)) (node (lf 1532077) (lf 131407143297191) (lf 125357211287616) (lf 972891881070067792)))) (node (node (node (node (lf 13221666949) (lf 8560226107782356140102) (lf 13221666949) (lf 13221666949)) (lf 1144019321196232862) (lf 16644907238) (lf 136354743648356)) (node (lf 120409073885339) (lf 12175256455500821782594) (lf 140204310388959) (lf 7969714097152671875092)) (node (lf 11476983971) (lf 12544182333624451366932) (lf 3285391) (lf 8560172040397571784730)) (node (lf 11879702699) (lf 123710025179297) (lf 2031736) (lf 1071957877524906022))) (node (node (lf 1695903) (lf 1597507) (lf 1957999) (lf 7674512144379207122956)) (node (lf 10537361557) (lf 114912724033677) (lf 3260687) (lf 8560081965106489327636)) (node (lf 125355869642884) (lf 1777753) (lf 3408255) (lf 8191246169420499304480)) (node (lf 105564995961004) (lf 15772442787) (lf 126454307012636) (lf 936849889374634032))) (node (node (lf 12013707411) (lf 117111747289283) (lf 2023651) (lf 7969714092754625363980)) (node (lf 10805829787) (lf 7449862223) (lf 3375413) (lf 7010483406417541988374)) (node (lf 860197) (lf 122060489179290) (lf 1523770) (lf 855785095276511268)) (node (lf 2031801) (lf 57731273252903) (lf 8265006138411358617658) (lf 1071961177267748926))) (node (node (lf 116558232961156) (lf 15436669122) (lf 136905775325369) (lf 7969930265536739541004)) (node (lf 123708011454623) (lf 123159329751244) (lf 3293515) (lf 7969876227838769135638)) (node (lf 97318390292645) (lf 140202833862875) (lf 1736788) (lf 8560226089090658467876)) (node (lf 1417373) (lf 9076843046387410583718) (lf 8486457149184428113996) (lf 7969876249829001691198))))) (node (node (node (node (node (lf 1204357) (lf 7674737355146901635140) (lf 1204357) (lf 1204357)) (lf 4228341807) (lf 7047274597) (lf 123159530176596)) (node (lf 1237138) (lf 663623) (lf 136904768684216) (lf 6125012668180596998164)) (node (lf 1008894837821505680) (lf 6107603027) (lf 3490133) (lf 7010483408616565243930)) (node (lf 11611185293) (lf 140202699612319) (lf 139652607492186) (lf 7305703377987562766374))) (node (node (lf 147339658756109) (lf 12953575609) (lf 131407411962059) (lf 5682263784414951669772)) (node (lf 981886983952629915) (lf 981897982156300482) (lf 140204243140798) (lf 7231862348601457147924)) (node (lf 1351717) (lf 117112149942421) (lf 3408249) (lf 7305658338692754096160)) (node (lf 12819226795) (lf 123709957996704) (lf 9371783744745506291740) (lf 7969885243834116915238))) (node (node (lf 14026940557) (lf 14161584323) (lf 140203773485287) (lf 6051225687487578062860)) (node (lf 1302559) (lf 114362968211596) (lf 3227925) (lf 999900282278887444)) (node (lf 15436406946) (lf 136904298930389) (lf 119857237147676) (lf 7305658340891777351716)) (node (lf 12550824099) (lf 128108474425509) (lf 8412670155297269645356) (lf 7969876242132420296752))) (node (node (lf 12013756563) (lf 125907840311429) (lf 1728691) (lf 7305658327697637818380)) (node (lf 12819095707) (lf 13893198023) (lf 3522869) (lf 7305703369191469744150)) (node (lf 10994736874783114616866) (lf 6510321749) (lf 128655746220096) (lf 1044936279626416164)) (node (lf 1414197357364863002) (lf 135805726957799) (lf 123157785346106) (lf 999906881764573252)))) (node (node (node (node (lf 1597587) (lf 8560199085085080240196) (lf 1597587) (lf 1597587)) (lf 140200686117023) (lf 8121032805) (lf 9371999948313946046548)) (node (lf 10404224882845128286226) (lf 729157) (lf 1007675) (lf 7969687075554907602964)) (node (lf 1008911880453062800) (lf 14295916691) (lf 3490145) (lf 7969732114849716273178)) (node (lf 3288719399) (lf 9371954918371161129118) (lf 1835104) (lf 882806693175001126))) (node (node (lf 918828891648401540) (lf 106115691389089) (lf 130857655943338) (lf 6272559594774731063308)) (node (lf 18143888236565) (lf 1679437) (lf 3514795) (lf 6494001592850987663380)) (node (lf 125905692565667) (lf 972894631594852500) (lf 3219847) (lf 936849888300892192)) (node (lf 16040583343) (lf 15772459235) (lf 116558702215196) (lf 8560289140584953397286))) (node (node (lf 936845490254913676) (lf 15235342531) (lf 140203773452495) (lf 7305604284502109274124)) (node (lf 6375612447) (lf 6376005711) (lf 3277083) (lf 7674737328758622568468)) (node (lf 319525) (lf 52232909840411) (lf 1277980) (lf 828755800930730020)) (node (lf 20669825044) (lf 127558718603428) (lf 125355869110316) (lf 8191327243009885143088))) (node (node (lf 5704491029) (lf 1026932878448541828) (lf 17114783975) (lf 828759097855049740)) (node (lf 14966841503) (lf 16040714439) (lf 3350935) (lf 936849887629803542)) (node (lf 1053944579064422562) (lf 6241820701) (lf 125358016593996) (lf 8191237164420267802660)) (node (lf 105015911276699) (lf 135805324288167) (lf 116561118134336) (lf 1044943977549987910)))) (node (node (node (node (lf 11074117765) (lf 8560262135479863541828) (lf 11074117765) (lf 11074117765)) (lf 1144019871287689390) (lf 136355080093924) (lf 128657893703776)) (node (lf 120407194837147) (lf 860249) (lf 69826438225983) (lf 828750302298767380)) (node (lf 11476967587) (lf 1744981) (lf 3457381) (lf 936849887898239002)) (node (lf 4228243495) (lf 53332689952801) (lf 139653278580836) (lf 972878685722574886))) (node (node (lf 1433745) (lf 12953460897) (lf 7315742765) (lf 7231790286609372577804)) (node (lf 88521223397525) (lf 44535388872717) (lf 3326221) (lf 828755799856988180)) (node (lf 1026915284114751620) (lf 6376071191) (lf 3539325) (lf 8560172043696106668064)) (node (lf 4362477613) (lf 15504007363) (lf 123155772080156) (lf 855785096081817648))) (node (node (lf 1812127763) (lf 5704884293) (lf 1076488969238724782) (lf 828750301761896460)) (node (lf 4228112407) (lf 7449731147) (lf 3195179) (lf 5903651740395191353366)) (node (lf 860199) (lf 120410684874907) (lf 125355869110316) (lf 7305703376888051138596)) (node (lf 1573049) (lf 1892455) (lf 136350985551916) (lf 972881985465417790))) (node (node (lf 85771907383428) (lf 127007486173379) (lf 25233924184) (lf 936849886958714892)) (node (lf 1297089471455674396) (lf 1513262256791076940) (lf 3408201) (lf 7305766419586253045782)) (node (lf 24741897609229) (lf 8523620447) (lf 125358553464916) (lf 8560181053094384680996)) (node (lf 1532061) (lf 9076870068535266394310) (lf 126456722931776) (lf 999913478834339920)))) (node (node (node (node (lf 13221798021) (lf 8560262136579375169606) (lf 13221798021) (lf 13221798021)) (lf 1581121) (lf 16644907236) (lf 136354877866086)) (node (lf 120409073901723) (lf 113813212455107) (lf 140204310388927) (lf 8781370836397368541204)) (node (lf 12013854883) (lf 12544200348022960848916) (lf 3309935) (lf 8560226083593100328986)) (node (lf 11879702695) (lf 123710025113761) (lf 2080894) (lf 7305793449980110340134))) (node (node (lf 1695919) (lf 5033730115) (lf 69826438324327) (lf 7969660049559096819724)) (node (lf 10537361549) (lf 114362968260804) (lf 3293455) (lf 855785094202769428)) (node (lf 319523) (lf 729173) (lf 94568469331996) (lf 8560181050895361425440)) (node (lf 97318457409680) (lf 13134568226422340206660) (lf 7084387488397454164012) (lf 972878686393663536))) (node (node (lf 14161191059) (lf 125907840311491) (lf 2023635) (lf 828752500785184780)) (node (lf 10805829783) (lf 14027448523) (lf 3391797) (lf 6125057705276382412822)) (node (lf 860209) (lf 120410617757850) (lf 139650460008506) (lf 882806693040783396)) (node (lf 16644571321) (lf 61029808136231) (lf 8486367067296275890234) (lf 891820490707484740))) (node (node (lf 954848892909928580) (lf 15436726471) (lf 136904835801273) (lf 6051207677487115059220)) (node (lf 123705863938193) (lf 114912791199888) (lf 3342667) (lf 7969930271034297679894)) (node (lf 11879686315) (lf 123710025195679) (lf 139652204838996) (lf 8191327236412815376420)) (node (lf 105565599924380) (lf 9076870068535266164902) (lf 116561923440716) (lf 7969885257028256448574))))) (node (node (node (node (node (lf 1335429) (lf 7969885260326791331908) (lf 1335429) (lf 1335429)) (lf 8523341883) (lf 8121032807) (lf 125358553464916)) (node (lf 1294487) (lf 729159) (lf 1040507) (lf 828747003763834900)) (node (lf 1008911880453079196) (lf 745555) (lf 3539285) (lf 7231844337501482516506)) (node (lf 792728653582860428) (lf 1144037465621479630) (lf 125359358771296) (lf 7969786164642314584102))) (node (node (lf 112710479126669) (lf 12953575601) (lf 131407411765419) (lf 5903624713299868942348)) (node (lf 981886983818403986) (lf 1053955576194228418) (lf 140203706269886) (lf 7305649324896429572116)) (node (lf 368677) (lf 119311307415701) (lf 3449251) (lf 855785095008075808)) (node (lf 16040452267) (lf 123709555343520) (lf 8486421093999130017820) (lf 8560181054193896308774))) (node (node (lf 11879587985) (lf 15235326147) (lf 131407411994831) (lf 6125012663782550487052)) (node (lf 2214846491) (lf 1695823) (lf 3162395) (lf 7674728321559367811092)) (node (lf 15436464295) (lf 15034163412) (lf 125354795368476) (lf 7969741127546529169444)) (node (lf 102266595197074) (lf 125909316706469) (lf 116559775957036) (lf 7969885249331675054128))) (node (node (lf 14161240211) (lf 125908377182341) (lf 135255098540210) (lf 828755799320117260)) (node (lf 14966579355) (lf 14966972619) (lf 3359031) (lf 8191147084731138834454)) (node (lf 837765199746654370) (lf 6510321741) (lf 1572928) (lf 1071957877390688292)) (node (lf 12819325099) (lf 131407277777095) (lf 9371954898024021098554) (lf 936857586492899398)))) (node (node (node (node (lf 1597603) (lf 7969930296323065118788) (lf 1597603) (lf 1597603)) (lf 140200551866543) (lf 860261) (lf 123159932829786)) (node (lf 10404368998033204142098) (lf 860229) (lf 893021) (lf 8781343814799604269076)) (node (lf 2617548835) (lf 14698569923) (lf 3514795) (lf 828753601236353050)) (node (lf 7449485359) (lf 1144037465621381278) (lf 139653010145376) (lf 891813892429758502))) (node (node (lf 918828892453707908) (lf 106115691323553) (lf 129207784521898) (lf 6493920523659648335884)) (node (lf 18143888236557) (lf 44535388921925) (lf 3178765) (lf 828753600833699860)) (node (lf 125905692565637) (lf 117112082825364) (lf 3391869) (lf 7674701306558673305632)) (node (lf 1450033) (lf 15369789635) (lf 9371900838335818137628) (lf 828759099868315690))) (node (node (lf 1204243) (lf 14161633475) (lf 140203773452463) (lf 7969687071156861091852)) (node (lf 2080595991) (lf 7449747535) (lf 3326235) (lf 8560181044298291658772)) (node (lf 7046750245) (lf 104576584825608357357961242) (lf 139648446742556) (lf 7305676355290286866468)) (node (lf 4228177943) (lf 1044961022799544484) (lf 9150611975841031946284) (lf 882809992917844030))) (node (node (lf 1243039678521843730) (lf 1026937276495052932) (lf 2039929) (lf 7305703363693911605260)) (node (lf 1318945) (lf 16040845519) (lf 3408193) (lf 972878684648833046)) (node (lf 1417261) (lf 6241755165) (lf 126457528238156) (lf 8560172045895129923620)) (node (lf 105015911211163) (lf 128108608413863) (lf 123158187999296) (lf 1071965575314260038)))) (node (node (node (node (lf 13221601413) (lf 8560289157077627813956) (lf 13221601413) (lf 13221601413)) (lf 1144019871287689374) (lf 136355080093924) (lf 126459138850916)) (node (lf 102814874558611) (lf 12101532535098593296452) (lf 1720444884832075838) (lf 7231844334202947633172)) (node (lf 12013838499) (lf 12544200349672429731908) (lf 3506533) (lf 999900282681540634)) (node (lf 7449468967) (lf 12986944727638820388896) (lf 1884262) (lf 999900283486847014))) (node (node (lf 1695889) (lf 106115288670369) (lf 7315693645) (lf 7305577262904345001996)) (node (lf 10805813403) (lf 114912724082885) (lf 3162383) (lf 828759098391920660)) (node (lf 125355399856260) (lf 5973270551) (lf 3359103) (lf 7453376406470775062560)) (node (lf 106114751766673) (lf 15504007331) (lf 9371954881531346681884) (lf 882806693846089776))) (node (node (lf 10134659219) (lf 6778626117) (lf 1144045712696787118) (lf 7231844329804901122060)) (node (lf 6375596055) (lf 6375989319) (lf 3309867) (lf 828747003898052630)) (node (lf 401445) (lf 122060489244874) (lf 1409068) (lf 7969786163542802956324)) (node (lf 16644571321) (lf 61029942616135) (lf 7527136375461634375738) (lf 999903583229689918))) (node (node (lf 954848892909928580) (lf 13826056386) (lf 136905775456473) (lf 1071957875780075532)) (node (lf 1297089473536073758) (lf 123709085573325) (lf 3162443) (lf 7969849206241004863510)) (node (lf 26941055082509) (lf 8523604059) (lf 126458065109076) (lf 7969930278730879074340)) (node (lf 1581229) (lf 9076870068535266394278) (lf 9371981922920320254016) (lf 1044949475108126800)))) (node (node (node (node (lf 1155085) (lf 8560226109981379395658) (lf 1155085) (lf 1155085)) (lf 35738356162593) (lf 1925227) (lf 972867687720615972)) (node (lf 120409073868947) (lf 129206509478091) (lf 140203773386943) (lf 6125057704176870785044)) (node (lf 15235080355) (lf 12544200349672429617172) (lf 3342703) (lf 7305649331493499338784)) (node (lf 12819243183) (lf 123709622460577) (lf 7822194192156302082076) (lf 7674728331454972461094))) (node (node (lf 113261375897744) (lf 5033746499) (lf 13503516619794991923246) (lf 8191020978444014092300)) (node (lf 10805813389) (lf 936861435992506508) (lf 3326223) (lf 882806691967041556)) (node (lf 843815) (lf 8120901717) (lf 105563585773596) (lf 7969930276531855818784)) (node (lf 864788446912544912) (lf 13134568226422340206628) (lf 7822257251347178405932) (lf 1044936280431722544))) (node (node (lf 10403111059) (lf 125908377182403) (lf 2023603) (lf 7305649320498383061004)) (node (lf 12819112095) (lf 14027448519) (lf 3424565) (lf 6493992586751244533782)) (node (lf 1400875) (lf 999919527894007962) (lf 116561118134336) (lf 891813892295540772)) (node (lf 1531963) (lf 131407277777123) (lf 9371864826031473524794) (lf 909834889216999492))) (node (node (lf 116558702747780) (lf 126457663250626) (lf 136905708339416) (lf 828744804740546580)) (node (lf 123708011454621) (lf 123159329751184) (lf 3342673) (lf 6051252716781923729434)) (node (lf 97318390292621) (lf 140202833862863) (lf 123159932829786) (lf 8560289139485441769508)) (node (lf 4362592315) (lf 9076870067985174806694) (lf 123158993305676) (lf 8191246185913173721150))))) (node (node (node (node (node (lf 1597573) (lf 8560181070686570725444) (lf 1597573) (lf 1597573)) (lf 140200686117051) (lf 860263) (lf 126458065109076)) (node (lf 1269787) (lf 860231) (lf 1007723) (lf 7231817312605183361044)) (node (lf 8265006124671624773776) (lf 14698586323) (lf 3359067) (lf 7305631313796454940698)) (node (lf 1433647) (lf 1008928926708908190) (lf 126458870415456) (lf 8560081975002093977638))) (node (node (lf 774704907479523460) (lf 12953575585) (lf 130857656139978) (lf 6051198665889813790732)) (node (lf 981886983952621714) (lf 1053962173398221003) (lf 3227907) (lf 7969732111551181389844)) (node (lf 827429) (lf 118761551708356) (lf 3539321) (lf 882806692772347936)) (node (lf 12819226791) (lf 7181475939) (lf 8486457122796149047324) (lf 7969930279830390702118))) (node (node (lf 14027071633) (lf 13624729795) (lf 140203773485263) (lf 828747003226963980)) (node (lf 2214846487) (lf 5436465227) (lf 3195163) (lf 7969876226739257507860)) (node (lf 126455515504802) (lf 16644776148) (lf 126454307012636) (lf 8191102056431446442020)) (node (lf 2523172) (lf 128108474179749) (lf 9371900847131911159852) (lf 8191246178216592326704))) (node (node (lf 7748434236364146507923) (lf 1026937276964839618) (lf 17114800375) (lf 7305676342096147333132)) (node (lf 12819095703) (lf 16040714443) (lf 3408183) (lf 855785094336987158)) (node (lf 1053937981860438178) (lf 6510321693) (lf 139650862661696) (lf 7305793448880598712356)) (node (lf 12819325083) (lf 131407277777063) (lf 9371981919621785370682) (lf 972886383511928902)))) (node (node (node (node (lf 106663500726404) (lf 8191291225207982391364) (lf 106663500726404) (lf 106663500726404)) (lf 140200551866527) (lf 991337) (lf 125359358771296)) (node (lf 10404369013426501148690) (lf 729169) (lf 208915397443676) (lf 6051252713483388846100)) (node (lf 2886000675) (lf 14698569875) (lf 3391845) (lf 828759098794573850)) (node (lf 3154468903) (lf 1144036915530023070) (lf 128658162139236) (lf 909828290939273254))) (node (node (lf 148439304618014) (lf 12953526449) (lf 7315742821) (lf 828743704692031500)) (node (lf 15944730714125) (lf 44535388921869) (lf 3195149) (lf 7305658332095684329492)) (node (lf 94569074278532) (lf 118761551593620) (lf 3416479) (lf 7305793446681575456800)) (node (lf 3288719405) (lf 15369789603) (lf 8265123215508996046876) (lf 7305703380186586021930))) (node (node (lf 1543675923) (lf 15235375299) (lf 1144045712696983758) (lf 6051252709085342334988)) (node (lf 4228112411) (lf 5302214727) (lf 3178785) (lf 8560226080294565445652)) (node (lf 401447) (lf 122610245066907) (lf 105564659515436) (lf 7969759141945038684196)) (node (lf 20804255782) (lf 125909249589412) (lf 126455380754476) (lf 891817192172601406))) (node (node (lf 117108525670547) (lf 1026937276964839556) (lf 206716307046488) (lf 882806691430170636)) (node (lf 53330676293661) (lf 1712209) (lf 3506497) (lf 999900282413105174)) (node (lf 26941055131685) (lf 1826911) (lf 1671244) (lf 7674737337554715590692)) (node (lf 1581243) (lf 131407143526599) (lf 9371954901322555981888) (lf 936859785516154954)))) (node (node (node (node (lf 11074183301) (lf 7969930297422576746566) (lf 11074183301) (lf 11074183301)) (lf 1144019871287591070) (lf 15638249700) (lf 128658162139236)) (node (lf 120407060603027) (lf 1663051) (lf 1720444884831944766) (lf 7305631310497920057364)) (node (lf 15235063971) (lf 12544200349672429731860) (lf 3441003) (lf 7674728324857902694426)) (node (lf 7449600047) (lf 123710025179345) (lf 1917034) (lf 1044936279760633894))) (node (node (lf 1433759) (lf 869299194036617376) (lf 7315693613) (lf 7453151215494289850380)) (node (lf 86322065875085) (lf 114912724082829) (lf 3211535) (lf 7969786154746709934100)) (node (lf 1026915284114751620) (lf 6375923735) (lf 3383707) (lf 7969885240535582031904)) (node (lf 864788446912544912) (lf 15772442819) (lf 125354795368476) (lf 891813893100847152))) (node (node (lf 10403094675) (lf 6778691653) (lf 1144045712428351662) (lf 7305631306099873546252)) (node (lf 6375858207) (lf 7449731143) (lf 3457325) (lf 7010456384819777716246)) (node (lf 7046832165) (lf 122060489244826) (lf 105565599039546) (lf 8560081973902582349860)) (node (lf 16644571321) (lf 61029942616103) (lf 7822284280641524072506) (lf 1044939579503476798))) (node (node (lf 116558702747794) (lf 126457663250626) (lf 136905775456441) (lf 7674728317161321299980)) (node (lf 123705863954589) (lf 123709085556881) (lf 3195211) (lf 8191210135125922136086)) (node (lf 11068532859376786292772) (lf 8523604047) (lf 128657088397396) (lf 8191291207615796346916)) (node (lf 1581213) (lf 8781695141208057757862) (lf 136352327729216) (lf 1071984267011932264)))) (node (node (node (node (lf 147337511141389) (lf 8560262142076933308496) (lf 147337511141389) (lf 147337511141389)) (lf 175926223028256) (lf 61030076604459) (lf 1044925281758674980)) (node (lf 837756402579759250) (lf 129206375243971) (lf 140204243271902) (lf 6493992585651732906004)) (node (lf 12013887651) (lf 119311307530437) (lf 3482023) (lf 7969732118148251156512)) (node (lf 16040468655) (lf 123709958062288) (lf 8412490002516081475612) (lf 7969876236634862157862))) (node (node (lf 10805715085) (lf 13356277955) (lf 13503584176538181550126) (lf 8559955859918876213260)) (node (lf 10537312397) (lf 114362968260748) (lf 3178773) (lf 891813891221798932)) (node (lf 11678310562) (lf 794713) (lf 112160655638556) (lf 6494001601647080685604)) (node (lf 105564995960976) (lf 13134568226422339960868) (lf 9371783753541599313964) (lf 1071957878195994672))) (node (node (lf 12013723795) (lf 125908377247941) (lf 1859795) (lf 7969732107153134878732)) (node (lf 14966595743) (lf 14966989007) (lf 3473717) (lf 6494001593950499291158)) (node (lf 58827831877675) (lf 6510321755) (lf 125357211287616) (lf 936849888569327652)) (node (lf 34638576050203) (lf 128108608643271) (lf 116560715481146) (lf 936856486981271620))) (node (node (lf 253975) (lf 5436399685) (lf 136905708339384) (lf 8559964871516177481748)) (node (lf 123708011454609) (lf 123159329734800) (lf 3391829) (lf 6125039693076896153626)) (node (lf 11611234469) (lf 140202833862815) (lf 125358956118106) (lf 828755801064947750)) (node (lf 4362592287) (lf 1908841) (lf 126457528238156) (lf 7969930293024530235454))))))
set_option maxRecDepth 524288 in
private def p15071 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcd436d47438e8605543c1496d9276071a35cc6b902a61aaa4b5c1f5037525a60a7814b0ea1259e1d483f892cb053c3db432b800e0034411832a92c70bac13e4961807200d4084495f869e029a4aec537027d256e1a5808e92b303544344957849e11924aac2410032003a4a9c265002e0f3a4a8c0ff05ee0e8a4a7c2e70846093c152494d854e0afa352c54500d615ca33dc6a50d4e0cd433d494b88d6127a1ddc3a707752526183839b073a0d5c46888f291f70eac45388fb084d251e15082c091ef0f2c1e4801b11ed00b600a802c928b1e2c4a1c2810f1925063bf878f083e1e6249fc46908fd19960ba8664927b071423246858d261a14056862e9277144c26f49398d1e02b431349378a46136c0e34935874e0ef2499c303062d24c60e4850589c6141232cc3dd08c9149e271852708e10486057865880570054015411f823e0484232492f831221a2496c111028124ae16884b49253056c3cb492781c607b404f492581ba00f2491c0451243037c01e491f8d820a2435e491d85d609ea48dc2dd05f524660898164922f03740ce822d0421245600d88aa92270abc010491186960a6237cc28f05121be2487c01700f1022e1f8814080a70334029808a921b0674108490b834600f2484c04f00a6188a483c063014d241600d83c70269240e070805d010113d617184f49203038c0f681a3042107060f6884a8373070401981b880fb015c04f407780fa000c03b48ff88be0f2247ec307064d23ee0d288428a2f0d0c47944f5848e09f2137c4f50a2d099e133800704dd23e6021802a91ef090413448f588fa11641e548f3860e0ca2478c307065923be12f832c91db097c1e748eb8756109a474c2a106a9239e1d7800e91cb0ebc1d6800e91c70c1c1aa48e188b60d5246fc0fb01ee00f2456c003025d007e07888ad003d237600a8028854f0a9c15482410585236e00b81348f8b02c400f47c38762109a1a6c2b106991f063e187c505161f023e1c281050a1f0a46cc19f11af0b84229486380ba218a46ac34f1049234e00f88ad01e5234602b80d90166027a467c09f014601941aa48cd80760bea465c0490375228e11788b687730ee445148c986920e1a463c2df07192316248838e918706740de48c18496092423248bf833a08a445b48bd848609a245dc2dd04f922e61c882fc916f01240df48af808a22ba45ac48b1167002403941b7833e06da458c04905f522be11681be912303ac1084457833a03ac448445588ae11541d8842c915b12bc26848ab848609b2454c2e904f5229e1d5842c914b130c258485d847e210617482748a670acc010452f806600c4108452d878e09ac295c00d026914a6006826a8a4b12d442e4521872e0bf228ec51d0421147e41e81368a3b06ac24f40bd817a009a28dc043057200aa288c3c7047e09b2122c4d502c5090e122824308c9143600b88408917005c0974421890e10820f1c48b03c51256242849489eb149428844a78a5e129a000c5210001130e29084c2896b14a425a44f18a5213d2271c4f109c5142e286850a8a07143428145138a3e144a275c4eb0a391426284851a891f14cc24744a78a5a123a000c4a70001122616e852a860b12241824831808e20c241dc2471075228e1db800e9143137c26bc51f09ad227e06d8084913b128c23381d69137011c17e48998732037c1c644fb89d613ea262c5290989225e17082be912b04440d4813e9127036c01e44b9806200d41c7402f897200ba448c04905be00f21a6c34d004514ae1f6827a897700bc25d85090a36124c21f44f78a5613da447c041033600f2446c035007606ea445c5090a3610fa444c035037d12f625e802e910f00c401b81ba910b00dc09f44b5896a00ba441c39d05f9220600b807289ab142426a487f80760bf243ec0e9010121ee02a886381b602021a6c863005d0c161af830506e20d3243cc03710ef00c40df4875808a06fa439c2dd10e308fc13a44fd833606fa254c4a909f915de2bb806b0a9121be0cd813e90db0154041486b8336214a434c4bb005d13fe29784fe89a70b8401e44b782c600bc25b84d281cf039c042486780720862257c52b095d219629584d290c712d429484ac895300bc25484bc90c30b6c01e4519834e04fa265c5190995131e29584c6896f14ac25b485f896e00ba42ec4cf01e5130601881b682d3134429584c08273068c0b441318262001409c485b80ba029a42cc03110af00cc10c4855834e214e088813e90a308fc13c4215800e00340974213842a00dc1094537823604742324531804a0b0a26dc52f09b512ae28584ab09de087a272c53709c9125e242849689bb123c29884dc909f119c25045078a6e141a426c52509b9212e0d181649093097c15d42ff868611f217cc2f9006a0bfa0e7c201039d211e19d830106292116001800b04d1210e089817f02c921060398009026920fe01a803902050f7e1ef83e908c914c62928530907b045408b846490770b8c13a483985ca0aa241bc467070920d602d83108217037c1c34105821600c4082483388ce1202418c39b105f0b7c17e482b848220aa1c4c2dd04ef08fc13b4385871200e41c2482d85ba0bf2415c2b505b60a8a414c2dd04e9209e0d281688a1f14bc28745358a6e14d2412c0650141208e184830b001d078624581fd03c1051e08c81a1028d) (q (ReplayFast.packedGroup 6 0x1dba294c0050a511c060d3895c8d33049c238469184be0c9a345c4431399186630c814f02961d5a30cc74902aa1e1a22bc9cd08ae213a0b4c04f018e05a22fac019064d10162fa84050c31191602b805b06ad17d605886188bb702c40558644889f17d410285da82af113c22982ed0945054616e827a829b05343b187bd02921e5a0a6c15102ae05343c041518ea205443a04655873e011c1d046498c9202bc05586548c93192405887048ca7194c31a46478c8e18a2344c63b0d1602b434c46838d0e02b434a46538d2e02b434446478d0602b434846198ca602ac3234405815e1c02201c403080a102c30a44038c32100c30d4a59881a186252bc9ff00e5236e41e88da94ab038c0f688ce94a71b3c14186cc8da31b4419b86cc94a30d240504a4f823e212a526c2db05f51b5e06486d6949709ac005807294930e8416f88b0948f00c401c82fa93bf0b6c4ef4a4180062902522c0e5013d290e074808484bb006c007825d026d0f161e281369483002c1354a03801a002c5014a3f875228f620883ca823304640d0813e94770a841ad4a3986f20d5a49bc1a9028911c649b8470826f006c09b4a078036284a4c8c991140d28de1ed83d70fd528d606c804710c128ce06c809e946314dc0a1427787da09da27fc051018a0232279c3ab08510c1627f84f2811302241824a2f80d60722516c281102128ae4c483ce874f10bc1d343bb885e0eea514c019108a01d2513c467093e06ac4d44a2588d611342504269803209a2511c0ff1443082c104803c943f0de41d14a1d89ea22ec15d4a1b88b6117403341098066042250cc0dd0181285e0a587888e9f057c0bb474b84ba0c2419646658f5a19943a546698e9e05bc0ba86688e9f197c0b8874e92ff025c4bf49f380360f22260c03709810456230811513e5285607180a6915b00244564a138482003a0b1c41f02c528463dd814f0f25283e0d381408bfb17f41ad4a0588b60fd24b4ca0512d21d02506c06108c9146e00a851a940b05545024a0b83520502504c79302961d82503c7bd029e1e5a378c6f10fae07343cb455b83fa156a2bec37306ea15f22c1c3710b0528164b48780940707141214a01803201e22ebc2050bad27fe02c805b08c927f60e9847e9323056c0a9878092ff0c3c1ab4839867615ea153c30d05490a6e15f82a7053620e219ec33d0af125b619d8608884325fc0e343a7874e108210bc19d042d183617b82f500790ece1d989908a0b096419644f189e212b218dc50506350d8630683610c0517462e88433085e172a49ac127126917161b185c48c030d8c300493592da24d24fdc84f05da26a24fcc8c104f9145628a83be93ef004403c49f5835225724f9c3c9003604ba4f8c061010518061af860093df0024006831093db00d41c645fd85ca0a922fdc3690bf90d961b285fa93d70ea41e649e9800a003413444e389c6071a161c2c30581279e16089e580860bf24f1c03b070d05a6036816901e5081e10384a293c3097c4efc2410549277622d831f08f90fd61fc83f513b70bac13a49d9907a04ba30bc125038d070e00781c3132d174630b84370ba1275e008802693ab053c3c849d3803209aa4e8c3071263006c00b832c863b006c136420f92620c7204dc09b041e0d5c4e7c45b0945239e1e883cb04c6239a239c93708e52736233849e92af04a40e3424d849a255a4e5c2e700791a6e22d83568d1b1a3434d80ad0c81272616d82a4938f091c17182a4938b0b6c17e49c388d20ff2161c2a905b60b0a4e0c039042d26fe0778548937b015c03949bb8016001c03c44958402125228ac5030a2926e6070805d014126de20883a9136912a620884a8936b11a41f946078876181a4d9c06b0a9914f6035853c9363001c09a4109806e04224d7c257108d26b606c803c839714140e549ab823206840b549a988ce128a4d3c05700f5260e06c810693030bbc4c0481b9306206a4adc0d112b5269608d8142871703941c5408b8352022a4d1c201092d257e072895e8c9b068c32648d581ca23524d0c09906b1267e0cd8144933b00240018134817b00fc05e47098222050a212c3ab0795069617381a5084a114a277c01700f5048627781210e112606141880692f326044bc495f80ca257a4cdc30706ad2666072807c932f11941218991876a003a3a1c3e512c505fe1e3801b02fe04ca2cfc743029e26421dbc3e702890e2e172835107150a7e1db829f084d114609281270b3d113e227803b08a10c5600a802686070d84181831490870d5c154464d83ca210a285c31108c913be05880ab0c99088611083950a1613ba4cac2b505f5264e0fa8026900f201c144828d1031201e4018291100d26460a58752931f02c4010498d898613224c5c3c91313117c19644a987520f22179c4a905e5261e05a81008fb70a1414587da930b08c41d0496b92d622da40dc81b100a0a4c403481b85160a3440d498385020a1c142881293030a141418287103d25fe49d83be92fb119c23e497b83ea122a499c36112651e8614787a092f325e41478291103525e640b8293103125de0f980a0877b0e9c21783bc87f70ea41e543f787f611641fb48a585021f7a32bc0b11149192e3258707015e195a325c0b10156192a4bac23d053125ce0948437077d229601088a500d925c6233847e92df0a0c14487da8db7) (ReplayFast.packedGroup 6 0x4019813f028a215431381590c7e0fb42498634821700040a7862d009218e40008035051218cc14188710c69030e0b386210c622834061862d10d6189c000899f009218e40ac886f0c7e046c1f5896a818705540a780c30c4e044431440c3800200cc0a7892e80cb0b6c4ca404d872e20ba000c00114c2019431c816300ca18e4026803b018609dc14486328187030c000406580020194061c15b0c7d019603284890c6901960b5800102aa189c0888904809b0134000c62d02c218fc03280010c520fb44cf40018c5a042c00080c3036a00f2085c10d0c56043c0c7862d00ca00ec16282e905c60bac31e86370c8216fc43484d5021504360a5810c80cb064c0f681bb034218d40328637132a05ae140863280cb05840dd80650c82065431a82d702d606fc0dc819902da179c3158869083e043c12241ed89fa18a20ddc1630c7106d60ce8631039a17020d0c03b037e064e117862e82c70a0c31a416182a6056421f8628827714dc0a0410d8c5a189c0cc8884821706ec0b6816281d30eac1e7406581d20194316863f14c200cc1db40e980ca18b417080c3029e18a40d4803c812f08fc3a14065833e228a031c04909a5013642981550c4d0006061800b02ce18840c98635009a188c031806500020b1416b82d5059e0b24320863d0c6e18e41a882a90546108c2328499071618340d481ab117218a2000c1930c6a059c31083350c76043431480e90c7a01343118001018e034c31286310732025c0a7862d124608b44b04097873200cc01d88990216082404b89828003043431481a10c6206d408686290c5e0684318804d0c460004061885f10ca04ec0a7862d04522404108862b03ba05840b681b88343059c3108a0d021b04340f681670c42069c31880d3034103a60c9863502ce03a2026c04d0c52059c310823d039a06d4318423d809a18a412381670c420134314862f039a18c40c98635045222dc342404d809a07b60048142811f0b7c1cb8386809b002428c83d30c6207b431f83e707c2064c31a864105ae059c31080cd000201340058009018604fc08c885f10d200ec31584c70a12077c047834908520aa431b841f12b61104462863c83db059c0c9808707fe07b40d4810c83db286c22a83f308be019a0c9c1670c42064c314862f039a18c406181b5029e18b4114821103e206e20dac19d048d064e0c9800907da21bc31f815b0c59064e0058278831700ec0a041798846210a0b5c8bf0c5d059e06180848003061c004813f00010436004813e800318a40c9818f0c6218ac0f28629031618b406181870002064c318803d031e18ac004884b036a0842000c629032618c40c380c3000208640c7862b032607943184001832a1904173863705d618d411e82ed0c7a063c315818b0c5a064c3188187009a0024223816702d605e40ee81ed0c4e188c086895b000213224b5c2890c66090c14182910c6a18fc1f682788bcf179c31844d3833e134a0b1c19102c5030e061863912d618d401c8289136525ae06186849173073431844eb806200dc4b540c389d618a406186310c5e22fc123c14f0c5903a619b86208187277c31f84eb0c52030c01c8031006e064c52f862101d2036c31e862514c618b45328247099e22e2123c0c3125612d431b82d905aa190431a82470e85299610d88b694c713ac530c14f0c5122e645c80f494bf13ac506c1cd0c51228e451862e93bf13ac0a98628936721c4319411f823e05aa497c13f0c512426124832c89d713ac31f803710a60514317862707da055431a862d0506228c31c489383ea06fa442c179037513ae44281590222189a249c1110c4e18840d383370c7a03ac24982830c7201240aa862c8927188419b863d007a0b7c342443f90d6189a166c045112506861e982cd0c720684315819b0c5a06a43208187125e12d428484cf087e00ec01b8491092618f41c683910736189410e80f4859b068431581a90c82061c01d8037059a12f442f84eb098e10f421f841f0922124c31b863d071e0d241a886231212077c04748638102017c5064685850618e224ec2e1093a0e5c1c64659918220a22dfc0d501a216fa2f3c0c901a6033c312862110c6188a2dfc5bf0c41176615a89de8b83020431045bf9206188a1f1c3e30cb116ee1408283101915ee2028684889f113c0fe85e68acf0804227455b8ab616ec10285c08ab708040fe85be8aa3156c2b3453b840a17621f8c9b30af509f62a8806b0a75022e175808b07e2003413e4a5d802201ea49cc01900f51ae615b89c684430d9c11046b18d621d8c0a587968d63054c0ac87408d1f1ae4347814f0d61194e031809e8c33194c30c48078676150239fc1f700ed1bf647b82668d8b09b400681368d130014006826c8bf30dac1b685f88243048434446ab85220a34362468f82a6056c355445588ba11841f9442b88aa10aa340c3ff050e201a327c9390d0102be32786fd015e1a3a329c15302b6056439f4651815e1942325c64b0ca5262605680f2926b0c94136474988d60ec43a444a7801a002c0e2448784be26244764431890e10c41b684a6885f10bc49a4a5b88161a62526c041005104ae1d7812b11d914ae00d852b04d9266615b80431499160e15c88dc8afb15f42c1858c8f7b0ec4214478787621dbe22184288eaf0d6c4cc83548e93110c1f94705850a))) (q (q (ReplayFast.packedGroup 6 0x1f040a786818f3e0a043d141038066040a317c62f0c7e215c17e4103806e040a22ac68108a91d9e19c828b050a1f040aa87668e970b7c1d04651910a1942038c07112de229237fc25f05f11b6617c85508ca31fd414187ea8c8f22a448e89cc8bfb17f43f0463b882224fa317c03b10cd17f614087e68a2b095c28a89ae8b2f1d7c0a58790858720fc44d412b890e097c3a582c300261b640958027006a010c15488488a47002c04f43bd860e0ef4120835a83ff06a4250412d890e097c095812d0db10746236841880ff07fc03f81d08a1f0c8c232447391320af2237c379129510c612f88f0877b0c1c2fe899a86830d042cb862f077a103c237852309b6152c218856f08e628bc2bc447388e6143c0e4462f881e11bc29184db03f2180e30b85548a1f097c034812314550ef62c8840f08de148c28781270779157652d85908a7b14f42ae4505829e1eca22ec63b0af10da61b5836882f3117c0bc432388ba180a0f4c3231095068e0f481a2887f0c24282438b882217020d6c1ad087d093e002838a82f3093c0bc460388c6224451c45f984ae09542b445e98c5e128a2d9c58506ce1512030c06101050da61b4853e8b4f11ac3e345a58b4e17e42d245ab85be0b8410c45678ace16ac1b386028acf0d8c1b585b286bb0a941ae444f8ace113a2edc6470bb6194437f45a78bf2169a2eec5e903fa177206bc2d901ad22660038026912b0dac035820e8c57116431547578eae23ca448c37903d6128a442c291050e1f92435c0a701260de41714869806e278a315c45f06f218ac3d84865915a085409783111079216e1d48967047e0fd22fdc25f07910d962fd83650c0517ee1b185fa9097016c500484784660e8a1bdc37b074503be2a380ef0b0d045623081149087097c47f8690822b04541e54107806a00e408345a586d21692412c00d000e04ca3abc3070ead1d2601889ec801f17d40074673847e276a2fac5f50651029602b80a487fb0ff43e1467194821b620abc157094112ee32284ba853f110c14f424580ce0914007466f80662332159ca4705c50a7e14f82750e910abe01a803902010ab633982b3055e0ab433742b38fba0acc33846738ce61fbc15887de814f2854053837f09451906233864113992066171810b09452056253841e90170de447442a786f228e4153835887fb20ec1fe480591c21ec2368c2a106b119fe368867e9007233c1ac48018e02213a3fec41712e11c6640a880b06961c62132c26512a60cb23fdc2a102ce29541ac442386f2117c22c835508461ec23fbc46706861f1e1bc86410f630de424f47a9841a1124250476f8886252a255c37907410e5625583948e9f297400788230e8f096419347438ef6052c3d4472d83b208da36fc14b0dbd1bde17f834308b60ca2369c6d30ded1bd61928a008c9f11a424046438da61bd2314c307104911564c08a2d10310eee230845d08c60fe44fa84548347068c31443af9486039c4d443a784be262a088c3af02220f2a137c3bb04de0e9a2dac1e5135502be057864e8b5f16bc1ba85b4815f02bc05880ab0c851c0e2078a588cb705bc32d4219893e0862069c0c701a61cb2379c0ad003d174e0d985d28db3208c19646d7866a0ccc3e346d38da60cdc19987fa8da71ff419a88008b13117c2c44685916e00ec31b464189460e84284839e89df13bc49c83ce819f033c06680c701a61c0a067c641018a033c36c46418dae1b4a0f5c0e303d6194a31fc03100720bf21b6c36d0ad118f63fb8a370f2d18ee035854a8c7306e43dc463780920bf2182c33106661bca14ac33b108e0c1414a463588be0c1c184876f055118ce348845f11d918c61d584648c5f037417145e18282051c0cd818480f7002c003807a8b47168c03585e08a23006c288458980ce0eca0f1c1fd03c5158e2b185888c5b162c2b280ef0a9518ae4a783548c531174231811e8c4f03144c44509808e142224ec0eb09391896219874e8707117c1c14623829e24a2310c2cf12e90f1602484e2822f045c1e244ff815613fa2c1c0e110b505fe02185828227044c0bf4383861a281219ec33d0b31026e1c1809a8bcf08fc48445bb907621cc15f44bb80e601dc00c88fc81af035c25d45518aa20a142dd45518aa20a2c14788028aa31544402407192de1f92037c07100de0eca0d3c1a70289158e4df8562844303bc11045c188d226dc4b3889507f516fe1a1832880c3015403083288ae323f42ec88e28a130b8408d443d8a1210f22abc407027a1e922a8c289102d147600d86c489fb1ec433a81710f7d138e17082fc89bb0cfc19d857088830c9422044d5803224d2269c4a71181132600c8325108a01e2263c3430905123e271848e8933059c22f8a3a81e7031c079449787ce24da249c46b06fa112c24f423d85ca08f2244c09f014a03941aa4441803226ec136443f803a05c4332441f918209d21dbc1a711210e2e004800d13d2239c1364387803222aa1a8c54700d615d2176c46b09450b8e28e84a285ab0b44488427780ae0282123c1530e8d0916130832c847b090415441ed8016001c03941bb8352272a0dac2e51241068607280a683330124417419389ba185a0b5c1d10666125a0b3c2a10859058e16081618086009a08dc1ab124904362a88201040a155a085c0e31431030e14e87c28003030c085862902ce) (ReplayFast.packedGroup 6 0x10c02387810cc21c84047879902aa1d0406280970c46284411c878d128a031c1e38113095e106c3bf851703121e3c167885e8473023c3cc80490f021b5c311409785160a4c142878b0f2e025c3c640c581960314064c7950f260a2c142878b10ba1e32062c0cb01921e5424e8788811f03144a2826b0f260b5c3ca8397018a1e2c0248781031a010c3308035006222a413a808f10761d241e9823906921e3c24882d305620a6444584f885af011c39080cb0086198416c80490f020634062878b128a25a4414883b0f1e0d340b6821484d70314145878a818b21cc3c680c502bb0a143c940c590e61e3416b80490f0206340218661008e1c84062885f095e25a4063c01b0c460f1c0ae882502da008c3e282ab0d5a0c943d140c5808e1c8406280c702ef1c3448186e082bb09ac26a82ab131e1ab2043c15d010e0d8a0aec56703e614ea043c15d06ca17142b3836103e6182429d850f0c1e021c274884d12ad059e10a88ad062105761d583650c12171424681250c2e137c26b836102ce05740bb81b30a1d0d8e1b186090b8a17c4287460983ee159a1b1c60906c6184a2e2c7cb0b89202e23d84dd0f091f2e0fc85668c1f18141b1860e8547002c52088f105451f2623483468f7b11a423e47a583ea0f2c1fd845908be28c40e986b0853b0a7444b88ea8a2f0ad441582f90a52099c52089550a2d1e8e1e382668da70f9c0d4892c8c871b4c3c24305860a190a278c23b05620b5427880208f43117c23080668f07001445947658f421e8a3aac3490709089e11383a28ceb1d943df81750ce9173609381250b9918961d48a3d07eb11a420883a909520e2c11f862507e917c60d985f087fb1ef408c83fc8c4b214c01d88708be3049431288a10c2d063e0c785f08e0b215c14787048e5f049c2c846e58ea60a143aa46e38dc6056c0a787a48dc71f240a987828dbf0f0c4ce43b7892e0eda2e1c1250b851b76146872e8db7205413a46d787ca2472349c0770d2515964f7883c86630cc43e5454f8aca1b742a743318dae1b9419886e28da71b4c2cf8155029e1b6a06fc0dd01be26a236ec1b30aa915960d985648da7167c19a86df0db90c1618286d28f5f24340ce88768f5726a4427837f088d1df61cc8a3306ad0ede42783b713991cbe143872e8e2b00ec4444247848e1df40a587aa8df704644cf81848ddf000c37d4615880e103430a46d5833a213a2f6c1a7126e213a2f5c6bf05021af21e2c3c508ad178e3b0875a896f0b844e6418f8366172a0b1c16305f1043e087818f096d16ee2f189cc8abb283c505884e865707b4195454b8d0e152a29ac8a909ea09e4124835486cf13d40a8885105750d7e0b987ae827705044f7813a811b0d9c1af808c8a1f17b41b185ea89cb1c5417c444b83da179a216c1ed087d09be12b826e82c3004c0b041b5907616ec16040d5836a10b2068c0d101aa1b52068c0cd01a21bba1c0c3810896252a049c2a101260d62238c00d1361048e091847083a307442ae416b8a6a13940b5436d860e18ac287436986d20db42a047fb865217d452583268bfb097c2fe417985ce05e23a3c3090e8d091621f82448e9f00443a740d7832e035a25dc4bb11e5148e29189c88d371a6c24f44098812172a3edc93b12e51d86140875c849b129c126474b824a1d4239ec49f11ae0e8a301c74b0749149e523809e863701ac18d8a2e83a307440fa840f0a4e180a341c76102aa1eea324c57b0a9511b6138844e83a30d042368649084a07443ed81d503e2084c08685c8888707544b441d18682074421287db088519261a084250fb611b40ea81b912d107461a081d10849172650b8758848f056412345c58b8a172229bc9ef0a6d17de40d88bb0d2d0ff61d883fc8ba7174c2fb4443875611ac22183fc888f1124223803c8c030824512458988322642218c4610b1104ae218812a8223050c3ed811083c312ac0f087c683c7078c1e745e5918612922f1ca2708a515ae129856a885b0b9c24f4427885a109c22489188a171924341800083ff050450781fe8273209c09c84a081cf039c52184a28487028c07180e50945078e121850a83c3116c4688a38810f078c04381e08bbf0de4211880b0ff6273a29dc5e306c6177a1b0c60106c112662f282010a75021e0ae808709311cc639882890e792216471857c90cf284c15f45d5840a08042ea4107820e226a38ac9c5058117be01d89c08bcb17940fe85ee8baf08042eb456f8ade10d42c840ef81de158206ac0d50e29208e2aa84370b21207e44686368f3f104c328479d8f3a1e7a408ca490749203616f82fa8fff164412b85788ff30c94514464b850a192a2a6c2050a991fb63ff82890ff11a5e40682930fd91a5609e85468d0f192c140864900021a5405686868d2b1a541408696901b1fb4145828f10211bee005826c8df31be437d47ed901a0a24146881e8bb70bac24f458b815e052c2ed43d987b2162a3edc119092e13ca2fec823064d0f66178856e87af1f6c2fe43d587aa0f5c1ec87ec87ab1e341ea87988f3b0a3c145879c90271e34141879087730ee4214480d90260a4440647858f0a052c0a787548f0b1e140aa874490af1dd414187709097006413648498eba0a0c3af479f8f3e0a243d346c5878e1b123d0c2850f411e8e3d182830f4d1ed63db82810f6918be31782368f83)) (q (ReplayFast.packedGroup 6 0x177c229418d943e07d40cf88ca83130de40f780390312287c16d81f7100506261c08039006a00ec0fa837903de03f440182db05ce03541cf84a508b61df4115822d0012283c4568968830f1cec140873283030ba42ed417d83a617b400e4177860e0d5c47889d1137905a620887bc8023251c18388f1002228ea089c601068602dc32083a506fe1832070c3a907f6038443240f7868e12aa07ac523119d03c6138835081c327cc1e540d781ae085445d40d791760e2412583ce81970eb41e740c9887619d2063c3d50c79003e3a3800e816f03fc07c8601092600f2008c01100ae02dc03940c5827a0072056c14f0f7d02ae4818a43018d025e09880970b96076c0554097815a1a6404b40ad812e04c420481d5081602ae0dc818f0e95025e0dc85d3026217340ed8750811f237c02ec3790f6206ac25140558c32202c4b4404f828a11ac4ae404d92c6129c4fc402f8d42055435a401d809e1e44017804d0f160074390808f0516220c3c9404f809a0b4a017c04d0f1600bc16e80c4809b00bc11f827513b6214400e8721113e00bc17487950f320b141e986e1009e013406b87890c9a25a2027c799012e1dfc4a08191087a2562026c799005e0ba43ca83d3003a1c8402680d70f11013601d88ae805f0074390889f00471b843c6801d0e420cdc3ca883110250076011801d0cc200bc3c5808f009a0aac089404d809a008c3c88393012e1e3c16880cb05e600bc3c580550ce61e640c6804f0f0101560118812809f061c011801d0cc2023c0cb81910f121dfc0be8225037900be0628023805e1e2c04b878f00461ab402786610562263c2578054809f00bc4a2804f012e023c4148249000e002c05d80e080ab017404b878f009a0b44065885e809f013c04b878f005e1e2c11d804d00461ab4386834b09fe133427d825305a9013e01186ad009a025c3c7804f0e1a0144055834b015a01b2027c0c9009e1b841c8805d005e025c3c7804d05a2032c1b78525015226e41aa8945061a20a2027c0c90722008c356802f0f16025c3c7804d011e013c0b480550152198419b878d1052002c003824901c303dc24440c9805e09aa056c98d09fd0176017878b012e0a344a2879705ba09ec1f283e90f321f0c20f819703221e240d1877e805f013401786e1066e08e2017c02f0e1a01741a480ad13710176439878d005e1c3402e80970f1e032402682d10196149442f839109ee188415582f880bb0174070808f030e00f41708799031a065c0c887810f121dfc45b81f7124d00be01186ad0192025c3c7804d05a2032c1a584ff0996131401784cf030e03c410d81b1116e1e02064c0230d5a02a4058817f0cc101561588656809b03243ca805510261e54047804c803b008c35680b100390156047802302ee21741748275049203d4196805481eb03d40478177059d03d61748275011e008c0bb843f01e905de174852082bb0d241544097812e20ec4a240979076025c4094113805607e446e40f783e2009a063c9f106ad007601186ad018e00743c880230d5a044c3c789130962204c14884c3047e1e5c03683130a2209d44b480f3911a07d438a401d8f22008c356801d0f1614cc25884c304fe1e34079883b00da0af4189805507b103d602a834481e7008c35680c7809e01440bb4097856a025a056c1f30b05025e16d829280eb0d24415405b938e1ae40da40558f220154148879680ab015411f827505d200ec047851112d2211c0df4055818a1e2a011c0550f16008c145879280ab01543c6802302b9015602a88730f21015616c802380aa01d4011878b064a08fc0da82688047016c047818900ea198402a839105121e441ce839705ba1c843ca80cb012e1e3c168823b056202b438680c701ea03cc27d84b3004612f2079c21b0f1e008414c834904ee038c3c4821d09821e02063c2b10196023c26884cf095e24ac011c023030e06bc01e84eb0f0102b605684f0812f20ec02a405b812e1e44010805505120a443c58797064a016c49c409782da062401080750cc201541c8839d072e1c843ca80cb11a607c4056870d107620a402b8249091101d6047802113ae01d43a0818102aa1e0203ac08f004201d202ac055102501d60c189d680ab250c3c5802102fe1984192801903120e5c3ca839d0e421fe44d38075056a1c34322878f015a0d2c2a14021804202fc3304021804202e43864021812e1c8402a878b031202a41c8808f0c4e134425780210556031c264880d0741031e1d1885d1025025e0548189016603dc07e870d018e025c1cd839d0f2a0ccc3c940978f22077407982c9058e025c3c641dd8f2212b4489878f022720ec40940f3819a131425a8053030e080c0ee82110f1101560c4828b0f260154370825101520e4404782890f220e7439080f309a212bc01089450556246a02ac28b0f26015443e81130f290a4e04782fa8313062414984dd0f250626149834480b7016c02c823f03110a4e149879105ae0b66147879285af0a4c3c8832505a70a243c542cf87b21e42149c293059e1e34439832708b6118c32c42cf82ba0a4e192826b811e20b44a2423990e61e320c4c3df04f1044e02a86f50f162514144883b0f2220a4481878f03da1c3405484f0818f21ec370409790761e3a047c097006a023c438878a811f023c062c2890f21025e409808f8092) (ReplayFast.packedGroup 6 0x267c0f78005001208dc0fa85a3017a0ee42e3866502be182a062c06b0906193c06480a9018a125c0a381a70e12050c4cf81ef000a002411b81f5017a0ee42bb843b0fb219d410285bc819301ac240806908b6193c24180c903ee031424b8147034e050c4cf8005001208dc0fa80bd07720ca42ce85a9087613f2064c1f700d61204034845b10660ca42d6406b90660c4c03581f707e101ae0fb83130906193c035813d003a125c0a381a70e12050c4cf8005001208dc1dc81f5017a1524064827c81bb112c13a40d986e216c206ac3e510822732068c19f0da9031e3da814f0039030e33b828b0cf1011e1d484110c020fd41e68047049e04fa05cc5f90d49006600c81ed00e6274c053c3c113fd026e36e8186811f023c14f40998e121bea03dc03900f5025e00080a68127017c041408f888a030a03ec36b063501ee01d85aa80cb006c362405d882227aa02dc1a70039011e234841110b60f3201fc6cf05121b22010c7151161004612a8435081a049c210400186f203d4000846b05da00444cd80e3007d00460088001068e169a008c00101ea0de423787f709261134010803d008e0044235808f05da1424191841f03a625c431d83e707c60c34038831d12d10046000846f089a00842d387f7143e1834008847b07ca1044133805b00ee11742f5405b800211bc010846b089a287c306849306f21dbc15380f512fe02644354011802225c2023c0450092287a010c00106f20bb407a809b0f5e000401880df06f60de417680e306b201944cc829714720c3c3b7805b01361fdc237843901ea011c02e890f03a625c41f380210f6a05242f1405d81ea00041bc82ed0ede11bc21c87f70136038c51c835901be0dec02d8297133200c40328077008f12a407180df02161a1c02383ff0a8a15041378548808f0e0c42a85b5008d004607a81d2800301f40008379143e26a403d85bb012603d40088467135200fe0f382e2802300fc03e83790002287c03d85bb06b2004451384ab1352024c01e80430182183402e80630c8e1fdc04b847b0bda152c3d18968812f1bf404b40b38b7210042db40978182152a049c0e30da2291a02ec001143e01ec22c842300b901f603e8937007d01f620c8001143e0044255837900fa00c41a388e300ca23c203ec0f503ae00fc0008a1f00c6264201fc379094a03d43d8845b1472240422c89cd007e075c1aa84f5034e031c30d8429068100fe01f8379139a104a01fc379139a03d425287b108b628e448083550002287c03d8011095613cc01f407b86f20b6c170880480230de40008a1f0c8a004403d85df00fa01dc293899a80fb004403e830700ed01f603d842300220c8c03e846708c901f603d8379002200040f880f50846191407b807304ca025a03dc0110002287c1bc807b05ea017422d8a390126129407181e700f9024e0008a1f00f60de417a805d08b60d542ec85bb0956004407a88d9031e06a41a38177088501ee0088001143e01ec3d882e100b901ee50f837908b60d540f689c880bb017422987b08023004422d80b9147100461bc84a301ea0044071809905c500461bc84a301ea07cc297805d0002287c1bc835910c21ec40008a1f05c201741bc873d01260bea000c3790002004407d80b314720d6422d805d01aa023a008c3790002191407a80110bd2078422d877c8023000406883790c8a026c008845b08b20d5451c80d9073e195451a820d094a111c2ec857100f613bc20a85f681b30de4008845b06aa13d400080d10c8a03d41ce81d70dea01c2008c00106f2191407a87c700ba1ec415780770dea0db4008845281a31fdc03b40ab83960c62023c18503f5000600080f506f202ac4d484a3094a116c1aa8a391206036402381bb113a100c20a86f0808f02ac1bc84a308b60d5427a89a9000203d402381d70f3d02ae00080f506f202ac01a80fb008e14bc06887f70c8e16ec2ef8267082e1152068c0f503e2025a055c0dd01ea0de4055811b03560b9c10889a1020102ae06e800101ea04040fc837901ea273404b400181ea0de40008045015607c448b84a5033e07e415780fc815706dc2f2400181ea0de4000835906aa036422d84a305c601743d889010132229c1578452800303d41bc8001094a1ec422d8a39139a240427983410b3100fe1a389e111e1000607a837905ce069407c88df08a610742ef83ab015603f40188655008e00fc09b84670fee26a417188f703ce11ec068817d08ba000436086b30d6a1b0c1658171021d04de07a81d7028a162207ec379135a046c4e78a3881f300cc02e845b147200dc4c380f586f207bc0fa818901ea03f407c8a23016e03fc401803d1352128c25281bb0892067c22d8a3911a228cc004800b054a06341cf80fd068e0cb40958137082608c40a6418d83120de407a80fd03de03e44018a23094a03fc01e819f037626a41ce8949130a0cf450840f5831207d41bc81ef0956287c0fb818d139a1ec434d84a508b6082c5108355013e01f44a8800901ea070427982a3068d06360fb8a1f031207bc1bc8191006225440c6876f01ea0a9a0c6c19103ee0de44a8818d0956065c1a3836d09361cb20cbc379143e06440fb81ef0062200c29a89510c56010c0c6832308ce1fdc4d4846500ee088c2f6830f06a6152c4f48a0712d106461bc8189144226a40c6872c831f)))) (q (q (q (ReplayFast.packedGroup 6 0x18422a40bd878e25a2058c3d913aa1ee2013c665004e196c33540af84561ff2052c40f0245024e456856502ce24f2044c24d0551021e36582910d9901a6043812900d101ce208846913f901ae38787ad03be1eca034c437091d019607180e51351018623d807080b3018c22b40558686000a017c8330006074a014c17102ea1d32013c665035a05cc3a840198026006200fc77905061dca00cc2b711f1004609e8610801f24c409a4003805211a423e800307da003c01382f902d200641338550800700a40b4800303ea04c2001c00300ca00bc013801900521374234847d001e015411a801113e2240c0498083010a290c07380c10b160f8c00580390e8601841fe835c802300bc00c802700520154114823509ba000c0b4800f04ce11a423e83ff05f2086c05e83d9002205b437c8731018602a4069801e800700a4007802705f205a400c8267005e137402a82290006020c02c40038032009c02a800f000607dc526406580321cfa02cc7ed0df207343ce404d8b26154c24281928053003c013801909ba0be41ec8595027a09c43d38059102d00660fb8019001e00a400d852d003200a44ee83290f0625ea014c32b0032009c00780650a1a0cba00cc0190976009c0078029009a15f419781ed00d21cbc032c16900c901a63bd828b0ed5019613c86d880c316bc1b980d8809b00bc1178029005e006425d8027001e0184026805900ca11dc034816905f20222034c059004e003c5188145034e07bc0f48033006e040c18280a311ba15f42ac83310a9a0554057406588fa277423481430f060ca202cc0c508d20fb423e404d80c200a400c84bb004e1e14026864310e615f41478776809b1e14013833f024e0184321885102d21612014c019005e25f423389a9139a081c0738229092e190c0c083e500990066017822f004e00641838869070a0c240148853027e01643c1832e8053006422d847d06120c2c03281f5005101964208a430c850166521800f1082190c2f681690c0214a409f4029826222041e3832e803300bc0148a43001e0c9c2fa832900e600641de835b03ea0b94456822f0ff621c43218169022100661948327004e003c41b801908f900a646a85f5137a0ca2013c02f130a00bc11881f5004e0e94301800f05f600cc03081f701ba20440148169028a190c45688810dee03dc1974029804e0e94301800f05f600bc03081f701ba20443fd813108b60c1c321847d0972125c111884e804f07dc007802702d211a423e83ff0023099c03b856f0052004419d86c70bf215aa008c569002215ca014c3690d4a049c28a80110ad1009e01388a902a20e7a013c00f004e16941a8856d0aea094c19d820e804f00bc03b800f004e0bbc014836900b209c4203825113d20a540a1813d0aae150435786630f46167c05882350e450166007813d019219bc0a24029801e010c0bf8029000a050c09e80c8804f00bc007855113d2050c03582710f46167c11a8810801f07d4013800f00b201a403282f501131cbc3824065801e00bc4c2800f00d207dc013805900ca022403b872f08ba19ea044c089001e01a40fb802700b2019405288fd065e0c9c3c1845b08fa105c089838f006e221c09f8642814b00bc007806503ee009c02c8251056a07bc11787570c860464067838f014a00dc21540cf822617b2052c5d1071e00dc0a2846908fa0ffc39784210b210226007802f04620e92034c1f7001e20ec034839f074a0ba442080ff10e211ca034c151105211a40f784d2804f003c03281f7004d019644f8a430741009e017800f00b218cc03b88f508ee05a41b38985045e08c432183a50bda24dc0a189a5022228c417b8005001204740f1834f004e019408d80fc80cb25b441c88070676181c034868c80b304c445681f7005e220402c83c703de05a41b38709130a08c452283a501ea037c0644059805e05a41b38709108601640fb822f0149003e0fa81f70112003c26e8065019e043c08d86a706a209c409e8771018a1d1208dc12504fa055435b410f82d21cbc07ec45d0d4d033e007808903ee07d403284dd010e033c07e841110461cbc30e848e81fb02240fa800f03ee01944cf888d103e09ec382814b0ec9033e23e8469103e01aa032c02f045e0854098816904f21c2426e80a500ca1f02052c6e301e21a3a044c00f0e7d016603b890f03f222b2007c1f701121e0c00785fd002e18ca007c1f701121434397874710da1e0c052800f03ea0162052c02f046a040c41f813f04ea190a007c307001d01663c1886d0e8e086c0f780a5001e0c2c0f4874f00b220ec41482bc80b31c1440f86430dca1d9c08c85190e3e1c2c32f8669019e1bca007c02f10da0c9c007805901fa1c141178643027e0406019887e81fb214423483df08f902260f7832f065227741ff81f504be094447981f70ab21cbc0e384df09b2144c28380fd0a8a1614044857e81fb208c1df40fb824a049c2e540f98fb6255a07bc3c7082d03d602180131325037e34a850b05160482034c0690c9502f609882f907b21cbc3b4828b0ee901ae4bc88510d2d00be05e806b0c9e04f400e81430e12267c0fb8005001201cc01740c98d020a2c142879a818b09e413d800d031501ae03580bd8c9e1652035c48108b601a419480c9015201ac32784831066031409e801d092e051c0d387090286) (ReplayFast.packedGroup 6 0x1740fd409387fe0224024846905fe098417c408981260ffc0ec808881271bfc381404980921bfc30a404987fe012402a80d28093101c024408b85061fd2044c4c7008d021e1a387c908fd020616f88c880f30d24051407386b61602032c2a10b01012e04e85808053012c014866702de19b2014c02906bd0186394847b0e6d0176007818480af054c34e400f907a003a025c74d0cba05c43a94049814a186a023c0a50b31011612d80ca80830d5c2c0403f860e160201ec5cf036617ca017c8b5065900ae4788580804b0d542c040239336160200ac5d50bb900360048670800f0f841f58464800b1f8c3ee834b0e21000601780050002018400a804700462104006800704920094233812f0c32022c4004025805e011c4208007001a22a400a802308f610441f6813312d10056068804706fe0df401e8041000200bc1cc80050686008c03088a9108200340058007137601140608015007e04bc02e4015805e0d0c0238001000a01844548025004611ec20881310e5e02e2000c023004a00040158033002900060008025005e13241a18845008e0e6402280c0802b00bc012834304ce27a4023839906fa0dfc002802308ce00f402481b90096005445e8073025e15740898114809307dc000c02f008e00940028343108a000442e887d04ce119c1c580c300ae1e8c0944025800a008c01280330092019418a82bf00ca01240128033008e008c0008467047a1ea43d5820903f501260248065805e001415d883b00c10126233802f068607dc0f98049002a02fc05d8065140609b2032c025005e0d0c023802310ba03440008467075e0e2c061806503a6024c4b440658f422392024c02f008e0e640f981f7004a0d0c002800108ce0afc14d82410892019407f8102804b00bc1a18005008e0e641be837f0002119c01e8049004a14c40f982bf0536090403280c10206241c4af863080cb212c37a83ab13fd0126023837f06fa00f40248065005e11ec023837d000a008c0988059115221c441d82bd0082044202cc13100b10196024802f068601dc0238005004604c401f885d010e1a94397801f881a007a01fc13100ee00fc352872f081a1de4144876c80af01dc09a40498092015c4b88263005e0d0c011800108ce038409d8865084a18640ab82290371015e017804710ba0d0c002800108ce10441e383af027604a2024c02f008e001425488a900c1011e01789cd08ce00141a180230092011c28e805713fa074c36b80598e5e212202bc005008e0e8c23384a3016e02ba023c467094600141138001005e0d0c23380470186012401189fd03a606e405e4047805e0d0c0238072809300bc4e68005009211ec36b8070809300bc4e68467000a27f4103806105d61b6a002c005009200bc1a181f300ed00160008049005e0d0c4dd883510520e5c4e682e108ce128c0118a4f000a118402b838710560e2c45385ba80af01dc17083970946016402b817903ee02fc29782c105f5016603b809713ee05e40fb82c1056500164ff846500f200140e240498092008c2aa404980ca119c0178397009207dc087805880cb00bc1a18467072e2734170804903ee128c513802300ca146c4cc81f303a602243ff8080811312a42dd88fb01d102064b883ff005e0ce4000858102460c0c280851312e61642032c10b0c1901660f98818809300bc1a1845d039200040178343067216042708503126615e2022c00108ce01944bb8096804700bc022800108ce0d0c2b28081072e0e742518183014207e402481f503e2090c1a18077075e146403981d3004615ec34a40498686011404081f900020e5c23380a1139a0b842b280b300b211ec369808905f60124063408981020e5c4e6804506860e740c181f908ce00042b280b301420b8404440b38dde24540f881c480b304742338081072e128c000804506860e7405089cd05c2060c02c808983e2090c044405990aa01dc52380590d1d02864e6864710e620a436b83ef079211c2040c0810c8e124c43884a9008a0204323849301b10206022800108ce0d0c2b2818303f201dc030808104ce006c377886681030f1c09a40458002119c08d80d1016600c401a8049008204841a1804503f206d40bd894d0f0e04ec04087a50756218c0944081868601dc20b811d010d01160908343023602cc0208049008a00d4018808110e220ec13a800b137607e41a18001014204dc23d80c8826f117401f40818242046c059834300820124018806104ce27a442286f5147e07e42f08081025204d622e8086825311ec424814b0045048608d80b3009201141d240b3823603444494089868601dc1d7800108ce0b0434380890d1602cc090847b023a17aa091c3430af100fe355803e82430d0c03b867f023b0d0c22e411b805e119c0f881f513fa11ec1db8968822711ec4b4411188f60fb44b4410f872e010c25b82fa820703040d0895f0b7e1bba07fc9cd06fa213c07584f31216079429740fd81b6030207bc1270b8503d616e80dc81cf06d416e89e481cb24c428f40e382a61faa06fc1fd07290366238827480ff080418081c909b2138426d816b0a0613b418b821f06d6139c29c81cf00fe268c24a819506ee1492069c1d3098d021e5298287010d02e603b875b01721a82067c5530866163a052c0a503a103262bd82ad0a7d030e29b81fe80c3)) (q (ReplayFast.packedGroup 6 0xce404d847b00c20a04393400b8006074a002c00308ba0272001c1f5008e07dc0018339000a11740058029004a1684092830101550096023800306722252005c04704a200140fb80250016117403b800308f60a24140828d0d9a1b3c25480d6801703ec005828d008e0094098800503ee01dc001847b0c3e1aa402586a500d209f2005c047004a04c400281f700ee000c23d802f00721a2400586a90d4a03e413e400b800a07dc03b845d0016056c437869e807300140fb807708ba1a8a017c04703ee000c19c802f112a1142017c00501ed00960fb800508ba00a418081f7000a01dc012802d0d7e0174138807d0a8d00b64288151123d00a60028578804b011c31d8591008e009400281f708ba01dc31d812704ae1a8429586bc804b011c00281f708ba18ec30281f5008e07dc00280770c7604c409386a0803f011c233807b13f5006e3fe804680331894023400d85061afa005c15900ad00160fa804700aa00640808047000a000c005847b001a006443985c1026211e418f895d07ee00a403186188033011c00d800d0016000c002847b08f207dc02a831f003e20ec438885d004a00ec048801912ba091a00fc0470776170423281310e5e0ec400f85b3019e013200dc047001a002c001800508f611e418f8601009e006c11786188037006c4ec400d83ea0032014c04700aa18fa006c047000a000c005847b08f20c7c518800d0c320066456883d04b900361178005801600340fb81f5005a097c0bf8019000a105a006c1f5001a00160238005127d0036023800b0052015400686ff082e04c439787628053011c001800b0032001423a8325063e07dc518841703de0f041e3846512d2221c11986530c910066023800b127e004e42886508017011c014802b00260014001847b03ee015400c8755005e01c441d827b04f200e40058a51009100be023805503ee0b0c023801303ea001400c8029005e28ac20b402f808e004c001847b03ee01540b0881f03de08dc42c84e48033011c00180290056004c002847b03ee01540f78647082e01c42f585ed05f207d4161863f003a0cb4095848700f2117c2138019080a1a52014c04700260014001847b03ee01540f6878304f200a42ae807103ea00bc2458968805f0f140234029808e07dc02a80030052004c00281ed04f211ec16180708053011c0018013000a07dc0f6827908f6015403881f503de207c3174013808e000c0fb801308b611a423c81f5065a1e0c24581430d61004e023805503ee11fc0fa81ef045e01bc07a801305f20bf402180290bf60f441d3845f002e00ba014c1310e5e186408c802900d5027e4f382f8802700ec01a82e105b602840b184e500261862037c09f08aa00e441d82e9004a233c03740a1808e05144ae845f1369027e36d845480df01bc04f8291051a20241a58716813f0a44146880e80df1c64144806e813b04143168692812f18ec023409590a205443e682890fa102461ba83710b19023e3e9828505161f3c42887cc8117172403a83ed033621bc45b868900e101d63ac81550f6501ae3b982810ed9016600e80e313221a14039403f8eaa1fca012c03f0049008e0dc854f00d61562002c41108d2000c02a847b00b218fc0fa881f0262022c11b8005010200fc011400580aa016400181f5103e11ec23484110262022c11b8005063e008e3808968800b000c02a805905f207d440f847b08d2104404581f7085a07bc11b863f000a00cc01a80430582216410c868b02720f740ae863508ca07ac01140058c7e01d409882fd05b6233c011872f0ec20012045c1f7058501660fb80030122022c208847b00aa07d418a805907da21c40da808e8123000c23d805500e20fb40fa8090812703ac464409180e220ec0fb82bb01ba023e44680b08117000c23d803501160c9403881f701b9022e01a8411000611ec045887103ea0162045c03500e2179c13a404980920a24002408990760aec03ac0e705f101ce143808a80df1c6c410834b1039011610a8044809301243f740678dda0a14374405d85021afa025c1f708ba015402340498fe60d2c389400d87fe0124044846905fe1bfc044805d07fe01242348873001a00ec170895d07ed0036044804b012601741ff804908d20bfc0338461076a0ecc037800d057201cc04282fd0c6e091401981f900ea02540b2407581ca00a6014855480e70ecc04880fd0861019e044805d07fe012423483f313ea0fe2014c2870051017604483ff13b9012e0448067063e017416f809307fe012423482ff0c7e0be428b82fd0c6e232412c803300e6012c04f8009133a04fc30c406780ba0b7c1ff8089009211a417f897d0c7e0e3202ec87307fe0224024846905fe01740828231127d017603a805d0112023c0338002811f0ffc044804908d20bfc3164067864a0c7c044809307fe0124234893f03ea08bc1dd80e5132e019c047808480bb022404983ff009211a402e40758112024c1ff804908d201d402ec05d000624fc18f83bb132e29044ce82b503de08bc467808f806e257430c4075804601d404782870e6a0d2c383405d90e60ffc044804908d20bfc083863f0c52017403c862d03e20394143872f0e39023e143873880bb0ffc044804908d20bfc31f862905f2096428b817f012600944178199118e00cc047805d0097012c0e1405d823e) (ReplayFast.packedGroup 5 0x31401d83a300d6264201ec021005225bc000805300ba134c36d8279108200ec1f683a300d6007403d8504804301bc05b81510042012401e8a4300ce02d419a806f0042012405b8151015e1eda01ec021009202dc01f804104e200f2020c2850f7500fe03780b702a21fa43f3803f08b602f419983750dd2240c020406f816e02e2031c0ad0161008605b8063011600a40a883d7013202f40398417078e00fc22d80b3014a008405581f10d22023c037833b141102ce05b808b005205441eb8063082e0f1c4b48099816e026405f81a70e1203140f880b30f6e05543ae40b380e602cc03a40bf814a03cc4474099816e026205ec0730b3502b600e80ad07b6259205cc08b005102de02b803e816b284438486828117022c1418851051e1f9a045c28f05121f8200ac2f10029018605a8050808f00bc1478283008d000e001808a80b3000c02c404780c2011a011c003004500060008046816b0344023403d800600f200ac003002902ce001846c8163000c077402180060082057c0030a9d02ae00182168153011c00183b6814f000c29740a5800621e2051c5ed008d02860018684813b000c2f7409b80061262049c0030a7902460018562811b000c171407d8006113a03dc003021901e6001855a80e720cc023406f8006175a036c9c3008d01ae001887480d325c402340638906011a02ec475008d015e234804680ab119c02340538006084a028c003037d013e0018104809b000c2af404b8822011a024c0030371010e23f8046807f120402340398686011a017c0030c5900ae1e3852a805300a43f8802b050a1f92015c02b00521fc414588510fbd00ae023864f005300a4015804300e2011c001802b00861f941a18313005e1b0419c803908ea00fc0768105015209c42c38561016a1c4c028806d097e131402486eb019a014c04680de8093000c082810912c2036c16688630f7207e408b81550ebd00fe02380030056010c3f283430e5600fc054827101dd00fe01580430fca012c1388546807300ac02180730fc900ae023846908fe011c001802b063e11a41a18339082200e4007875f02aa049c2af8585044207e42a2402b808e0d0c017802b007e25c4038804708d21b5c06a849f094209cc049403f812200fa017c047005e0124026893f008501360238049137624fc13c802e8093012403b804b83f200e2024c047005e11d4190804308220fb446d85968087011c41d83431152191c44287f2805f1f9403980710dea11040238475014d00a601c802f00521b0201cc0030a9e18e2017c1f900ed00a6014802f0f7100a600180290a9d00be00181b9005307e422e4025808e))) (q (q (ReplayFast.packedGroup 4 0x14017800f08be0c7c044806d09c601c2017c96900a20124030819d03e201ec2e4402d8042013c01a802b000a10fc13a8059005e0c7c0078969014200b2017c0350042001421f8275009e00bc012402b804207b4192850d04ea01c40508968803300843c18325027e00cc01d80dd05fa01c2006c003023200040278005001a00641f383e107da10a4015802d808e00a2015c3ff009e028400981f10152014c03d85910e4a10bc048401980ae010a009c1310e5e02bc3a8400d8752012c2fd400585f20f640144003800a00060108391000200e40018077001a025c043801300321a84093804d0ae601fc2c9401988e200ac2f586bd10520a240144013804200e4001845c801b004c000800d04f6027404a400d804200e4001800d06a2004c07887cf027a016a006c0210072000c03b80130d76000404e827b0019004e0108039000601dc0008013005a000401080390006004c03b800d8cfa1afc0068029072e0cdc361401387e20804049400383e60004001801300f6000402980210f9a0a0414687cf0fae20a402e84d2802700841cb800100a621cc03d86e70faa0cdc3e740038002014c0108039005200f4009802b007e006403d8002807f21440008053050601ec3e74013804200e40438012807b00a4010803912de00f4043827b1152) (ReplayFast.packedGroup 3 0x7e4024804512d20f1c0068a1d00e100360f980550c7e007c04682fd013e00cc053815701020192002c005027a17fa002c2f10021000e0068021000600040078033006a051413d8005064a00ac03880a112d2264400b83c300ba295a002c003001a003c0198145003a00d413d80310002013c002869500b2105c243825f025a23bc2f5807102c218a4202400f801a0004001800f000a006405181a7133e1c2403a848700f607c40094019801e001421f8279005e016420b825f025a04ac0388161053a0bf2007c021009e07b4192801904f201c401280a105fa0b84031400d8006000402b800d012e00b4010809700ae)) (q (ReplayFast.packedGroup 2 0xe00080850106010c02b803700120504052899080030004001809703f2012400940018006000400682f90052001400e80a3034e267c38481f300ea005404d400d801a000c0f9800300a6003c0a3899f0e1207e403a8079004e02ec011400f83f2007402980490a0a04f403e400d80060004034801b0146) (ReplayFast.packedGroup 1 0xb000227c40428083006e002402f8003000a001c0a04005800202140418003004200044f8805f00ba119405286df12d1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15071 : (runProg 6 (evenMask 217) (s15071,get4 s15071 0) p15071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h56 h64 h68 h76 h84 h90 h91 h94 h100 h107 h110 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4810 u12 12) u56 56) u76 76) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z4846 u12 12) u56 56) u76 76) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u2 := (R u36 (R u20 (R u4 Z157 4) 20) 36)
  have u8 := (R u36 (R u20 (R u4 Z160 4) 20) 36)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have good : Claims4 f s15071 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z7791,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u27 Z1560 27),(R u36 Z2669 36),(R (R Z5765 u56 56) u120 120)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u36 (R u4 Z1822 4) 36),(R (R Z3120 u122 122) u128 128),Z7054⟩,⟨(R Z805 u76 76),(R u57 (R u43 Z2086 43) 57),Z3712,(R Z7297 u28 28)⟩,⟨(R u94 Z1116 94),Z2441,(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),(R Z7578 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),Z7846,(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2740,Z6884⟩,⟨(R Z647 u69 69),Z1905,(R (R Z3259 u125 125) u128 128),(R Z7085 u28 28)⟩,⟨(R u65 Z856 65),Z2166,Z3854,(R Z7413 u28 28)⟩,⟨(R u71 Z1167 71),(R (R Z2503 u110 110) u128 128),(R (R Z4934 u56 56) u120 120),Z7613⟩⟩,⟨⟨(R u71 Z363 71),(R u65 Z1692 65),Z2851,Z6900⟩,⟨(R Z700 u110 110),(R (R Z1975 u110 110) u118 118),Z3413,(R Z7132 u28 28)⟩,⟨(R (R Z966 u67 67) u84 84),(R u43 (R u36 Z2250 36) 43),(R (R Z4741 u12 12) u76 76),(R Z7491 u28 28)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2589,Z5246,Z7705⟩⟩,⟨⟨(R u65 Z428 65),Z1756,(R u121 Z2962 121),(R Z6961 u28 28)⟩,⟨(R u71 Z742 71),(R u71 Z2013 71),Z3569,(R Z7217 u28 28)⟩,⟨(R Z1044 u5 5),(R u62 Z2354 62),(R (R Z4833 u12 12) u76 76),(R Z7527 u28 28)⟩,⟨(R (R Z1469 u25 25) u30 30),Z2643,Z5550,(R Z7744 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7803,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1588,(R u36 Z2680 36),(R (R Z5783 u56 56) u120 120)⟩,⟨Z609,(R u36 (R u4 Z1831 4) 36),(R u62 (R u57 Z3130 57) 62),Z7061⟩,⟨(R Z809 u76 76),(R u121 Z2117 121),Z3756,Z7303⟩,⟨(R u7 Z1132 7),(R Z2450 u107 107),(R (R Z4885 u12 12) u76 76),(R Z7588 u28 28)⟩⟩,⟨⟨(R Z295 u69 69),Z1637,(R (R Z2767 u118 118) u125 125),Z6888⟩,⟨Z652,(R Z1923 u69 69),Z3328,Z7093⟩,⟨(R u26 Z882 26),(R (R Z2185 u110 110) u122 122),Z3866,(R Z7446 u28 28)⟩,⟨(R u71 Z1174 71),(R u121 Z2535 121),Z5017,Z7627⟩⟩,⟨⟨(R u71 Z370 71),(R u65 Z1700 65),Z2866,Z6924⟩,⟨(R u7 Z713 7),(R u7 Z1984 7),Z3445,Z7150⟩,⟨(R u20 Z971 20),Z2295,(R (R Z4747 u12 12) u76 76),Z7499⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2607 u118 118) u122 122),(R (R Z5295 u56 56) u120 120),Z7716⟩⟩,⟨⟨Z440,(R Z1760 u100 100),(R u121 Z3046 121),Z6978⟩,⟨(R u71 Z749 71),(R u71 Z2021 71),Z3593,(R Z7250 u28 28)⟩,⟨(R Z1073 u69 69),(R u62 Z2365 62),(R (R Z4849 u12 12) u76 76),Z7541⟩,⟨Z1484,Z2647,Z5607,(R Z7751 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7810,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1600 u91 91),Z2694,(R (R Z5844 u56 56) u120 120)⟩,⟨Z626,(R u36 (R u4 Z1837 4) 36),Z3211,Z7069⟩,⟨(R u65 Z840 65),(R Z2131 u107 107),Z3778,(R Z7354 u28 28)⟩,⟨(R u7 Z1145 7),Z2454,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),(R Z7592 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1644 94),(R u62 Z2780 62),Z6892⟩,⟨Z663,Z1931,Z3375,Z7105⟩,⟨(R (R Z912 u84 84) u90 90),(R u43 Z2194 43),Z3876,Z7464⟩,⟨(R u20 Z1187 20),(R u121 Z2544 121),Z5035,(R Z7651 u28 28)⟩⟩,⟨⟨(R u1 Z392 1),Z1712,(R Z2873 u120 120),Z6933⟩,⟨(R u7 Z720 7),(R u7 Z1992 7),Z3470,Z7170⟩,⟨(R u20 Z977 20),Z2336,(R (R Z4774 u12 12) u76 76),(R Z7512 u28 28)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R Z2612 u118 118) u122 122),(R (R Z5307 u56 56) u120 120),(R Z7736 u28 28)⟩⟩,⟨⟨Z484,(R u43 (R u36 Z1773 36) 43),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6995 u28 28)⟩,⟨(R (R Z779 u8 8) u12 12),(R u36 Z2041 36),Z3620,(R Z7255 u28 28)⟩,⟨Z1079,(R u43 Z2402 43),(R (R Z4861 u12 12) u76 76),Z7548⟩,⟨(R u126 (R u94 Z1535 94) 126),Z2658,(R (R Z5640 u56 56) u120 120),(R Z7759 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z7825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1605 u91 91),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5860 u56 56) u120 120)⟩,⟨Z635,(R Z1893 u5 5),Z3254,Z7078⟩,⟨(R u65 Z849 65),(R Z2160 u58 58),Z3823,Z7375⟩,⟨(R u71 Z1158 71),Z2487,(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R Z7596 u28 28)⟩⟩,⟨⟨(R u71 Z331 71),Z1659,Z2825,Z6896⟩,⟨(R u94 Z684 94),Z1963,Z3386,Z7126⟩,⟨(R (R Z916 u84 84) u90 90),Z2242,Z3882,Z7471⟩,⟨(R (R Z1230 u84 84) u120 120),(R u121 Z2551 121),(R (R Z5048 u56 56) u120 120),(R Z7692 u28 28)⟩⟩,⟨⟨(R u65 Z421 65),Z1743,(R u121 Z2955 121),Z6942⟩,⟨(R u71 Z733 71),(R u7 Z1997 7),Z3563,Z7193⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z2345 u110 110) u125 125),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),(R Z7522 u28 28)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2623,Z5514,(R Z7740 u28 28)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z1815 u67 67) u100 100) u107 107),Z3107,Z7027⟩,⟨Z794,(R (R Z2077 u100 100) u120 120),Z3668,Z7268⟩,⟨Z1103,Z2430,(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),Z7559⟩,⟨(R u126 (R u94 Z1546 94) 126),Z2663,Z5712,Z7772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7798,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1564 27),(R u20 Z2670 20),(R (R Z5771 u56 56) u120 120)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R u36 (R u4 Z1825 4) 36),(R (R Z3123 u122 122) u128 128),Z7055⟩,⟨(R Z806 u76 76),(R u57 Z2089 57),Z3713,Z7298⟩,⟨(R u94 Z1119 94),Z2443,(R (R Z4882 u12 12) u76 76),Z7581⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R u94 Z1633 94),Z2757,Z6885⟩,⟨(R Z649 u69 69),(R Z1919 u69 69),(R (R Z3260 u125 125) u128 128),Z7087⟩,⟨Z864,Z2171,Z3859,Z7416⟩,⟨(R u71 Z1169 71),(R (R Z2504 u110 110) u128 128),Z4978,Z7614⟩⟩,⟨⟨(R u71 Z364 71),(R u65 Z1694 65),Z2862,Z6918⟩,⟨Z705,(R (R Z1976 u110 110) u118 118),Z3415,(R Z7134 u28 28)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2280,(R (R Z4743 u12 12) u76 76),Z7494⟩,⟨(R u121 Z1279 121),Z2590,Z5271,Z7708⟩⟩,⟨⟨(R u65 Z430 65),Z1757,(R u121 Z2963 121),Z6964⟩,⟨(R u71 Z745 71),(R u71 Z2016 71),Z3570,Z7241⟩,⟨(R Z1046 u5 5),(R u62 Z2360 62),(R (R Z4834 u12 12) u76 76),(R Z7529 u28 28)⟩,⟨(R (R Z1470 u25 25) u30 30),Z2644,(R (R Z5569 u56 56) u120 120),(R Z7745 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7806,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1589,(R u20 Z2681 20),Z5785⟩,⟨(R Z620 u5 5),(R u36 (R u4 Z1833 4) 36),(R u62 (R u57 Z3131 57) 62),Z7064⟩,⟨(R Z810 u76 76),(R u121 Z2119 121),Z3762,Z7316⟩,⟨(R u7 Z1135 7),Z2451,(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R Z7589 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),Z1638,(R (R Z2769 u118 118) u125 125),Z6889⟩,⟨Z653,Z1924,Z3337,Z7096⟩,⟨Z897,(R Z2186 u122 122),Z3868,(R Z7448 u28 28)⟩,⟨(R u71 Z1175 71),(R u121 Z2538 121),(R (R Z5018 u56 56) u120 120),Z7630⟩⟩,⟨⟨(R Z386 u68 68),(R u65 Z1701 65),Z2868,Z6925⟩,⟨(R u7 Z714 7),(R u7 Z1986 7),Z3446,Z7153⟩,⟨(R u20 (R u4 Z973 4) 20),Z2310,(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R Z7502 u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2608 u118 118) u122 122),(R (R Z5300 u56 56) u120 120),Z7727⟩⟩,⟨⟨(R u26 Z459 26),(R Z1761 u100 100),(R u121 Z3055 121),(R Z6982 u28 28)⟩,⟨(R u71 Z751 71),(R u71 Z2022 71),Z3613,(R Z7252 u28 28)⟩,⟨(R Z1075 u69 69),(R u62 Z2367 62),(R (R Z4853 u12 12) u76 76),Z7543⟩,⟨Z1485,Z2648,(R (R Z5614 u56 56) u120 120),(R Z7752 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7813,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1601 u91 91),(R (R Z2713 u100 100) u120 120),(R (R Z5847 u56 56) u120 120)⟩,⟨Z629,(R u36 (R u4 Z1838 4) 36),Z3231,(R Z7072 u28 28)⟩,⟨(R u65 Z843 65),Z2136,Z3780,(R Z7357 u28 28)⟩,⟨(R u7 Z1146 7),Z2463,(R (R Z4893 u12 12) u76 76),(R Z7593 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1646 94),(R u62 Z2781 62),Z6893⟩,⟨Z679,Z1937,Z3380,(R Z7108 u28 28)⟩,⟨(R Z913 u84 84),(R u43 Z2196 43),Z3879,Z7466⟩,⟨(R u20 Z1193 20),(R u121 Z2547 121),(R (R Z5039 u56 56) u120 120),(R Z7688 u28 28)⟩⟩,⟨⟨(R u1 Z398 1),(R u36 Z1723 36),(R Z2874 u120 120),(R Z6936 u28 28)⟩,⟨(R u7 Z722 7),(R u7 Z1993 7),Z3519,Z7173⟩,⟨(R u20 (R u4 Z980 4) 20),Z2339,(R (R Z4778 u12 12) u76 76),Z7515⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2613,(R (R Z5310 u56 56) u120 120),(R Z7737 u28 28)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z1803,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6996 u28 28)⟩,⟨(R (R Z780 u8 8) u12 12),(R (R Z2054 u8 8) u56 56),Z3653,Z7258⟩,⟨Z1082,(R u43 Z2407 43),(R (R Z4862 u12 12) u76 76),Z7550⟩,⟨(R u126 (R u94 Z1536 94) 126),Z2660,(R (R Z5644 u56 56) u120 120),(R Z7760 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1606,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5866 u56 56) u120 120)⟩,⟨Z641,Z1898,Z3255,Z7081⟩,⟨(R u65 Z851 65),(R Z2161 u58 58),Z3824,Z7390⟩,⟨(R u71 Z1161 71),Z2489,(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120),Z7605⟩⟩,⟨⟨(R u71 Z332 71),(R u1 Z1666 1),Z2836,Z6897⟩,⟨(R u94 Z686 94),(R (R Z1971 u110 110) u118 118),Z3388,(R Z7128 u28 28)⟩,⟨(R u27 (R u20 Z919 20) 27),(R u43 (R u36 Z2244 36) 43),(R (R Z4734 u12 12) u76 76),Z7472⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2581 u58 58),Z5222,(R Z7693 u28 28)⟩⟩,⟨⟨(R u65 Z422 65),Z1744,(R u121 Z2956 121),(R Z6949 u28 28)⟩,⟨(R u71 Z736 71),(R u71 Z2007 71),Z3564,Z7202⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z2346 u110 110) u125 125),(R (R Z4825 u12 12) u76 76),(R Z7523 u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2632,Z5516,(R Z7741 u28 28)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z1816 u67 67) u100 100) u107 107),Z3117,Z7039⟩,⟨Z799,(R (R Z2079 u100 100) u120 120),Z3670,Z7283⟩,⟨(R u94 Z1104 94),Z2431,(R (R Z4867 u12 12) u76 76),Z7561⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2664,(R (R Z5714 u56 56) u120 120),Z7778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7799,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1566 27),(R u20 Z2675 20),(R (R Z5776 u56 56) u120 120)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R u36 (R u4 Z1827 4) 36),(R u62 (R u57 Z3125 57) 62),(R Z7058 u28 28)⟩,⟨(R Z807 u76 76),(R u57 (R u43 Z2095 43) 57),Z3715,Z7299⟩,⟨(R Z1125 u118 118),(R Z2448 u107 107),(R (R Z4883 u12 12) u76 76),Z7584⟩⟩,⟨⟨Z288,(R u94 Z1634 94),Z2761,Z6886⟩,⟨(R Z650 u69 69),(R Z1920 u69 69),(R (R Z3261 u125 125) u128 128),Z7088⟩,⟨(R u26 (R u20 Z875 20) 26),Z2177,Z3861,(R Z7444 u28 28)⟩,⟨(R u71 Z1171 71),(R (R Z2506 u110 110) u128 128),Z5007,Z7616⟩⟩,⟨⟨(R u71 Z368 71),(R u65 Z1695 65),Z2863,Z6919⟩,⟨(R u7 Z707 7),Z1977,Z3441,Z7147⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z4745 u12 12) u76 76),Z7497⟩,⟨(R (R Z1282 u90 90) u91 91),Z2596,(R (R Z5274 u56 56) u120 120),Z7714⟩⟩,⟨⟨(R u65 Z431 65),Z1758,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6972 u28 28)⟩,⟨(R u71 Z746 71),(R u71 Z2018 71),Z3572,Z7245⟩,⟨(R Z1070 u69 69),(R u62 Z2362 62),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R Z7530 u28 28)⟩,⟨(R u94 Z1475 94),Z2645,Z5571,(R Z7749 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7808,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1594,(R u36 (R u20 Z2682 20) 36),(R (R Z5820 u56 56) u120 120)⟩,⟨(R Z621 u5 5),(R u36 (R u4 Z1834 4) 36),(R u62 Z3191 62),Z7067⟩,⟨(R u1 Z814 1),(R u121 Z2126 121),Z3763,(R Z7322 u28 28)⟩,⟨(R u7 Z1139 7),(R Z2452 u107 107),(R (R Z4888 u12 12) u76 76),(R Z7590 u28 28)⟩⟩,⟨⟨(R Z298 u69 69),Z1640,(R (R Z2770 u118 118) u125 125),Z6890⟩,⟨Z654,Z1925,Z3372,(R Z7097 u28 28)⟩,⟨Z909,(R (R Z2187 u110 110) u122 122),Z3874,Z7456⟩,⟨Z1182,(R u121 Z2541 121),Z5020,(R Z7633 u28 28)⟩⟩,⟨⟨Z387,(R u65 Z1703 65),Z2869,Z6928⟩,⟨(R u7 Z716 7),(R u7 Z1987 7),Z3449,Z7156⟩,⟨(R u20 Z974 20),Z2318,(R (R Z4750 u12 12) u76 76),Z7505⟩,⟨(R u27 Z1358 27),(R Z2610 u122 122),Z5301,(R Z7733 u28 28)⟩⟩,⟨⟨(R (R Z462 u2 2) u12 12),(R Z1762 u100 100),Z3071,Z6985⟩,⟨Z758,(R u71 Z2023 71),Z3615,(R Z7253 u28 28)⟩,⟨Z1076,(R u62 Z2368 62),(R (R Z4854 u12 12) u76 76),Z7544⟩,⟨Z1487,Z2649,(R (R Z5635 u56 56) u120 120),(R Z7753 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7815,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1602 u91 91),(R (R Z2714 u84 84) u120 120),(R (R Z5854 u56 56) u120 120)⟩,⟨Z631,(R u36 Z1839 36),(R (R Z3233 u59 59) u64 64),Z7074⟩,⟨(R u65 Z845 65),(R Z2157 u58 58),Z3782,(R Z7359 u28 28)⟩,⟨(R u7 Z1148 7),(R Z2480 u64 64),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R Z7594 u28 28)⟩⟩,⟨⟨(R u71 Z322 71),Z1649,(R u62 Z2789 62),Z6894⟩,⟨(R u94 Z681 94),Z1951,Z3382,(R Z7118 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R u43 Z2198 43),Z3880,Z7468⟩,⟨Z1222,(R u121 Z2548 121),Z5041,(R Z7689 u28 28)⟩⟩,⟨⟨(R u65 Z415 65),(R u36 Z1724 36),(R Z2875 u120 120),Z6938⟩,⟨(R u7 Z723 7),(R u7 Z1995 7),Z3524,(R Z7178 u28 28)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z2342 u110 110) u125 125),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),Z7518⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2619,Z5510,(R Z7738 u28 28)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z1813 u67 67) u100 100) u107 107),Z3105,(R Z7000 u28 28)⟩,⟨(R (R Z783 u8 8) u12 12),Z2058,Z3661,Z7261⟩,⟨Z1088,(R u43 Z2413 43),(R (R Z4863 u12 12) u76 76),Z7557⟩,⟨(R u126 (R u94 Z1541 94) 126),Z2661,Z5646,(R Z7761 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z247,Z7835,Z247,Z247⟩,Z1614,Z2719,Z6387⟩,⟨Z644,Z1900,Z3257,Z7082⟩,⟨(R u65 Z853 65),(R Z2162 u58 58),Z3825,Z7404⟩,⟨(R u71 Z1163 71),Z2498,Z4927,Z7607⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u1 Z1672 1),(R Z2848 u56 56),Z6898⟩,⟨(R u94 Z692 94),(R Z1972 u110 110),Z3390,(R Z7129 u28 28)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u43 Z2245 43),(R (R Z4738 u12 12) u76 76),Z7479⟩,⟨(R Z1232 u120 120),(R Z2582 u58 58),Z5225,(R Z7695 u28 28)⟩⟩,⟨⟨(R u65 Z424 65),Z1746,(R u121 Z2957 121),Z6952⟩,⟨(R u71 Z739 71),(R u71 Z2010 71),Z3566,Z7204⟩,⟨Z1023,(R Z2347 u125 125),(R (R Z4828 u12 12) u76 76),(R Z7524 u28 28)⟩,⟨Z1447,Z2640,Z5541,(R Z7742 u28 28)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z1817 u67 67) u107 107),(R (R Z3118 u122 122) u128 128),(R Z7043 u28 28)⟩,⟨Z800,(R (R Z2081 u100 100) u120 120),Z3696,Z7293⟩,⟨Z1105,Z2435,(R (R Z4876 u12 12) u76 76),Z7564⟩,⟨(R u27 Z1554 27),Z2665,(R (R Z5735 u56 56) u120 120),Z7779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7801,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1583,(R u36 (R u20 Z2676 20) 36),(R (R Z5780 u56 56) u120 120)⟩,⟨Z599,(R u36 (R u4 Z1828 4) 36),(R u62 (R u57 Z3129 57) 62),Z7060⟩,⟨Z808,(R u121 Z2115 121),Z3733,Z7300⟩,⟨Z1129,(R Z2449 u107 107),(R (R Z4884 u12 12) u76 76),Z7586⟩⟩,⟨⟨(R Z294 u69 69),(R u94 Z1635 94),(R (R Z2766 u118 118) u125 125),Z6887⟩,⟨(R Z651 u69 69),(R Z1921 u69 69),Z3321,Z7091⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z2183 u110 110) u122 122),Z3864,(R Z7445 u28 28)⟩,⟨(R u71 Z1172 71),(R u57 Z2512 57),Z5016,Z7623⟩⟩,⟨⟨(R u71 Z369 71),(R u65 Z1698 65),Z2865,(R Z6922 u28 28)⟩,⟨(R u7 Z710 7),(R u7 Z1981 7),Z3443,Z7148⟩,⟨(R (R Z969 u67 67) u91 91),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z4746 u12 12) u76 76),Z7498⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2602,Z5276,Z7715⟩⟩,⟨⟨Z436,(R Z1759 u100 100),(R u121 Z3045 121),Z6975⟩,⟨(R u71 Z748 71),(R u71 Z2019 71),Z3574,(R Z7248 u28 28)⟩,⟨(R Z1072 u69 69),(R u62 Z2364 62),(R (R Z4837 u12 12) u76 76),Z7539⟩,⟨(R u94 Z1476 94),Z2646,Z5580,(R Z7750 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7809,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1595,(R u36 (R u20 Z2686 20) 36),(R (R Z5840 u56 56) u120 120)⟩,⟨(R Z625 u5 5),(R u36 (R u4 Z1836 4) 36),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7068⟩,⟨(R u1 Z823 1),(R u121 Z2128 121),Z3776,(R Z7343 u28 28)⟩,⟨(R u7 Z1141 7),(R Z2453 u107 107),(R (R Z4890 u12 12) u76 76),(R Z7591 u28 28)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R u94 Z1643 94),(R u62 Z2777 62),(R Z6891 u28 28)⟩,⟨Z657,Z1928,Z3373,Z7100⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2188 u110 110) u122 122),Z3875,Z7461⟩,⟨(R u20 Z1183 20),(R u121 Z2542 121),Z5029,Z7636⟩⟩,⟨⟨(R u1 Z389 1),(R u65 Z1704 65),(R Z2872 u120 120),Z6932⟩,⟨(R u7 Z719 7),(R u7 Z1990 7),Z3469,Z7165⟩,⟨(R u20 (R u4 Z976 4) 20),Z2334,(R (R Z4771 u12 12) u76 76),Z7508⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R Z2611 u118 118) u122 122),(R (R Z5304 u56 56) u120 120),(R Z7734 u28 28)⟩⟩,⟨⟨Z473,(R Z1764 u100 100),(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6993 u28 28)⟩,⟨Z774,Z2030,Z3618,(R Z7254 u28 28)⟩,⟨Z1077,Z2401,(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),Z7547⟩,⟨(R u126 (R u94 Z1530 94) 126),Z2651,Z5637,(R Z7754 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z7823,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1604 u91 91),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5857 u56 56) u120 120)⟩,⟨Z632,Z1871,(R (R Z3234 u59 59) u64 64),Z7075⟩,⟨(R u65 Z847 65),(R Z2159 u58 58),Z3805,Z7372⟩,⟨(R u7 Z1149 7),Z2485,(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R Z7595 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1657 u128 128),(R u62 Z2790 62),Z6895⟩,⟨Z683,Z1954,Z3384,Z7124⟩,⟨(R Z915 u90 90),(R u43 Z2207 43),Z3881,Z7470⟩,⟨(R Z1229 u84 84),(R u121 Z2550 121),(R (R Z5044 u56 56) u120 120),(R Z7690 u28 28)⟩⟩,⟨⟨(R u65 Z418 65),(R u36 Z1726 36),(R Z2876 u120 120),Z6939⟩,⟨(R u7 Z725 7),(R u7 Z1996 7),Z3531,Z7179⟩,⟨(R u20 Z983 20),(R (R Z2344 u110 110) u125 125),(R (R Z4813 u12 12) u76 76),Z7520⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2620,Z5511,(R Z7739 u28 28)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z1814 u67 67) u100 100),Z3106,Z7011⟩,⟨Z788,Z2071,Z3663,Z7262⟩,⟨(R Z1098 u30 30),(R u43 Z2418 43),(R (R Z4864 u12 12) u76 76),Z7558⟩,⟨(R u126 (R u94 Z1542 94) 126),Z2662,(R (R Z5650 u56 56) u120 120),(R Z7768 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z7844,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2735,Z6395⟩,⟨(R Z646 u69 69),Z1903,(R (R Z3258 u125 125) u128 128),Z7084⟩,⟨(R u65 Z854 65),Z2164,Z3830,Z7407⟩,⟨(R u71 Z1165 71),(R (R Z2501 u110 110) u128 128),Z4931,Z7608⟩⟩,⟨⟨(R u71 Z362 71),(R u65 Z1689 65),(R Z2850 u56 56),Z6899⟩,⟨(R u94 Z695 94),(R (R Z1974 u110 110) u118 118),Z3412,(R Z7130 u28 28)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u43 (R u36 Z2247 36) 43),(R (R Z4740 u12 12) u76 76),Z7490⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2586 u58 58),Z5234,(R Z7696 u28 28)⟩⟩,⟨⟨(R u65 Z427 65),Z1755,(R u121 Z2961 121),Z6955⟩,⟨(R u71 Z740 71),(R u71 Z2012 71),Z3568,Z7216⟩,⟨Z1032,(R u62 Z2351 62),(R (R Z4832 u12 12) u76 76),(R Z7526 u28 28)⟩,⟨Z1461,Z2642,(R (R Z5548 u56 56) u120 120),(R Z7743 u28 28)⟩⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R u36 Z1819 36),(R (R Z3119 u122 122) u128 128),Z7051⟩,⟨Z804,(R (R Z2082 u100 100) u120 120),Z3708,Z7294⟩,⟨(R u94 Z1107 94),Z2437,(R (R Z4877 u12 12) u76 76),(R Z7568 u28 28)⟩,⟨(R u27 Z1559 27),Z2666,(R (R Z5744 u56 56) u120 120),Z7787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15071 ok15071)
