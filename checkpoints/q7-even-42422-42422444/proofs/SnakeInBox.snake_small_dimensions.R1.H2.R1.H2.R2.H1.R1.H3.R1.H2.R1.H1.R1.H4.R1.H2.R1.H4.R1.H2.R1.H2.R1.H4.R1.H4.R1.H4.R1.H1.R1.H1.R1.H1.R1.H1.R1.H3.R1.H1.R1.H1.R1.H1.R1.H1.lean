import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37164 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8265042150715703230492) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 139653412798566) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 747672310303211528) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 972881979022753824) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 9150620983040286703660) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1130488178797658132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 6125012663782550487052) (lf 6510288969) (lf 6510288969)) (node (lf 1148555360443678910) (lf 882806693175001126) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10404224882845128286226) (lf 7379535399074901999670) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 96114251527134608588390430) (lf 1130512369127571492) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621479630) (lf 792714901499150356) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277119) (lf 1071965575314260038) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 9371954898024021098554) (lf 2617548835) (lf 2617548835)) (node (lf 954873085387358340) (lf 1130534363252768862) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870067985174806694) (lf 6272640665065582018582) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 9371927859933582409756) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 8486529217773582450784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 972878683709308936) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 828753601907441700) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 1130496975025029142) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905995) (lf 828752500785184780) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 91266445082662) (lf 3260685) (lf 3260685))) (node (node (lf 981886983952629915) (lf 9150449851752004452406) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 140200551833775) (lf 137999850209318) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958095064) (lf 8191093040436098662420) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 891817186803892286) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 8265096213702441074752) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 7305577260705321746440) (lf 44535120453701) (lf 44535120453701)) (node (lf 6644391979) (lf 855766397941694486) (lf 6644391979) (lf 6644391979)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 126455380754476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243183) (lf 1130494775062216712) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 8191246156226359771144) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 8781442902787499622436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85771907383428) (lf 125357748158536) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 1130496975293464602) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 101164465848332) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293467) (lf 891813893100847152) (lf 3293467) (lf 3293467))) (node (node (lf 103914386137229) (lf 8486511180285328752694) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 138001998348358) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139018789) (lf 999900282278887444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 972885278631592004) (lf 3490135) (lf 3490135))) (node (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 6125012661583527231496) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718439) (lf 84667764310042) (lf 17114718439) (lf 17114718439)) (lf 9371720694350722990108))) (node (node (node (lf 95118293082253) (lf 8486367059599694495788) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 1103463281961631756) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 882795693897973796) (lf 2007261) (lf 2007261))) (node (node (lf 2214780949) (lf 139652204838996) (lf 2214780949) (lf 2214780949)) (node (lf 12685107373) (lf 16443179040) (lf 12685107373) (lf 12685107373)) (node (lf 1008927827197329564) (lf 7305586274501646270484) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244331) (lf 1071953475720249392) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 8486403096093294919738) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1130514570298343492) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 693636808134836246) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 1071975465952804952) (lf 3391845) (lf 3391845))) (node (node (lf 1333122667527847972) (lf 125358553464916) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1486237360290619458) (lf 74773770272776) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 974899) (lf 90166933094432) (lf 974899) (lf 974899)) (lf 8264961085922410414108)))) (node (node (node (node (lf 548899) (lf 9371846795140289593372) (lf 548899) (lf 548899)) (node (lf 11068532859376786292772) (lf 8486511196778003169364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 8781397851398063046664) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 107757508788256) (lf 958565) (lf 958565))) (node (node (lf 2214731785) (lf 116560447045686) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 134702523645972) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 7305604284502109274124) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371))) (node (node (lf 87421711769747) (lf 8264979114614571089974) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405471) (lf 1130525563267301412) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621381278) (lf 891794094777696276) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408193) (lf 118759604551760) (lf 3408193) (lf 3408193))) (node (node (lf 6644097059) (lf 109964048269376) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 6051162634893771505672) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 7231871356900223533078) (lf 66527500755017) (lf 66527500755017)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 9371954881531346681884) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 9372063005305799114848) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7305766411889671651336) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7969741127546529169444) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1130507970141470742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625000986) (lf 7010510422517748121612) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211535) (lf 8781650069469870669862) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751548574) (lf 1130507971483648042) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1859683) (lf 7010510426915794632724) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 8191327250706466537534) (lf 3178833) (lf 3178833))) (node (node (lf 94569074278532) (lf 8486511185782886891584) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 666607518621007880) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363544824922154) (lf 882787997316579350) (lf 1630363544824922154) (lf 1630363544824922154)) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 7084387488397454164012) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452267) (lf 138001058430984) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 909801898499457032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 101166076264484) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 1736788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105016045559979) (lf 1130511268944838682) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869909) (lf 882782498147827724) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 101166881767472) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651873428) (lf 9372062982216054931510) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304816) (lf 134704671424600) (lf 106115624304816) (lf 106115624304816)) (node (lf 107598678076773038304034852) (lf 7453340371076686266388) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440987) (lf 999907975236288582) (lf 3440987) (lf 3440987))) (node (node (lf 126456052433063) (lf 9150539933640156676168) (lf 126456052433063) (lf 126456052433063)) (node (lf 99135754527523827993837576) (lf 7305604282303086018568) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17114718383) (lf 101165405175834) (lf 17114718383) (lf 17114718383)) (lf 109961632350236))) (node (node (node (lf 94568470151309) (lf 116559775957036) (lf 94568470151309) (lf 94568470151309)) (node (lf 3959873587) (lf 137998104789004) (lf 3959873587) (lf 3959873587)) (node (lf 6510288969) (lf 7010429357724455305228) (lf 6510288969) (lf 6510288969)) (node (lf 1810621) (lf 8191327236412815376420) (lf 1810621) (lf 1810621))) (node (node (lf 5972959255) (lf 136354072559706) (lf 5972959255) (lf 5972959255)) (node (lf 12684992669) (lf 138002265882656) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 6051225691885624573972) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 104465953325118) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1130525565549002822) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 747680004065984534) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)) (node (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 119860593516738) (lf 828752500516749320) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056437) (lf 999890383049900064) (lf 2056437) (lf 2056437)) (lf 8043618171436002656284)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 8412724223781565628506) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252492816) (lf 7305703361494888349704) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007253) (lf 108858631045152) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 134700107366420) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866671304) (lf 747674506507845644) (lf 123159866671304) (lf 123159866671304)) (node (lf 3350935) (lf 7231979452087373643814) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 9371783759039157452854) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117047) (lf 1130500274633703462) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018385) (lf 6125057704176870785044) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 118759604682840) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 9371846814931498893376) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 5534689829625983565832) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 7010555464011580047382) (lf 8121032805) (lf 8121032805)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 100067101294636) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 138002266234954) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 7453367386077380771848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 828755800930730020) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 1130522263792844822) (lf 12886417590) (lf 12886417590)) (node (lf 122610379350171) (lf 765688909446594572) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 972878685991010346) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 139650191573046) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 138000118448170) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 7305676346494193844244) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7969885260326791331908) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 9371972915721065496640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 6493929528659879837704) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 972859989864153110) (lf 7315693613) (lf 7315693613)) (lf 3506559))) (node (node (node (lf 13422952585) (lf 8264979109117012951084) (lf 13422952585) (lf 13422952585)) (node (lf 1450033) (lf 1130514566271811592) (lf 1450033) (lf 1450033)) (node (lf 6376071191) (lf 8191327221019652587528) (lf 6376071191) (lf 6376071191)) (node (lf 2056379) (lf 7231979450987862016036) (lf 2056379) (lf 2056379))) (node (node (lf 450583) (lf 1884262) (lf 450583) (lf 450583)) (node (lf 105015911211163) (lf 1130525562596212762) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 76972793921548) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 7969849220534656024624) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 8043645209526441345082) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 16443179112) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 7305793440084505690132) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277151) (lf 999907975907491910) (lf 3277151) (lf 3277151))) (node (node (lf 7046750245) (lf 8412724213885960978504) (lf 7046750245) (lf 7046750245)) (node (lf 119310502109321) (lf 747672307484590088) (lf 119310502109321) (lf 119310502109321)) (node (lf 1949932) (lf 882790196339834906) (lf 1949932) (lf 1949932)) (lf 123155772080156))) (node (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 1130507969470382092) (lf 12550824099) (lf 12550824099)) (node (lf 991321) (lf 666609716033650700) (lf 991321) (lf 991321)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972860937) (lf 136354475212896) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956091) (lf 16442523680) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 7010456383720266088468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 1071961177267748926) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1130525565817438282) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 82468741054486) (lf 135805726941351) (lf 135805726941351)) (lf 3391851)) (node (node (lf 102816082665643) (lf 139652607492186) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 8191093033839028895752) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 96764002959392) (lf 2056439) (lf 2056439)) (lf 105563585773596)))) (node (node (node (node (lf 106663500726404) (lf 8043735265026314502172) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577741) (lf 9371972930014716657754) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 855785093397463048) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 999917870841004064) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 1523770) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 137998775877654) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 891789696731185164) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 8191210143922015158310) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 8043645207327418089526) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 1130512369261789222) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 7231862348601457147924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162439) (lf 7305793463174249873470) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 125357211287616) (lf 15235080355) (lf 15235080355)) (node (lf 126457260597442) (lf 6124985639985762959368) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449976875) (lf 972878684648833046) (lf 7449976875) (lf 7449976875)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 1409068) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1130488177992351752) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 882780300735184904) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164312) (lf 7010555471708161441828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5704425491) (lf 1638472) (lf 5704425491) (lf 5704425491)) (node (lf 136352328261814) (lf 1130534358420930582) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 855785093665898508) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 855777393057972266) (lf 3162395) (lf 3162395))) (node (node (lf 10478164982626875817996) (lf 9371900852629469298742) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441187619047604256) (lf 1130514568956166192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 882806691967041556) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 909834883848290372) (lf 3539285) (lf 3539285))) (node (node (lf 6912598055) (lf 119860189937736) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 7969669054559328321544) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 101165404782618) (lf 1957999) (lf 1957999)) (lf 94568469331996))) (node (node (node (lf 1206980094371930116) (lf 7822284272944942678060) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11879702701) (lf 134699302060040) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315781190) (lf 5534689831825006821388) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2056429) (lf 8191210142822503530532) (lf 2056429) (lf 2056429))) (node (node (lf 10604437650) (lf 123159530176596) (lf 10604437650) (lf 10604437650)) (node (lf 9224227824150619963546) (lf 134701180551200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 6124994653782087483412) (lf 14832853149) (lf 14832853149)) (node (lf 3375401) (lf 882802290967740464) (lf 3375401) (lf 3375401))) (node (node (lf 6375612447) (lf 9150449853951027707962) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 138001460625470) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 891794097059708948) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 972888577166475338) (lf 3440993) (lf 3440993))) (node (node (lf 3288637449) (lf 9371981927318366765128) (lf 3288637449) (lf 3288637449)) (node (lf 118760746287240) (lf 891787497707929608) (lf 118760746287240) (lf 118760746287240)) (node (lf 1933488) (lf 747687700647411744) (lf 1933488) (lf 1933488)) (lf 139648446742556))) (node (node (node (lf 1695903) (lf 8265123224305089069100) (lf 1695903) (lf 1695903)) (node (lf 34638307680295) (lf 1130525561656688652) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 8781316788803793485836) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310388959) (lf 7305703377987562766374) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1261056276323024904) (lf 139653278580836) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 69823216672815) (lf 1130496975964553252) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862863) (lf 7969687075554907602964) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391803) (lf 108863999836230) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 8265123232001670463546) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 16845176912) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 6493992586751244533782) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309935)) (node (node (lf 102266259734699) (lf 139653010145376) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731147) (lf 6494001586253917896712) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 118759604551712) (lf 2056419) (lf 2056419)) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 548869) (lf 8412616103305648078876) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 139654620758136) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7969741112153366380552) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 999903577189629984) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 105565330604086) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 137998641659924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 828747003226963980) (lf 8120967257) (lf 8120967257)) (node (lf 1148555360443547838) (lf 891813892429758502) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10404368998033204142098) (lf 102266795671606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 96114251522628260181950494) (lf 1130514568150859812) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 101165002129428) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309887) (lf 111063023091786) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 9371972912422530613306) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 5460866824533992112136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 6494001593950499291158) (lf 66527500755045) (lf 66527500755045)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 8412724189696705167388) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 9371972933313251541088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 999900281473581064) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 7010510435711887654948) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1130500273559961622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 7010501415318493364236) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 8191327237512327004198) (lf 3293453) (lf 3293453))) (node (node (lf 981886983818403986) (lf 109963377180726) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 140200551833759) (lf 1130534359494672422) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101313244) (lf 738671709728833556) (lf 15101313244) (lf 15101313244)) (node (lf 3162443) (lf 972881979022901310) (lf 3162443) (lf 3162443))) (node (node (lf 6778363941) (lf 9150539929242110165056) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 666607517010395144) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545496207434) (lf 7969849206241004863510) (lf 1630363545496207434) (lf 1630363545496207434)) (lf 3473789))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 1130496974085505032) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 891787499989942280) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437720) (lf 855785095276511268) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954848892909928580) (lf 126457259802696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 1130500273828397082) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 7231979437793722482700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326235) (lf 101166881570864) (lf 3326235) (lf 3326235))) (node (node (lf 121506572181645) (lf 9150593966940080570422) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171377) (lf 138002266783818) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076773038304280644) (lf 101165002719252) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539287) (lf 999906876395864132) (lf 3539287) (lf 3539287))) (node (node (lf 100067236438178) (lf 139651399532616) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852041) (lf 828747002958528520) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 972862187813208090) (lf 16040911055) (lf 16040911055)) (lf 100066027552796))) (node (node (node (lf 774704907479523460) (lf 9371810775139363586092) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953460881) (lf 1130484879725854732) (lf 12953460881) (lf 12953460881)) (node (lf 6510288981) (lf 6272559594774731063308) (lf 6510288981) (lf 6510288981)) (node (lf 2007229) (lf 891802891542118436) (lf 2007229) (lf 2007229))) (node (node (lf 1543675913) (lf 123159932829786) (lf 1543675913) (lf 1543675913)) (node (lf 12685107357) (lf 16845832224) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 675621313334919188) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 882809992917844030) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 9371846811632964010042) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1130525565414785092) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 7010456384819777716246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 1071978764487688286) (lf 3424613) (lf 3424613))) (node (node (lf 1333122666856742920) (lf 126458065109076) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13826089154) (lf 6125057697579801018376) (lf 13826089154) (lf 13826089154)) (node (lf 679987) (lf 792724797103849504) (lf 679987) (lf 679987)) (lf 9371765730346996776988)))) (node (node (node (node (lf 1161964990027153412) (lf 116558702215196) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390292645) (lf 9150593983432754987092) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 828755799051681800) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 999906875724562464) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 119858981978166) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 138001058529300) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026697) (lf 693631313797922828) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 8412553067204515938358) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200686117051) (lf 137999715991588) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144036915530023070) (lf 81369229426708) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440961) (lf 122058139484240) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 8265042170506912530496) (lf 3422904355) (lf 3422904355)) (node (lf 6912811079) (lf 6124949611188743929864) (lf 6912811079) (lf 6912811079)) (node (lf 8121032807) (lf 7305658333195195957270) (lf 8121032807) (lf 8121032807)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 9371972895929856196636) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 9371981942711529554020) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 8191210127429340741640) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 8191102056431446442020) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 1572928) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1130512368188047382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955624935450) (lf 747674510937079820) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244303) (lf 828759099868315690) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 125356540198966) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751483038) (lf 1130511270018580522) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 7305658332095684329492) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 972881980096708670) (lf 3211601) (lf 3211601))) (node (node (lf 125355869642914) (lf 9150593972437638709312) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 675614713043927048) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 909809595080851478) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 9664798852) (lf 7379535393577343860780) (lf 9664798852) (lf 9664798852)) (node (lf 12819226791) (lf 1130507969201946632) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 972852292208951304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905573990584) (lf 972878685588357156) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 116558702747780) (lf 1785946) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648923) (lf 1130512368456482842) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 882782499758440460) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 7231979457584931782704) (lf 3211553) (lf 3211553))) (node (node (lf 990895282651873420) (lf 7379562422871689527354) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624272048) (lf 138003206307928) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909316706469) (lf 855765298430066708) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 108858631127110) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981531652258) (lf 8265123239698251857992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 693629114774667272) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452495) (lf 999900282681540634) (lf 140203773452495) (lf 140203773452495)) (lf 1277980))) (node (node (node (lf 94568470126724) (lf 119858310889516) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550856883) (lf 1130494775330652172) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 7231790286609372577804) (lf 8120967257) (lf 8120967257)) (node (lf 1126034063100707004) (lf 972867686445547556) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5972877321) (lf 139652607492186) (lf 5972877321) (lf 5972877321)) (node (lf 864795044787617948) (lf 16844980256) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6376087631) (lf 6125012668180596998164) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 972881985465417790) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 138001997692998) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 101165136347158) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)) (node (node (lf 3959791659) (lf 125358956118106) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 91266444738592) (lf 2007267) (lf 2007267)) (lf 9150422815860589019164)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 8486511200076538052698) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513262256791076880) (lf 7969786148149640167432) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023543) (lf 118753162035232) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 139650191573046) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 137998642249748) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007636) (lf 101164465258508) (lf 136354476007636) (lf 136354476007636)) (node (lf 3449251) (lf 7305766428382346068006) (lf 3449251) (lf 3449251))) (node (node (lf 120409073885339) (lf 7379562420672666271798) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117039) (lf 134702523793446) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018337) (lf 6272631656766815633428) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 1071975470918910040) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 116561118134336) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 5682263782215928414216) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258185) (lf 7969786155846221561878) (lf 7047258185) (lf 7047258185)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 102266124582956) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 1130480481410842632) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 882780299124572168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 7010528450110397169700) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 1130525562327777302) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 828759097855049740) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 101166479114282) (lf 3424537) (lf 3424537))) (node (node (lf 51129505521685) (lf 8412670160794827784246) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356162593) (lf 1130525563669954602) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 765693307493105684) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 8191246189211708604484) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642884) (lf 9371981922920320254016) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 828744803935240200) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 999881587628425238) (lf 1941733) (lf 1941733)) (lf 3539327))) (node (node (node (lf 109960827576452) (lf 8412553061706957799468) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362477613) (lf 137997836746760) (lf 4362477613) (lf 4362477613)) (node (lf 5973270551) (lf 972852293282758664) (lf 5973270551) (lf 5973270551)) (node (lf 958573) (lf 7305766427282834440228) (lf 958573) (lf 958573))) (node (node (lf 3691175955) (lf 2031736) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 134700510019610) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839366271999406669852) (lf 972854492306014220) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227943) (lf 855780693203468336) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 8265006138411358617658) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 16845832296) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 882786896194338836) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 8781650087062056714310) (lf 3318163) (lf 3318163))) (node (node (lf 3288653833) (lf 8486511190180933402696) (lf 3288653833) (lf 3288653833)) (node (lf 118760746303684) (lf 792708304429383688) (lf 118760746303684) (lf 118760746303684)) (node (lf 15973843120) (lf 891797395594592282) (lf 15973843120) (lf 15973843120)) (lf 125354795368476))) (node (node (node (lf 1433745) (lf 136350985551916) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 1130512367516958732) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 7969660049559096819724) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563640414) (lf 765703203097755686) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972959241) (lf 139653010145376) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956087) (lf 16845176864) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 7231817312605183361044) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567))) (node (node (lf 999903581552459926) (lf 8265096210403906191418) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571876035) (lf 138002266128458) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 972859988789952534) (lf 131407143297191) (lf 131407143297191)) (lf 3441003)) (node (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 738665112659066888) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 104465953177632) (lf 2023651) (lf 2023651)) (lf 7822284264148849655836)))) (node (node (node (node (lf 1089541) (lf 8265096193911231774748) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 9150621008329054142554) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 696403) (lf 882806691161735176) (lf 696403) (lf 696403)) (node (lf 8121147447) (lf 118754235842592) (lf 8121147447) (lf 8121147447))) (node (node (lf 96766755176584) (lf 116560715481146) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642742935) (lf 1103472078725873686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 76971182915596) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 855775195645329446) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 8265006136212335362102) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866551) (lf 1130514568285077542) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517664) (lf 7305649324896429572116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 882809985938522174) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 126456722931776) (lf 12013887651) (lf 12013887651)) (node (lf 126457663258823) (lf 6493920521460625080328) (lf 126457663258823) (lf 126457663258823)) (node (lf 7315480619) (lf 999900282413105174) (lf 7315480619) (lf 7315480619)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 116559775957036) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 137997836353544) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 7453376393276635529224) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583272) (lf 7305703376888051138596) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5704491029) (lf 116561655005256) (lf 5704491029) (lf 5704491029)) (node (lf 16644571321) (lf 137999044313114) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 101164465651724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195163) (lf 891806191687614506) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 8265123229802647207990) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926222913568) (lf 1130525564072607792) (lf 175926222913568) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 891813891221798932) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359063) (lf 972885277557784644) (lf 3359063) (lf 3359063))) (node (node (lf 6912663591) (lf 123158724870216) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745221) (lf 675614717875765256) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735143) (lf 855768595756744730) (lf 8523735143) (lf 8523735143)) (lf 8043555121041219354652))) (node (node (node (lf 1206988890464952324) (lf 8043645201829859950636) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12953460911) (lf 137997836943368) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856315781142) (lf 5682263784414951669772) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2056413) (lf 855774096133701668) (lf 2056413) (lf 2056413))) (node (node (lf 12215050386) (lf 125358553464916) (lf 12215050386) (lf 12215050386)) (node (lf 9224218816401005428890) (lf 137999715434528) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 6493929535256949604372) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 891809488611885104) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1130525565012131902) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 81370840432660) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 118754235842640) (lf 3490145) (lf 3490145))) (node (node (lf 7046832165) (lf 9372062992111659581512) (lf 7046832165) (lf 7046832165)) (node (lf 1663051) (lf 74772159660040) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 792723697592205344) (lf 974965) (lf 974965)) (lf 6863008536317934354460))) (node (node (node (lf 1695919) (lf 8486484153190006341676) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1130534357749841932) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 6124994649384040972300) (lf 5973385289) (lf 5973385289)) (node (lf 140204310257855) (lf 7969786164642314584102) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1261056276323008520) (lf 136354877866086) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 69823216672799) (lf 1130500274499485732) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862815) (lf 693635713455046676) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473723) (lf 972886383511928902) (lf 3473723) (lf 3473723))) (node (node (lf 6510092321) (lf 8412697184591615311930) (lf 6510092321) (lf 6510092321)) (node (lf 125907571875973) (lf 138004682096720) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 7010501420816051503126) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342703)) (node (node (lf 102266125508770) (lf 126459138850916) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 122058139484192) (lf 2056403) (lf 2056403)) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 286739) (lf 8486403079600620503068) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 9150566961834990714964) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8191102041038283653128) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 104460584468512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 109963377180726) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 1103472078591655956) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 7010456379322219577356) (lf 8120901705) (lf 8120901705)) (node (lf 1148555359906676926) (lf 909828290939273254) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10404369013426501156891) (lf 7822257256844736544822) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115691405495) (lf 137999715794980) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144037465621479582) (lf 855765297221861396) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3350935) (lf 972888582535184458) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 9371981919621785370682) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 5682227753418909384712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498697) (lf 828753600967917590) (lf 57731273498697) (lf 57731273498697)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 8486511165991677591580) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 9150621011627589025888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 101164197412872) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 134702523662358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 738667311682322444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 972868785957175334) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952621714) (lf 9150485880549023481910) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7084410014100092207262) (lf 1130500274902138922) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101313240) (lf 6272640663966070390804) (lf 15101313240) (lf 15101313240)) (node (lf 3195211) (lf 999903577189777470) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565667) (lf 9371900858127027437632) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 7969660047360073564168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545496207402) (lf 855766399552307222) (lf 1630363545496207402) (lf 1630363545496207402)) (lf 3506557))) (node (node (node (lf 139273) (lf 139649520484396) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 1130500272620437512) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 8781541966586139164680) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437688) (lf 882806693040783396) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558702747794) (lf 136352864600136) (lf 116558702747794) (lf 116558702747794)) (node (lf 1414164371814629402) (lf 138001058578458) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810525) (lf 855760901994168332) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 972878686393663536) (lf 3440925) (lf 3440925))) (node (node (lf 846763051944411276) (lf 9371972910223507357750) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 16443179088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280612) (lf 7231979442191768993812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359067) (lf 909835983359918150) (lf 3359067) (lf 3359067))) (node (node (lf 126455515504802) (lf 8412670170690432434248) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729796874249) (lf 7010456377123196321800) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 828753601236353050) (lf 16040911023) (lf 16040911023)) (lf 102265050841116))) (node (node (node (lf 85771571798148) (lf 109962706092076) (lf 85771571798148) (lf 85771571798148)) (node (lf 864788446912544912) (lf 1130485979237498892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901717) (lf 6493920523659648335884) (lf 8120901717) (lf 8120901717)) (node (lf 1941725) (lf 891802893152731172) (lf 1941725) (lf 1941725))) (node (node (lf 5972877333) (lf 125358956118106) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 138001460477984) (lf 12953559213) (lf 12953559213)) (node (lf 6510338139) (lf 7969669061156398088212) (lf 6510338139) (lf 6510338139)) (node (lf 3309867) (lf 891817192172601406) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 116560715481146) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1130514570432561222) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 693636812966674454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457381)) (node (node (lf 1333122667527847944) (lf 136353669906516) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14631420107) (lf 6272631650169745866760) (lf 14631420107) (lf 14631420107)) (node (lf 13651122103079349665842) (lf 101166210138144) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 7084387479601361141788)))) (node (node (node (node (lf 1204357) (lf 119857237147676) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 9371972926716181774420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 765686710423339016) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 107759119400992) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1130507970007253012) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 7969687071156861091852) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 101166210678822) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 8486340043499488362550) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691372719) (lf 1130534359360454692) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 972858889278324756) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 12348883024) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 8486403099391829803072) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347394) (lf 7010393326728413020168) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7047274569) (lf 747680006884605974) (lf 7047274569) (lf 7047274569)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 9371981903129110954012) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 9372063008604333998182) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 855758702970912776) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 747687705076613156) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 116561118134336) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1130514567211335702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765561280206010400794) (lf 828755799320117260) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260687) (lf 792726999885283370) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 126456051843126) (lf 51129505521691) (lf 51129505521691)) (node (lf 9371810785588483047582) (lf 1130512369530224682) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 827491) (lf 8781397857995132813332) (lf 827491) (lf 827491)) (node (lf 3244369) (lf 999903577860980798) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 9371954901322555981888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 6051207670890045292552) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 82470352060438) (lf 893029) (lf 893029)) (lf 3408255))) (node (node (node (lf 109960827576452) (lf 102266124582956) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 1130511267736879112) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 999873890375827464) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 999900283352629284) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1835104) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1130514567479771162) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 891789697402585100) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 7305766433879904206896) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 105565599039546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115490054320) (lf 134705074077790) (lf 106115490054320) (lf 106115490054320)) (node (lf 130307497435301) (lf 7969849205141493235732) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 1071965570347958342) (lf 3490139) (lf 3490139))) (node (node (lf 3288653861) (lf 8486484168583169130568) (lf 3288653861) (lf 3288653861)) (node (lf 110514274869385) (lf 693629116385280008) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712428351662) (lf 101165405372442) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 116558702215196))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 1130496974353940492) (lf 12282388643) (lf 12282388643)) (node (lf 794713) (lf 7305577262904345001996) (lf 794713) (lf 794713)) (node (lf 2089087) (lf 999889284209819684) (lf 2089087) (lf 2089087))) (node (node (lf 2214764553) (lf 125359358771296) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 138003205521440) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 6493947549655459119124) (lf 8523604059) (lf 8523604059)) (node (lf 3522861) (lf 999903583229689918) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 1130534361642156102) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127008828350631) (lf 855766396733489174) (lf 127008828350631) (lf 127008828350631)) (lf 3178857)) (node (node (lf 3959808043) (lf 126458467762266) (lf 3959808043) (lf 3959808043)) (node (lf 5436465227) (lf 738665111048454152) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 101166881308704) (lf 2007251) (lf 2007251)) (lf 9371783744745506291740)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 9150593986731289870426) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 792708308187611144) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 122052099571744) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 105565599039546) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 1130534358286712852) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354006204616) (lf 855760899175350284) (lf 136354006204616) (lf 136354006204616)) (node (lf 3514795) (lf 855775194034716710) (lf 3514795) (lf 3514795))) (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117023) (lf 138001058676774) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332689952801) (lf 6493992585651732906004) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 122058139566174) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (node (lf 113263121064130) (lf 666607513789169672) (lf 113263121064130) (lf 113263121064130)) (node (lf 8121032777) (lf 855785094336987158) (lf 8121032777) (lf 8121032777)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 105564659515436) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 1130484879457419272) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237843) (lf 7969876220142187741192) (lf 121510599237843) (lf 121510599237843)) (node (lf 1144050661371723958) (lf 765702103586127908) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 134700241584150) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 7010555458514021908492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 7231979454286396899370) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521677) (lf 8486457137089800208438) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028272) (lf 138000118644778) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 7010555462912068419604) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 891820485338775620) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 9372062987713613070400) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 7305586267904576503816) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941677) (lf 738675003700281370) (lf 1941677) (lf 1941677)) (lf 94568469331996))) (node (node (node (lf 1155085) (lf 8486340038001930223660) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 1130522262853320712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375923735) (lf 999873891047030792) (lf 6375923735) (lf 6375923735)) (node (lf 893021) (lf 855774094523088932) (lf 893021) (lf 893021))) (node (node (lf 100615985488019) (lf 2080894) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150620029098) (lf 137999044902938) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 5682272796012252938260) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 7305793455477668479024) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 8412580091001303466042) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1130512370872401982) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 882786897804951572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375457) (lf 1071965570348154950) (lf 3375457) (lf 3375457))) (node (node (lf 7046832167) (lf 9150593976835685220424) (lf 7046832167) (lf 7046832167)) (node (lf 110514207752328) (lf 101164196823048) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973843120) (lf 84669375315994) (lf 15973843120) (lf 15973843120)) (lf 126454307012636))) (node (node (node (lf 1695889) (lf 139649520484396) (lf 1695889) (lf 1695889)) (node (lf 837769598262853778) (lf 1130514566540247052) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769429) (lf 8191020978444014092300) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 828759099599880230) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261056276323024916) (lf 126459138850916) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 69823216705591) (lf 138004682096672) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 7305604288900155785236) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522871) (lf 107764488208452) (lf 3522871) (lf 3522871))) (node (node (lf 4362346525) (lf 8486457139288823463994) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 82470351667222) (lf 135805189808295) (lf 135805189808295)) (lf 3457387)) (node (node (lf 837765199746654370) (lf 126458870415456) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 8781388844198808289288) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 108863999754272) (lf 2023635) (lf 2023635)) (lf 8265006121918684200988)))) (node (node (node (node (lf 872488965) (lf 8265123215508996046876) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486564) (lf 9371981937213971415130) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 891813890416492552) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 122052770775072) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1130493676490096662) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189259) (lf 972854491231813644) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 8191246172719034187814) (lf 3195149) (lf 3195149))) (node (node (lf 837756402579759250) (lf 8412580088802280210486) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 140200551866543) (lf 137999850012710) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 738671708118220820) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227975) (lf 882809987549134910) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 136352327729216) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250626) (lf 828743704423596040) (lf 126457663250626) (lf 126457663250626)) (node (lf 7449894955) (lf 101165136936982) (lf 7449894955) (lf 7449894955)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 119858310889516) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 1103472077786349576) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 891787498379329544) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583256) (lf 7969786163542802956324) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670547) (lf 119860189937736) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 1130493676758532122) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 972878683977744396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 972870984980430890) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 9150566945342316298294) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421881) (lf 138000521297968) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 101165002522644) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 999906875724660804) (lf 3408215) (lf 3408215))) (node (node (lf 10847144912193109418018) (lf 125357748158536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 8781325793804024987656) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735119) (lf 882790193923620890) (lf 8523735119) (lf 8523735119)) (lf 8264916049926136627228))) (node (node (node (lf 1206988891270283277) (lf 8265006130714777223212) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 106114751766673) (lf 1130534357481406472) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419557378146326) (lf 666609712812425228) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056381) (lf 7305793448880598712356) (lf 2056381) (lf 2056381))) (node (node (lf 12215107735) (lf 126458065109076) (lf 12215107735) (lf 12215107735)) (node (lf 9224227823600260169882) (lf 137999849668640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 828744804740546580) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 891809490222497840) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 7822320309438543102010) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 138001460822078) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 972858890352525332) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 122052770775120) (lf 3514795) (lf 3514795))) (node (node (lf 7046733833) (lf 119860995244116) (lf 7046733833) (lf 7046733833)) (node (lf 6107553867) (lf 972852292208558088) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 101166075904032) (lf 958563) (lf 958563)) (lf 7084369465202851627036))) (node (node (node (lf 113261375897744) (lf 9371927868729675431980) (lf 113261375897744) (lf 113261375897744)) (node (lf 65425170161703) (lf 1103464382010146836) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 675616916899020812) (lf 8120901717) (lf 8120901717)) (node (lf 140203773386943) (lf 792724800862027814) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 134702523777060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612367) (lf 738671705165398036) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211583) (lf 999907981276201030) (lf 3211583) (lf 3211583))) (node (node (lf 87046201075363972919820304) (lf 9371927876426256826426) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 134705073422430) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 7969732112650693017622) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3482023)) (node (node (lf 102266259726498) (lf 139653278580836) (lf 102266259726498) (lf 102266259726498)) (node (lf 7449731143) (lf 7010510420318724866056) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 12348882976) (lf 2056371) (lf 2056371)) (lf 109961632350236))))) (node (node (node (node (node (lf 548883) (lf 9150485866255372320796) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 8412724220483030745172) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 747672311913824264) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 891820483057057824) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 1490998) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 1130496974890811412) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493385) (lf 7231817308207136849932) (lf 123709622493385) (lf 123709622493385)) (node (lf 9408965512754617893054) (lf 101166210482214) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10404369013426501148690) (lf 8043618185729653817398) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115691405487) (lf 1103500666968145956) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918371161129118) (lf 882786895388737556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375425) (lf 111063023288394) (lf 3375425) (lf 3375425))) (node (node (lf 3422871587) (lf 9372062984415078187066) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276696404100) (lf 630578716770140168) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274597) (lf 7010510428015306260502) (lf 7047274597) (lf 7047274597)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 9150593952646429409308) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9371981940512506298464) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 7231979435594699227144) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 747687703466000420) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 139650460008506) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 138001058545686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955625001034) (lf 828753600296828940) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162383) (lf 999890383721447462) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 9371846809433940754486) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751548590) (lf 138001058709546) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101296856) (lf 828753600833699860) (lf 15101296856) (lf 15101296856)) (node (lf 3342667) (lf 104460584615998) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565637) (lf 9371927879724791709760) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 8191020976244990836744) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630362445313294378) (lf 882787995705966614) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3539325))) (node (node (node (lf 598025) (lf 100067101294636) (lf 598025) (lf 598025)) (node (lf 12819226795) (lf 134702523547656) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 909801896888844296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 891813892295540772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116558232961156) (lf 139651399532616) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814563866) (lf 1130507970409906202) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510321755) (lf 7305793435686459179020) (lf 6510321755) (lf 6510321755)) (node (lf 3490077) (lf 999900284157935664) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 9371981917422762115126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624304824) (lf 16845832272) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076771388835266596) (lf 7305766418486741418004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 972886377069412422) (lf 3391835) (lf 3391835))) (node (node (lf 126456052375714) (lf 8486457146985404858440) (lf 126456052375714) (lf 126456052375714)) (node (lf 57730333745161) (lf 7231817306008113594376) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718415) (lf 855785094605422618) (lf 17114718415) (lf 17114718415)) (lf 105563585773596))) (node (node (node (lf 94567664820356) (lf 8486403088396713525292) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466419) (lf 1130488178260787212) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 828743704692031500) (lf 729173) (lf 729173)) (node (lf 1941693) (lf 90166933454884) (lf 1941693) (lf 1941693))) (node (node (lf 2214780937) (lf 126458467762266) (lf 2214780937) (lf 2214780937)) (node (lf 12953559197) (lf 138001997414432) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 675621314945531924) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 909831590682116158) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 119859250413626) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 138001997496390) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 738672804677025814) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506533)) (node (node (lf 1333122667527831560) (lf 139652204838996) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14631395522) (lf 6493992579054663139336) (lf 14631395522) (lf 14631395522)) (node (lf 2023669) (lf 972868784883023904) (lf 2023669) (lf 2023669)) (lf 102265050841116)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 9371981933915436531796) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 828759097586614280) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 108857020432416) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 1130512368053829652) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454554312) (lf 738667307118886924) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 1071957877524906022) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 9150422830154240180278) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 1130496976098770982) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051105) (lf 81370840039444) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522881) (lf 999917876880851032) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 9150485886046581620800) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 630578721601978376) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500738633) (lf 7969741119849947774998) (lf 66527500738633) (lf 66527500738633)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 9372062967922403770396) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 137997837049864) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 7305793433487435923464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 6494019616045590200356) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 119859653066816) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 137998776270870) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350227) (lf 7010528436916257636364) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293455) (lf 855785095679164458) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371806279240076607646) (lf 1130514568553513002) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 843875) (lf 6494019607249497178132) (lf 843875) (lf 843875)) (node (lf 3342673) (lf 891820483728162884) (lf 3342673) (lf 3342673))) (node (node (lf 125355399856260) (lf 8486529200181396406336) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745223) (lf 6124994647185017716744) (lf 57730333745223) (lf 57730333745223)) (node (lf 892973) (lf 8191327228716233981974) (lf 892973) (lf 892973)) (lf 3441023))) (node (node (node (lf 13422895236) (lf 8043618180232095678508) (lf 13422895236) (lf 13422895236)) (node (lf 16040583343) (lf 1130512367248523272) (lf 16040583343) (lf 16040583343)) (node (lf 6376071239) (lf 74773770665992) (lf 6376071239) (lf 6376071239)) (node (lf 2056411) (lf 101166076461092) (lf 2056411) (lf 2056411))) (node (node (lf 253975) (lf 1867876) (lf 253975) (lf 253975)) (node (lf 105015911276699) (lf 137999044706330) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 891789699013197836) (lf 6510321693) (lf 6510321693)) (node (lf 3326241) (lf 855780691592855600) (lf 3326241) (lf 3326241))) (node (node (lf 990895282651824268) (lf 7822284280641524072506) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1597507) (lf 138003608961118) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 855765300040679444) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178845) (lf 972886378143219782) (lf 3178845) (lf 3178845))) (node (node (lf 2617548809) (lf 9371927884122838220872) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 738665108095631368) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960177) (lf 882790194729222170) (lf 16040960177) (lf 16040960177)) (lf 119857237147676))) (node (node (node (lf 1216014783430770704) (lf 125355869110316) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12282388627) (lf 134702523580428) (lf 12282388627) (lf 12282388627)) (node (lf 729161) (lf 7453151215494289850380) (lf 729161) (lf 729161)) (node (lf 69826975096895) (lf 1071946878650482724) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5972959253) (lf 126458870415456) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244535) (lf 138003608223776) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523604047) (lf 828747003763834900) (lf 8523604047) (lf 8523604047)) (node (lf 3309873) (lf 104465953521726) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 138002265931850) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805726941383) (lf 891795194289324054) (lf 135805726941383) (lf 135805726941383)) (lf 3359083)) (node (node (lf 10994520702001000833058) (lf 136354072559706) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5436465223) (lf 7969732104954111623176) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 972874282441244704) (lf 2007219) (lf 2007219)) (lf 7379562406379015110684)))) (node (node (node (node (lf 1597603) (lf 139648446742556) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 9371954915616207143002) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791027728) (lf 8781442887394336833544) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 8121147495) (lf 6979977248) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 1130488178931875862) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007624) (lf 882782497342226444) (lf 136354476007624) (lf 136354476007624)) (node (lf 3547567) (lf 7969849215037097885734) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 7822284278442500816950) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 1130507971215212582) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332287299617) (lf 7010501419716539875348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 130854232637544) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 123158187999296) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278210) (lf 6051198663690790535176) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13282196222757368004680) (lf 101165136740374) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 109962706092076) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 1130485978969063432) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8191237149027105013768) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 828759099465662500) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 137998776467478) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 792710507210866700) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 7305766430581369323562) (lf 3522841) (lf 3522841))) (node (node (lf 10478164982626875818004) (lf 9150539923744552026166) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028256) (lf 1130534359763107882) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 909834882237677636) (lf 3490133) (lf 3490133))) (node (node (lf 6912532515) (lf 116561655005256) (lf 6912532515) (lf 6912532515)) (node (lf 57729796874309) (lf 675614716265152520) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 747682203089240090) (lf 15906676909) (lf 15906676909)) (lf 7084324429206577840156))) (node (node (node (lf 9887652997286160605188) (lf 105564659515436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751783085) (lf 1130525561388253192) (lf 106114751783085) (lf 106114751783085)) (node (lf 7986536471) (lf 1071931485487693832) (lf 7986536471) (lf 7986536471)) (node (lf 208914994790492) (lf 7969849213937586257956) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 100066162565266) (lf 119860995244116) (lf 100066162565266) (lf 100066162565266)) (node (lf 9224227824150620029082) (lf 1130534358689366042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 675621310113693716) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 882802289357127728) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 8486367067296275890234) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1130514569895690302) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 891794095449096212) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408225) (lf 111057654382666) (lf 3408225) (lf 3408225))) (node (node (lf 7046750217) (lf 9150611991234194735176) (lf 7046750217) (lf 7046750217)) (node (lf 118760746303624) (lf 882780298318970888) (lf 118760746303624) (lf 118760746303624)) (node (lf 1949872) (lf 972862188887408666) (lf 1949872) (lf 1949872)) (lf 136349911810076))) (node (node (node (lf 1433759) (lf 8265096202707324796972) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 137998105182220) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 666609717644263436) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563509310) (lf 7010555472807673069606) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261056275651919880) (lf 136354743648356) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823216705583) (lf 1130494776941264932) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195679) (lf 693635711844433940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359035) (lf 107764488405060) (lf 3359035) (lf 3359035))) (node (node (lf 6509830173) (lf 9371900854828492554298) (lf 6509830173) (lf 6509830173)) (node (lf 125908377215173) (lf 138003608223824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 6125057705276382412822) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3285391)) (node (node (lf 95669055742114) (lf 136354475212896) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989323) (lf 6272640657369000624136) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 12348686368) (lf 2023603) (lf 2023603)) (lf 8486367050803601473564)))) (node (node (node (node (lf 2483101701) (lf 9150566931048665137180) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 9372063002007264231514) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 745555) (lf 101164197216264) (lf 745555) (lf 745555)) (node (lf 1040503) (lf 6494001601647080685604) (lf 1040503) (lf 1040503))) (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 1130494776001740822) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 6125057699778824273932) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 891803992664358950) (lf 3244301) (lf 3244301))) (node (node (lf 981871590655615122) (lf 8486367065097252634678) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 140200551866527) (lf 1130525563401519142) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709958095064) (lf 7969732111551181389844) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 891817185193279550) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 139650862661696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 7231790284410349322248) (lf 1646665) (lf 1646665)) (node (lf 7449698347) (lf 7231979443291280621590) (lf 7449698347) (lf 7449698347)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1130493675550572552) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 7969885227341442498568) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693419988130267224) (lf 792723701350400036) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 117108525670533) (lf 123158724870216) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115755) (lf 1130494776270176282) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029609626) (lf 999900281742016524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 855785096081817648) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 9371927874227233570870) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 138001461477438) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971941) (lf 972878684514615316) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424599) (lf 107759119499332) (lf 3424599) (lf 3424599))) (node (node (lf 127005875298467) (lf 126457259802696) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 693629111553441800) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 891797393312579610) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 8486276978811053899804))) (node (node (node (lf 86321394720901) (lf 8412580083304722071596) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953460909) (lf 666609718516678668) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856315682838) (lf 6051198665889813790732) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 2007277) (lf 882795692287361060) (lf 2007277) (lf 2007277))) (node (node (lf 100066162565266) (lf 136353669906516) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559227) (lf 138000118136864) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 7010438369321756573716) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 96764003221552) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 8265042167208377647162) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1130534361105285182) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 999880488116797460) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 999917871512141912) (lf 3375461) (lf 3375461))) (node (node (lf 7046832137) (lf 123159530176596) (lf 7046832137) (lf 7046832137)) (node (lf 6107521091) (lf 999873890375434248) (lf 6107521091) (lf 6107521091)) (node (lf 974931) (lf 972867685371379744) (lf 974931) (lf 974931)) (lf 100066027552796))) (node (node (node (lf 1187857) (lf 8412724198492798189612) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1130485979774369812) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 6051225687487578062860) (lf 66526963769417) (lf 66526963769417)) (node (lf 1148555360443678942) (lf 855785095410728998) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 50031738724379) (lf 139654620758136) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 1130507971080994852) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612319) (lf 747678904554356756) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244351) (lf 108864000032838) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 8486511182484352008250) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404162) (lf 138003608305758) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720617126) (lf 738672809240461334) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359091)) (node (node (lf 1417261) (lf 136354877866086) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7305658325498614562824) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 104458973855776) (lf 1859795) (lf 1859795)) (lf 8043681221830785957916))))))
set_option maxRecDepth 524288 in
private def p37164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba7c6c06f082a3e3435350f584861742879d0c1067543c604b8264a1df194410581faa19b038c86650ed849a174a828c28b06912bb60c6905095632bb455850eb82da035a874c2c10201439e16081eea1cb131c20f84e50951438e2728a22a1c31934328816921bf090419550a38c0e428a86ec5c3201d436e129833aa163197432d864f0ca2003401d8037216143661788334a1af197432c865121ab089411190d3847a07f2868c651217d433e3d686f98f3e1be2847cf7d014a40ac8478a7f219b03b454c50cb805e3ed2864c25f0351431e39787050d4943161ab83948dcb1b943a986a2a187025c10b826480c7025c10b8062a1831e3438550bf832a09140fe50bd8a1a140285dcab30ce22ae285cc23f038542de31d90b58cae1e2c3cf879c8dbb1df436e50b3801a00b4858c14f02454096812817c95db2bb454c80f3146d2bb607580e914752ac65588aed01ce2952857c07120b542b605180daa157196c291463d8c0e107423e84c90c791a5634a8736a15308fc80b50a78eb2146a852c64d0ca20d0419350a38c2a18ea3a3c79f0e8d3fce2dc85d28def3fcc37b478d8f1e1e32850c6af00dd427e563902b155142768158ac48e831d043ae87b08e671e7c399509b87d22d5a84cc61f09d219da84bcb5707f22d7a849c651212542560b4832ea12707ec0fc801300ee3df2815c167205504ee3278651014a04ec091509184d20bd4162508f81ce038c54147a98f561ea47ff508d9582167c56645058a0a28e283ec3fb07ee41f2845c64d0ca205b4146832ea047029481e4a8180e2408a533d08b1502298c0948a66950304c40958a80a1172a0c55d812f14d1422612890878cb21762817c16d205d41e683c8a9702a62a62842c64f165e3ecc59650838f0e1b4a045c08b010a28ca840c16d051a037283fc64f14a23ecc527507d96363ecc58c507b80f20cba83cc15502b62aea34ec7990d3941de3278abf159a15847d98aca9f0b179432b8f850efd1a6634c8676a0eb181c34c8ffe80c700dc03150738f321b7a838c40720c141be0a9812b00de0164836c6a70f2e1a6a835c3f907fa2d92348c71f00de1a4435850698d5601ba833c06f071a1aac832c7870e39418e32783e4a0c3193c326850aa0bf004c0fe505d9f662da282dc02f00951bbe03786af04aa1a3e34786eea0b3056c0af8ab2a0af167c55650558b762102829c3910aed4146125828b03851afe3bb86bea09f19642ea504d8ca219341a0828b064d1b463cb86d0a0971e6435d50498cba19643288221044a091c823c18f03f9409603790250d914116328864f0241410e1978241069941060388264a07f0254025503d82d23df281dc0a301ad40e632881b2a06f1a3c36a5031894a40c281ac02d009540ce3d687718f3e1dc2818c3e516e940be14680d6a05b1b54037868f0d5d40ae328864f204d06ce12381f8835706ac00781b2a0530f44027502781560492812c7970d4d2a56093812902562a5453d9023806a018a810c64f07f60fdc80fcb6d1f662dd280ec6510c9a406e0388073065d40661259017831a070a80ac4e30a45404e30a867520233de431c500f8cb21742806c3570731402e0089009802e06a234cc7a90d321e6e3cd86569efb19443278124865318547be4327865201dc193500780f20caa37ac5c10d011a5e34b86f4a00b065c0cc86048c87183424586428c7b10c439b863d0d2b1a543c95003899e05dc28d500181fe04da7ffc6150ced3f767ee86f68d271e34349870b06691a2e345872908213ff603d85089ff718b430682af0c8d3fe60c980189fef188433b4ff582f60cda7f9c6990e0e0cda7f8c33705023fbe38386f18f561bc27f6c7330f3e1d5a7f5c179066d3fa6303863c9fcf034414047838f061792362c6c50e6b1e3c39a4fe58c9a18a43404fe389f23f4a35ac6950d693f86023846f17713f7e1a085d68e8b1eac3a24fdd8f561e227edc60d0c851bce34986f305013f6625485e50e921e3c3c1473b8f561cea7ebc65105ae0b6413881f69fab3f443024fd384c6096c03e4fd18026005429d4fcf833a09240fb4fcd8c4e11b47e5c0d108b53f26173866a9f8f091c0fa4fc5848a07da7e1c5f30bd6122432147598f1a1e3c3ac4fc18c1e153c33284449f7f003400a83809f7b06440c78faa9f770b5c7d5818f1f73091c0fb4fb786160b5a7dac09900953ece200835f07d13ec64f2859113c13ebe7d78c4b075630fa7d7cfa7189e0ebc61e4fad8182004c0d742db8ca20b8416d4fab8ca20b6a7d4c07100ea140a7d3c3c10752310a7d2c6570ec61e3c3d041938322064c3024fa388020e527d0c40307d13e7e31485009f3b17442ec82431f37102c03e4f99815210aa324c62b0c913e5e1f684128c9712343254f958c1a192a7c9c60d0c52191a7c8c09900993e3e20787191f1b1e5c394450594a2129452b45018a0a01e42804f8b8cae0cd43ce879f0e113e2630d84830c793e1e32b87451f0b1eac3cd4f83849207e27c0c6070c7615147bfc78b0ec31e7c3b046eb8412195c375877d0f453df631d8f7b8cea3de63c48f778f561ea27bac6070c3211c431e4f738166047a7b8c5ff0bea15f42bb8f6f849a070a7b6c6070c3618f27b5c423084a00627b4c26905de0b0a7b3c195048a072a7b2c4c709ca107c25341e18376078231cc6070c71) (ReplayFast.packedGroup 6 0x1e432680770b9a156413c90d102a2193c586849f166a2de411983ad00de1aac3c3871d07ca0e341aa8b72893f2c3403c864d00ee17342ac827921a2193c1d9849f208e0e341a7835507d22ba2823c1510e3a1e1c355806f204308cc56f449f80f2054413c90d100ee19342e68559161a0ecc5b1864f2042411c20a850d093e1c743c386ab00de08cc2808b32893f193c326838d06aa140424f5047a0422ddc0b7903181ce2aba810c07902a209e48688a8300ee19342e68559161a0ecc5b182ed210e138c0b9910f03ba2c145a38b75852242a25b1c64f0e5a1cbc3c387050e3a1ac41c6806f069e0d5411983e9165d2cf628a8f8c961b2c345ae816d15e6039c55b4b0d961a2b948438279209a2b8a586cb0d09c605c453ac0e714e92c4685e8414961b421c13c8b0d16b641345a74b0d876601e432680770b9a1564588816d01ce2c32588c0790c9e2d6428a84150e5a1e1c38e838d069e0d5484d4b0da10e09e45418173209a2a9a57dc64d22610f7e160800707be041a57bd06316c9127e03c864f16e23ecc1f48b69069e0d6424f4ac99f662dc2561d06b16da0fd45ba4a7596b605bc554459d8d4e01ba13cc27915ba02242ce8151227e2c7c83e806f0d4e1e5c3948b21163a29c628a83c5082909e613c913f226d269e1fb8b6e84f3269c13c913f1506074c0e781d715e62b5459e80790c9a01dc2e6865b0c9e17e42f886510afa2c2c2918b791f6643bc28a8b73166a1294518c2c112f1269e889816d22211676889816d0b3a08dc888459da22605b458b8233045a2c3c58890ef1642077457b4279a22605b413c83ff87fe08e411d8b1687ff2c8c11b8b5e84f3448c889816d227e01dc328827916462bd45af8b8107fe2cdc0fe818f039e2c321ffca8315ae0544810806f0d521e6436f86bb00f201c432782c1030a07bc0ff8a952062041213cd123227e193c13c8b1f07fe0fe41fe84a3a0ba2dc21ffc3ff1666054403c864f00de1aac3c3871d0b3e2dc47d983e916d20d3c1ac8561093f44245b143ff80ee19440fe827d831e073c5844279a246444c0b681510cba193c32683ff093e0d2413c84a300de1aac3c3871d04fa269c56e8b1716362c44338859c934f01dc0e981cf15f5167619984a5134d128e54184a284f3127c541827909472afc0e98ac2893f0ffc8918a8302a201e4327849f157e128c560908d00de167c7d983e90d5641dc565834f06b21e1c564871d2211128e54190ef039e2af224fc279093e2b740e79114893f0ffc891815100de1aac3c3871d04f209f435687770ea21a9c3cb869b222605b403b8651094619c424f84a5165e07e487d81ff208e29d2251c0770ca22ca40fc90fb03fe411c538449f82a213c428a8b31150601dc32e865b0c9e193487d814b02ee208213ec07900ee193c32883db07d2005c1a7835903fa2cac587827d210909e61ff912302a201bc35687770e02444c0b680790c9e0f9413c427d8ac2442213cc15104f2167c5ab42798c9e19343288671058225f418184a50946127c2ce8599163628c413e82791f0944f62cf8ae8a227444c89e513fa22605bc89eca9f03ae2ada89dc0770ca205fc0c281fd1541447632783f907fa447288cd11900dd44e612f9038a25b05c45725113a22644b23c0c79f0f02179289bc1d716fd44ae0ff81ee92a301bc35387970a021ca42868414927f193c3268651127e0bbc179897c9233193c32686511232269c17a8950a24f00ec06050cd84be0d22858c2c105f9411e00e812b00ad2a8e59b90ef16192a0e5519047225a01e403b864f0c9a44dc89590d1208e449c8238169205605443278651224643340738ae522722a0c119801d014a01bc09186a7024e1e5c34d805703fe08148588adaa27329a409d8a82a163063485881a8a26f411c0b5913581ce2bba899c07900ee19341fa83f916d22e04898c5730b9944be2cf8b70a25b039c56e507d8c9e41f2895c3f707fe0fec81085cd0ae60f945b2512981ce2b92893c0e715bd449611d8b36a24702240468aeaa2432be40ee8b34a21715cc58081dd16d544261d3838ca08f40ac0b58ab3208e05a45548aa3153e43445508233153202240a8806f0d5e1d4c3bc86a70f2e1ca403b9109153a06340e2855922162ae42b98ab715562abc1d9910f8a2a1052885c6710b7d442681581dd156d2a8e0b581692056054403c80770c9e17f42f8864d0ca206d4156910f22262a645548ab3011208dc8238aa3221201bc53286a70d5600743cb87870d361b4c0e78a9d21de2a840c2910b037a048c2ac81270b9a015c55c81eb0ce22442551d02b2226074c551511f87fe408249fc64f0c9a194449f82f1120d44765748fb315cd444e0eb9112a23743bc59a51198d5a445e3bb8700a22b2b7c8778adaa227039c579510f82d2443c13d911183ae2d72887d02b02d62acc8238169155208dc54c808902a2193c328806f0d4e1e5c34d910914ca00748668a7f014a048c0938058a21b0cc40ff8264a21740ac54c80a514fe04c402c5109a0562a6409d80ed14fd411e32783f707f62ab47d98aaa964b1934328824121292bee3288afb208e2c92883c28d214944160519100a207090c2e650ef831e43ba880c16f01b11c563c38714a1ff063c11050fd814640ba38fc7050e3d43ee328820d03f141b6836806ea1f3063c0d450f78d52)) (q (ReplayFast.packedGroup 6 0x17c432682430b9a41c42be4b6b8c9e193403185070a1a09345b5511d847e2dae13c8afb082a0f145b5511383ae2de2540c2431501442e2058b7aa1f70ccc3f74b11a1a2193c3268b10a1d3018c8304b1196620eb45884aa3966e434459181cf1545425e84b8b6521370fb45b3509787ea0fbc5b7504f8816142a580d09702ba0b04827864f1f662e045b483fd046a01bc35587870e3a1b4c84d86ad0eee1c0411f8b77160241642ac81c904ee16ec1814b018c9e2c0284dcb81046a2da40318b1f030a15840de827704f60374559509781122bba845c23d21f5415e8268b469677443c56e4b398a2a2b9a580c34f07cd1abe03786af0ea61de42df498196de196c32686510a462ba428a89809507403c3278a7515062c04121824d1676074c58f4b0195062ddc580905716662ce482ec15315dd2ce632685cd0ab22a0c5b880630ca241ac5ad832f1672417483bc3ed06aa4162835c64d0b9a15641f6808d046601bc35486ab0f321e1c35d871d07be416482ecb6915f644dc58f5059875a0e3282bca8304f92c065418b7116ee10245b48b0116b609f4599905d20ae416282ec65100c6193419583ad15062dc40468b5f04522cec1a08b4e96bf0fb454a4b3996e20fb4046871d0f0e1aac0378231163e0a6c57780e716192c06541840916d20eb41f6808d02ba09f45998233152b01bc34586a684fb1944868827c95072a0c126824300f6129432783e51672074c58d4a838c9e2a541f2864d152a2a0c25280630ca22d5c1958fd3210d2a5654184a5081210145b28b0108aa2c32541ca950c9e2a0c1198a75094a057c5b7808d07e201bc35387970e522d7c82e8b6515f62c6c0eb8b72a0bb0fc404683ad09ca10525afc4a516de02340af83f100de1a9c3cb872908122d941d68b6f07e21934328897109ce103a54aca9516be44d45594b5f8c9e29d42528a95161a039c5744a95952a2d7c5ad824f20af422c5a74b5f8ca20b0459990d1049209f60fe827d163d2a562528a950c9e29d4580cb57049e422c5a14ac38ca209240fe80170c9e10141f44a9585822a0e252864f14ea127e3288b2f21a2092424f4a818afa173253ac40507c9127e0fe8b1b031e073c581427995f62d9a031d12304f22a0c03c80770c9e127c0318acb1f662bec83b45bd957216f45af4a7195562cb45aa85bd81420b04083406380c6127c13c815100f201dc327864d0ca229c40b8816f07ba426c5408a751f66417454a86bb0f321aa40378b01212e0b044be80e70b7a2bd254ac103020a02841608aa89503426c538817100c601e43278651024e41ac5408a951f66425c1608966952b418c5614a81824e41ac84d807700f209e424f8a7102e20f740b78063210e0544038864f00de1aa43cc86bb0dbe2a545408fb320ae028408382c122512a065aa82c1150141ae84d8a7102e241aa84dc07700f209e45388afb14e929c6538900ea0fb1ab43bb875116522b7c5998b370ce213c428a8b30959319c48974a9595ea2d7c54a82c103fe041c00281ee94e309e424f8ac902a201e403b8a7120fa1cbc0b6870507ba1ac6358806e961b2acc2528aac85ff2e04252901e80c7127c13c807900ee193c17f817102de0f740318a751f662bec58080e722152c0655c83f9155929d60b7849f16010f761ee8233046a2d5457d8b5e87bb43445948b2d15f62c32031c06305fe05bc0b8849f04f243440a8807900ee193c03786a90f321aec1ee8fb315f6417453a81010142415c55c4a7585fe41740b884e3058229d282ec27921a2417456f43dd95562cb45aa80a121d1018e17f816f00c6426c1ee910ba23a2bd21eec49f00f20f741fc9063217b039c55643dd87ba407a84dc49f04f201e403b8afb16032b9c0738aaa80c70bfc0b8827921a2442c0318a7f961a444a031c2ff02e2442c07f8127093e421c0a8864f00de1aa43cc86df20d62a047d98063227a2bd2031c0ff024e05bc843827921a204a409580e714fe299403190bc9503049c573812902562a3c53980631502426c580506b84f2434424f90871652421459b906b00c64482885c127093e421c13c807900ee19342e68afb15ce04ac539806322150bfe17f900f20fb421c13c8a8302e6413424f807900ee2bec5a042ff84f2127c56490d1224a0544327816d22560b04119806f225a1a9c35487970f321ca435d86df14e2040400281ef03fe44fc0a8806f0d5a1ddc380849f210e01c403b84a5203e19c483e82fe959301e403b864f2282447c5b491331591450657d8b6907e22d9a896c27921a2127c892816d225608cc0a8864f00de1a9c35687970eee1ca43808a71225a44fe5b4913197023ecc897512da25608cc160864f094a407c33882ff02ea2b9c7d9913ca03f193c80f4a71893e09e403c807715f62da45738b6b14e22d9a895c64f16aa2d6c7d984a516ad449684284a51665444e594823516bd29d653a912c893f127c80750bb8c9e1934328911312fa041c05090baa2270b04550911188aa2cca884cadf02522a1a85ecaa114ca2a74540909b830644aa846c1c904ca09dc19882fca0fb0cc4132507784f243445418ad7a11a2b5a82ec27921a24172835c27921a22b7c5418ac10cba196c536814b0256411c599905d82de039c55050478c9e193433884a510412c361199124893f01e4327849f07ea0fbc1f28b6e893f) (q (ReplayFast.packedGroup 6 0x2d645a0897d8c9e193432882c10ce225f2580cb7b155310245b34a7f87ba001c82b83dd000e08fc8688a7f15522d64591800721a208fc1ee8a7f16d62aa632685cd166215645ac914716f208cc1d9906694ff0f7400390d116722db453f806f16b20f745b6800721a22aa458084032216167c5b74b6d88162dda59cc3dd000e43445418b3916b20f745b5ca830c9e19343288b6b058225f43388b7a96d70f7400390d116612ce62028b6f16b22cc41aa82330e4b01bc278d0bb0d510f76003823f00c60f7424fc15d22890f761ee800700c6193411f8651065613c47e943dd89e2001c11f849f07ba01bc35387970e521c9459c8b63a1a2018c327864d0a162d063278b6922622cca59ccafb16d62da2392c4f1000e08fc24f83dd00de1a9c3cb8729201e13c40038afb1672447224fc4f1093e1c948074b23800e4344031864f0c9a142c580cb8116662c048974725800e08fc86890e916b6193c599906b07ca2dc224fd00f075a001c8688a83093e2b9427182f71679127e003823f09e219342e6855921a20eb43278725146201bc1f2849e8e4b2d8c88744f1800e13c48268725201e10245a04725a01e13c4003904d08162d3c278800700c6193411f8651065e0a6c205865b0a460bb48a290d1150629cc392806f03da2c86327864d0ca225f427489788e4b1014278800700c6193411f8651065e0a6c39290bd15d11c9635487990e4a2a0c58cc35507c12c4612f806689e313c48074ac99666101c5964aa9a1a22ccc35387970e522c42278c00721a22a0c205840508121d442788b55165a2d94119806f0d521e6435d872507be0f823a8c15d02be2d6a278c75100de13c45548233167d2aa600390d109e22c9a17bc65b0a2a148c17b475189e20eb4205800721a21a9c3cb8729082a2d3c5938b3f1506193c3268651058213a44be44f1880a102c003823f21a213c403785c303920a443a88a7304662a8e22a8aa894e711545504a31a0422b92278c4f1000e08fc24f855903920a445778455153113c600390d11506196c29184f100de0bdc28a875196b608cc59942f78c9e19343288979142e07b417b8b2889e3001c1d6823f0d4e1e5c394849f0ab20724148910f01ce2aca24fc6ab0f0e1c7435487990d7641dc82c849f16ad001e031800707d61d448078a8120e213c23a8c3eb07de41841ff40078ea21944003824100c619347e9832a8ea3403c031864d000e0904328832b06822d1c003840b134e1024328824100c6193419583410ea22d024d3c15f20b91d4600386510482018c326832b06822c5420580070ca20904031864d06560d045a78007080a194412080630c9a0cac1a08751046228c45a18355134e41da518c6510abe097c0fc8b34934f2a0c8a44751875a018c32682410ca20cbc13b806f0d4e1aac3cb87870e521c74369875120b200240de47518abe446a278c3eb0c9e2a047d989a716ed001e00384f08b7b04ac82344f1a2262c72003c00700c6193c32691350a15128e3cc872484fb08f403e400784fa29cc1ff800716b62c5c0af900f00c6090c8a88b5d16520f14118915287ff193c1f883ed0945001e0ae8a7304fa2a0c0318b2107fe01bc35687770ea22db40038b1f164619c4278851515b9001e3278fb302ba01bc541864d0ca2001c5188aa3058225f4564815d15061aa43cc86bb0582041c04e806301b216f2551c6a90f321c945419115154528c61cf834f0729001e3278fb315061934328800716320b044be8ac914612c6635487990e4a2a0c0318b3b07c24212003c6a90f321aec35387970e5205745418007020e040c0e782c116312db6327864d0ca22da45b6867112fa0b045968b3b847a4542590c15d1506018c327864d0ca22a041218fb322a22cec8aa8b1f16422c3c1e28233058201bc4be86a70f2e1ca42748414a2ab0574541823700de1aa43cc872522a60f141f08b72a2a701bc35387970e52075c5bf911ba21e2bca59dc15d22362c7c59083c5161e2cec119806ea2a319440fc914f84c201f259dc6a70f2e1ca459d511b82ba08dc03786a903ae073c3cc8b7316161aec1ef911a94e709f45398b550812403a88ac64f0c9a445433889f0a22b0f845b84a7384fa2a0c539900e963344540bb841494e705741f5807b0ca210142048b65163208dc03786a70d521e5c3cc869b0d761c941f0800307be2cb484581f914e607fc02d427d871209f48a6ca81201d28c632d85231506193c3288b8115ea2a8c28a8a3084fb09f458b900f07de2a0c2028b5706aa452483b855f16b9452638d90bb8f321c941f0427d87de0e24031914907fe103413e864f01b200541f3427d82ba01bc35487990d7601ec54190bb04fa43bc22a8a9d039e2a7a8a4c15d07de2a0c32d864f0a4645240378237163e2b748a5c51513d1452620283ef1506018c35486ab0f321e1c35d871d093e416489b91490abe2c7c22a8a9ea2932dfc22a8ab6a26f0364884c15d00f61944009809d014607f408381030582442224fc15d1506001c1aa81070582127a541ca830c9e193403191370a15451e1a78355227a2dba8a2c0fd0c9a19440a9907915ca450e14d832ea27f025c895513d8c9e0fa289bca83226b102c80751338b7625b2896c40716cd44ae11f807ca2532b7c8458a68950317e42f8864d150144861dc840e95f7093457d511f8bf2) (ReplayFast.packedGroup 6 0x2a0c3ef87e5058224ec54f8a41163a2b74050802d07da024403786a90f321aec1ee8100927701c40038b0104f640d451b47e580e2001c81a8a428fbf197432d865102961f7c1608b010fca09ec56e8b3b14d51f963288a99167629923efcadf161e29b4550812b04f61f7a370c04500ee01c4328816f0dc243bc84581fd001e012c0038a411466295c51d8a87147e08dc1fb87e48dc301140b7865b0a4629ec1c486e1150224ec1608b39005a2b240b7807116c524ee32d85230c9e19343288b3115be449459985151276285c17a8978950305bc32d8523071219740a58a8105822b243288a7915de2cee09587e69673196c29180070c9e19442828a5714a628ec591c51512f12c0632889028dc32a0c022816f0cb6148c03b80790c9a17342ac8a7b0712054403882770dc22a0458f8aa385822b22370ca81058206140de86d50da61d4c3c386c10dc21bfc580910d21612a0632d85230c9e2cc456f912522962cca53dc04500f245323f2c02520dd0116022900e8fb7193432887e30fb60bc43ee449f8132241a022c0451676102403a8651047a07f4003849f120e292a24fc49f008a08f432881f903fe07f484590ef1502425c03a87e5120f003c02547e5800e29045298a3f146608dc01280870cdf41b402d4045808a403c24fc66f158e127c554466f8ea2127e8388062808b011480740d78fb60bcc3f2404581ae001c121849f147202645918a9700c60112250c66f057e128224fc0d714f6241c204907104862cac24f49078bfa17c41568a8300c6241c5aa8aa316b5241e0318a810582196c2918907161a2ce45b2845516e1241e3278651120e2c8458f827b15652ce61f58651094a2c3458f8aef16da028413d8091121201bc35487990d7605dc080449f8bfa17c415680070c9e19445208a371496141424f4a7b8486001c521809914f62c8e204807c94f72a840319111165913c60958a7a81af403c1218a83000e13c451c8acf1576026404880d700f913c612184f1000e2c8c540907116722cac52b4b63800e012c52b4b39a0e2090c0038b391656141259cc65b20e2148c121800716420b045258b2b813201f2591c4f11506102c06b8aab16522c8c577809116d92ca65b7809115d12c8e160865b0a462b262528b2095572d640488ae4950f001c51d809114a513c659784f1166e0fe40038a4301322b045418adf150e2aac0378083206a29b2555c64f0c9a142c59b83f91666129483e4a8795be2cbc59b83f915062a1c037809116612a1e59b83f9000e290c04c86ab0f0e1c745558ac906aa2a1c598838d073e0e8459580538066014a555c6a90f321aec5558b2889e3001c5218099048601f45978b3107da001c5218a8308161024278806f010e29b457bc02d207d13c65978b2d06aa2b0459984a507da13c2541ca83046608c458b4a8395062ca206bc40b07d601bc35386a90d561ab43cb87990f0e1ddc39486bb0da61c0457b80d716462b3c55d8ad10a2a104a592c4a5169d2c8e1f5840900de1aa43cc86df0d761a9c3cb8729081601d4121826503fe2c041608b5915ca2d6c5aa8b5d16070eac8874b0183de00140c281071636129458f40d7881601d40038b0104ee2c0c06b8a38960701d40038b031496035e025800d01ad2c0e03a800701ae0034884804b0a092c06198840908160fac03a8b0321622afc5678ad116022b2a581c40908160fac03a8b1716b22d6c5aa8b01800e06140de855f15e6443c52d839f00a12bde35487990d762ca45978ac116662aae252913680c7102c540404595a211545654007800e018c8474007808a2aac031864d0ca2092c197828b000e2b1255cd0e1164a0d041544aaba10e011400380630bfa17c4326865104820cac1978341213a0aa2547c3eb07ea2bec5aa4a8d951a2ae2250c4a1093a3e12022d087008a403a546c59f15412a1e59b8561161d2a0e11b8b0e808b0114003909f158e193c3288063024a02940718a8c808b448c121800700c6197432d864f0ca22a1c0228acf208a04940528af700f901168918a87000e018c32e865b0c9e1944541804515f62b2c82281252256029457b40458c9e448c5438a811f662a0c0228233000e018c88f8aa907fe01bc35387970e522a3c58d8b73078a454a547d1231f2e10441e28b7f0a2a2bca541d123150e0114119800707de43a45548a82950f001c2058aa908120fac02282331606001c031864f0ca22b2c8158125155602940718a8e808b01148688a8695ef025c0a74a87800e2b048158aa10c9e19440318125014a038c5434045808a090c003806315ee2a041c49151210a2cc45878b3507da08dc1e290711552454a57bc0450486001c205840916022bdc554823707d6001c581ca83159e2db48158455155d2bde00380630c9e19445658af716592c0600380630c9e194455f8b0f15ef417c0924aa982c20594559902b15a12a0e1d68a9494ff2cbc8778b02927f1a4483b4045810202248944007808a001a48cc93f1231127e160827b120d0f760938064800f421c003823f07ba0fac24f8aa9093e0fac1fa906316dd127e1f583ef07e60fb480f8afb15ed0f76003823f00c6127c1ee8007047e018c326865114fe0cbc14d8a82955309e48074a83a0622baa53fca7f07ba001c11f90d115062aa413c8b5916c62cc44be8b7a955344b45548b311602)))) (q (q (ReplayFast.packedGroup 6 0x1eea250c241013201f41f584a5163e2ccc53c8231010641bc00d804a80df1aa4022c27700de000432882410c9a0d04195817100e2441c83c804521de422c81c86ab03fe003c0258007147228ec2828a3f14660284012812b0106015c08182798d3605fe3cb86b8808b194400082410c9a0d041958071220e41e40228265206a197432c813b89e2088a022c0071482290c118859f008a2972037c0010ca209043268341065605c403c910720f22a7c54c913b15660fdc0378001220e1944120864d06820cac0b88a97161a2a6432e865b0c9e422c0a58a6502562032037c64d15422a3411885cd155e1564048902d03790006000806f02fe1aa2037c001000e1a9c00080070d1601bc13c90d10cba0d24000817f2056001c5228a3714760ccc09d80e1146904ee0038a43148a28bc32e864f0c9a1964328813b014a28cc1108f7d0406216c0b588631092166c2d084a114ad1a9e0bf8a4a8d1705fc5284279800240ac2fe85f1055a19740378349056105fe34582790cba196c025903f00e205fa345c0a5215e3df2037c00100de1a9a2f4c071009501be000868b00dd0f7e00a838480df01bc000800714a20f7c52e800721a2167c52143df800e28ec0ab823f21a2193c32686510bd20f7c2ac85cd038a01e400981248d57194486946a9800e2922037c00100de1a9e003868b149501be000806f0d1709e47da42f7814a006213cc02f0cba196c3278651216505fe0a7904480df40ac0038a4114a228ec51b823702ae09ec0228a5d07f2167c521909321de422c0ff8a3f1466020c012866e808b001c328824314a62a1c1f6806f0d561e1c3698045037a05fc0c281fd1485011612180070c9a15642e6840914b6157c527400180022b3402290d115ae17a4565835507ea09345638ac104662b3c56a83ab157619340ab809100de1a9c35587970f0e1ca438e838d0ab21734205910f15a104060c681ae800b01c403a850a8003421c80782f7008a08fc326840b0bd217342ac800116ae2a3c5ac8aab16aa1a2c5ae4001808a193417b85e921a2193c0ae8001165e2dbc5948b6516e608cc1f783ab12a100060ae8045047e193417b840b0b9a15642f490d107be0264380871904ca07fc37f8233000200145758ae715e6021c1aa83ab14d20e34861871b15b61e640c186df21cd001611981ff0bd21c0404c823f0c9a17342ac809101061d4413c8101005a0d540c1804d21ce0e7c373871f0719000611981ff0e02057403786a70d521e5c3cc87290dbe439c00081830cde0404002841115ce0eac5794101960a085c53b4005858208cc380815d0d5a01bc35386a90f2e1e6439486bb0dbe439c002810102f23e5a37fc70121a22b7c37f8b308e3301142f4870121a2193411f82f7081617342ac815d07be0cc438c86ad07fe1f6e3a88aeb010e29a23a8c091010629da380c3f521351ab6119809902ba01bc35687770e0242c413b8725920e42e238cc5e921a22b7c59890970dff2cd459680910d170eac1aa838d0d161c621efc00714862a1c5298a4f14b608cc1f6835505ff0eac83342f7808a1d4417f8b5716b612948078b5b07ee2b9486885e916b22aac5aa82f707bb0d5439242ff808a434417f8b2f05822dc4574865b0c9e19442918b6f13021454276897885ff01141ef83dd013208fc868865d0cb617e42f883ff02960bfc1c48577120e07121efc751008a08fc86886ff013217a43ef87e507be09940ff87db168e24640488ae2923301bc35487990dbe1aec35387970e522d3c252893b15be2cb45818b348fb708fc04c826503fe43443f2865b0a461d443ed806f0d4e1aa43cb87990e521aec36f891916ee2cc4252893b8582439c0028106923324645bf8b690756104248cc75121a2129448c829114e22c841608a7287bf43443f287df0fb60f7a3f2c23314622ccc59884a505ed1f7e11f83eb07ea45023edc65b0a4643443ed8b7715462cc23edd0d101222b7c5518aee8bd3102457d43df89e202643a890d10bd2193c2fc86590ca201bc35487990dbe097c2a883df16ee2cc458284a50fc90f7e2fc85e90cb2154403786ad0eee1c0435587870e3a1aa43cc86df0d761a9c3cb87290cb6148c86887db0fbe08fc8688b3316fe0b041ef908d0ab215cc5b483ab07191f7e3278651094a1f7c3f2c2c1030607bc0d1897a8fbf193c56f8b350a2a443c2c98a108fb7193c3288af916122b6c16084a516451bfe0038a4305822ce2370c2490b991b56018804c8d83416c5334045808a421a2dec6ad00dd01160228ad5157e001c51c81d109e22af2022c04516ba2c5c0038a4b03a22bfc278c0311f690ffe0168fb4808b011480742ff8c9e19441ff82c105fe2d044be87e909e22bd217fc59f05fd0ffe59b8a6d15be16f459943dd800e197432d8a5d0a0a295c51d897d1486422c0a585bd1465011653d804502a201e403b864d0b9a15641ee8b1b16e608dc1ff8aad014209ec37082c1030a06f436a86d30ea61e1c57486c10dfe04040ba90b08dc3074453f43ff96de0e240a8807902de2ba45948b7107fe01bc35387970e52443c1cf83b7218a2d821eec04500ee01c4003865d0cb617f42f886510dc20ab41ee90ef211607e40fe825f001e052c3ed87df009629023efc27b156e074454e47db92322c0407f87da87bb17f42f886e1055a01140a88071000e) (q (ReplayFast.packedGroup 6 0x7ba5b3c53716cb18cc3024b6387fa156c1c64b6182ce02ac06f4b5d8b4a2d6e17681e905a9293e19582cf149d086610c8b59812e019a5abc66502912d56182826b05a92d3e17a8f6d1ef219da5a3c241065d2d067bb8672967714ac2a24b398836118c2184b378836118c84c84310e6a1eba59ac4db0cd52cce31686448197029408e40c5819600340624b318bfe153a597c24706592cb627983e2965310842224b278b661762592c5b30cd52c8e306838785d216d4335437f86fe00441c34b218bf219aa58fc35907012c767ed85f30aa12c6e39b879c962f135c21084469623108422542c785e20b1a2d3c77f0eea169a587c5ff0aa2153c01f835b07011ba63b786e8961b0bb416b4b0989b22c0a582c7570a312c0e08984bc96030ddc7e044ab89ce12aa57fc73715f71e4c7f44af98e6a10c257ac6151fd12bce389872a95df02fc2254aeb8a6a14cc00c4ae9884212ea573c259229d2b96170866a895b13242564ae38b9201f256fd0c1066d2b762308fe895b711945654ad785da0cda56ad0b50c712b4612f85d4959f063c0fb4acd8f1a1dca565d0b51fd12b2633d82d6827305e409c4ac7a1ca2b163a48ac18f1a3fa255fc52d0b4d12b620e84ac957b091c1689094957700340d44ab986ae0f2c1ca4ab780720192559c2c106052abe01d81ae955b1a7438d42fd845a0ccc850806305f92aae26e814e9553059c055811c954712dc7b94aa1810e009c02d4a9f823a048405984ba953b00e40334a998b9e19aa54bc16d01b12a3e24d8502951b15a42b78604950f199c2e84a8389be19aa540caf7028929fe1b183610c0929ee3d5838094f3003406c4a778b8e19fa539c3f10b3929c60b6807c94db1dec535c013018129a61a1866a94cf09dc06e4a658e5e105252ec03500cd296e006804a94af05b41208341051a0c92527c32b065a0b8c5274a55898e1d3a529c24304c9292e04b8037149529461968a4f84d63eaa526c30900f9292e10b8066949305c451c4a458a2e103a521c03f0701290606c8015072928fe14f82970c0928ee203839c9473093c7cd4a37880e0e6a51ac3571467101c1ca4a3186ae0e02517c0170705285e306866a934f199c2ec49819f7a06a243ec87d064925f61ab839c92f719f42854951806e019249fc193036124ee2048357072d2466018804a90fb093c33f48798abe218e1a8838c843f00b4032421b843e199c10d485b85ce0522424c729081d1fa633e824f06591f967d285468fbf05b406e47db8e1e0cda3d5c35d06b618123d3c15f0b391e961f984108f47028c85780d88f43028c06c479f8146449a155c03700cd0a8e15185f705551e66371911705f91e5e041906e8f1f0fd449f4787811a44823c2c3f1221d1e0e01d8fac8efb19447dd477b807606a23bcc3c31f4d1dde3288fb68c97183432545478c12151a219c60b086510c630584308c77181c31d463f8c0e18fa217c60b085d152630485488a8718242a145458c1215123b4c78f0f051d8e3c787688e7f1e3c39f46b38f1e1aca3aec78f0ec51c8e3cf878480171e1c005459d8f2e1672344c7970d111c463cb87228e1f1c4438746ed8e221bb235bc7110d6d1d6e3ae875a8e9b1d743a647378eba1cda363c75d0d8d1dd63be87748ed71df43b547218efa1c823b2c77d0ec91a363d5868c8edf1eac3b747058e0a1dea397c7050e5d1c5e38287168ea71d4c3bc46cd8eee1b32389c7990e25195e3d386568f3b1e9432b47858f3a195a3bfc7a30cad1d3e3d086568bcb1e142f2468d8efe1792269c74f09a5002e346800a8d131a2400547bb8c56190a37ac64d0de9192630686488aa3183c2a846878c9a1a1a342c64d0d091a06326868085af194416b467f8c9a19fa341c64d0d05111e3088446897b193c25e44bf8c9e12fa260c64f098112ee32784ba8a9f183c2a745578c1e155a2a9c60f0aa515563078554889b184422644498c221122222c6110889112e308844a8c8b183432246478c1a191a16ec65105b90b6632882d885ab194416a44c38c9e130a022c3db00891d460ae8aa8800f001c83f47278c563f6a38ec35f1f451c660188f908e07001c52e4701800e295a37fc00714a91b7e0038a528da7001c52846c1800e293a35dc00714991ae60038a448d5b001c52146a7800e2902345c007147516860038a368a0b001c51a44eb800e28ca1eec007149509560038a5a828f0b9410e4145828e19a40a2413b89da13ac88c830280df08b412a40638ea61c0a022c0010bfa17c4022902b15710116000864d0ca2011419391390002011485286a900c600b4000864d0ca20c9c80e8b1080c7000402290a5158a011432e865b0002052c03190a504821934328832f02e20c9c3278b270a46097c03787e903d61eea037c06f15de04ac53c406f8c9e193459081eb10fa13a443c4063800209043268651065e05c48528b24808b000412085fd0be219343288045055205b4195913900de0ffc00085f10bfa0114154816d027641c4031900e8277197432d814b00de026409d8abb15a22b3c29185150d82203a09dc001134e01bc04c85f10bfa0114154816d048201f41f5813b15ba2bbc56f8231094a403c20487db07ba2b9a250c7050e4d04ee000806f0be217f402282a902da1284022806f0132197432d814b0c9e19643288b2720b6299c3f481eb0276) (ReplayFast.packedGroup 6 0x449a8f4c587034616c459d51e7847e07220f1c1e316761b6e3b086daa3cb004c00681aea3c70b5c16e82e11f9d478614381c6a3bf06340e351dd959a3fa28edc63305524766300857ca3af180c15451d5881605c433e8506a237061488d51d38076032264ec4c91939370e7838f170b3e3aca64ec4d1101932366468c9d1b8547467b18c20a39f136c2234a2d8c46186430f8a2ca39b0eb48ce4faf8c6614c42bb418983123eba8c4cfab04161df23bcc189189e1de46294189a3120622892c0b3224928e604a8a38843f025410f51cb884212f28e4c16b019540062659000a38f14e400c50118c2a404433951a786a60f827e2c1951f89389671281d3234d471601583b70a820dba8e1c4030972141a8e0c7b503461f4a8dfc5b504c90e1e26e83869f1b08fc0e24af3845a024c7c64a0b87de0d441da8027010e119c236836d15e6103a337c46708da11c450540cf87de009c067866ea37b01440278075237700441ca51b98992107421751b7899210748d751b58ce63de47f451b38972047a8d8c1a90aa9027e2df8341013d46be399842e991b04c40948c8c8e1b1d6c38651ad8bea180c15651ab8d5219aa8ced19d07720efc7a551a985e246128d3c1cf1c754696098808300b1027e336832c805300a404f51a38bfe112a8d0c3b7187945fe1d5917ea33f081c02d519d9e5e0f1479a519b8b66425a8ccc70f0669465e0f58f68a32b0b8c08f5193973a34ec1d68d3ca32318647f4518f875a3c228c6c3c31df11a363468f31078e3cd2346c3bd0d19462e1d383b307623d028c4c3b107660eb47ad5187842a1dea8c2c7a92145460e327850a8da701143695181822609ac16b468d87723d1a0c4c18907860f147a741899e8e0f1c7a541878312061c346517f874a30ca8bec52d0b5a151260ac5310aa1301e60a8c068aff19ac1a182ba8af715fc2f9857a9b7f0e9c77a4c89991236fc0978c98991304c40948c888bc3178c2f08458a2f7183c59251798c2a19ca5dfc2f11ffd2e1e171832a970b2e145ca8b8302562e4a5c2cb85170e04bc5df4b85826204a45c25177a2da307239ec7610e7945d65d483ab174145ce266851aa2e316cc2a745498b6215228b7c2e504be0d328b6c3ad07723bca8b5c62d055e19128b4c0e117c1459e2db866aa2cb18b47ed5163883610ba73cc4531aed389671281d91cf145860e681cf1825377e17682ac9afb35f45f780e71bbd379e6c780e71bcd457e61080e9176545760708bb29ec73d8c07380ed19b93d8e68180e31ad53d4e5db80e117453aa60738dfa9d3b308c6cd80e31a812d065a08ea71d3a156c7544b4196823d442ae8f529683157c2b08f628eab2d043aa515b866a1ece38787b2982b073460a514ba2963f328acc0e701da338a6f4c66b09be0e025efcde917be075c70e51578616455616f83489c4f13643354bed9c4e075c5f6515383a6073c71b51518b6e155a8a7c1cf189d4536298857ca2971cec3aa51499fca18a41a086449fe3056c0ae8ff09fdf3fbc19b51478bfe180c0cf51458162029c0a4514383fa07dc8a0c26b22770b8416b427982ce036204fc08702be04bc252805904f2027a89cc4d9029d44de26f8444a22700b48895029806640a289ac409072d44c60ca820f1f8944be1259142a25b01d4039867d0b9944a61ac83e8813f027c0978102a24f18c43405125896e0492891d005038544862528106a23f0d9c302511d801e030288dc2310379446601e8383070a11041eb5115815e037a889c095009944460bd910f95be18fa886c40506ce0f8a885c3db097d44263bf87750b45441e06c82ac96ab0b7c5aa50ef8fa602ec46d50e98c523f6a870c65105be19aa869c5c121a318bc33f50c18c2e18e285ec02f009d42ee1b590b38a5a150a858c4dd0a45427e31883110d05427630a8638966f133459b509b8cce19940a58a5d94ba052284bc5310a9d2c7e2a8854f007e2c7a84ac4c709ce129a847c37306f600621efc00d07bd42361798336a11700e4035508597f63a041d38e82a0ff06ec746507d8b82174283cc73b08b541c626880bb1a091bd631786f4995b081c656454983461522837c2310b3941ae3148644a0cf18ac3224b7196e2146a2f2c5e520c71cdc2175061818e053282fc5030d0941766818cef0256319a82cc4870889415e67e812b18bd413630382f5065141161028201196940fe65182031c713f9e296854499ab335462c812b19ad371e3138fe69a0b106c23384308df71dd437d4c85a07e371a34bcc850d2d325630d904c990b4114682812f19291bce37987ae8d2f32146dd42818d2e0a02826c2811fd21a5e34b8794a08f139c2544c8b826204a46454af995f21d3a58dcb1b085d2b563038ad4990b33c40988c84a08b04a40958c68993b04bc64e503f997204ac6f95039848a06540e25035847e407a818c19b033a1812815c605033a3eaa810cf6508d613943a387570a35407e0c681c48d130604344501d806a025c10680669f83187433a4fbb88120e6a7dbc23d03ed3eb611e820b031e07d27d3ccc10046350a3d4c7a90f113e8e7bf863a9f3714b42a34f978c0e3e4685a8f6c97030ac43234b7f894a0f82373c7050dcd2dee01d80c696f31afc350805896ef09041924b73848209925b8c75b0f392dbe123807c96db092c0e14b6b807e00625b4c183040a))) (q (ReplayFast.packedGroup 6 0x34862d985b511aa1f2c26892e911a606ac0d180c50176348c6908593117248d427488cca5d3182c93ec1a324f94b9e25992e58b6a20e2971c4e90ce541863329061240548d63329234a5c34a242da857b25c23f145aa52e18c664a242da85770af60d9c0e083e325bf01d413285d6a5633db495852dd88ea23ba96dc771157d48ee29785bb24754a36946833a940f11ac50343398b72195c3878b710ce20ce42eb50f5a1ea1762881d1030bb14b66300877ca5af09ac96ac63305514b4e38790daa5a318b4967c4911fb52c6e3058b1aa577194495d51dd83d2477455f52018e9e169c3c681e91eda48043e152cd8c1a4382965c8ff0b7623ea91cd239116d415682a8844a59318a433f52bd8c4a18242c190b6a55346c495f5297891a3f6a940c8d3119e18a4940867ea41323444678617252d12ce259920911924804953c4d10f9512ce25992bd25524a9a963c03700d54a9e1ed88db0c124a9a962c5b9258709442eb520189b20b8c900511f86ca447a960cc150af6175c7d790a8a57f48cc1f1486f8b5a21ba954c4b325524af695991b1802e00448d8523380f601d495a45a38a5e16ec2d1520b8b5e20e2904d23311914186904920b2422418295dc2e3022612f42f6866aa46712cc91992112416482426284d120c21f2a946c2510bb148ce259920924664a3295cc2df04d60c1416b486f8b5e21ba830c2e30226418295bc1f7047a488295ac26524794ace1f1929f880a1742904c013002a4822919d20b2466005c8d8c36706b246c2919c19d003112ce2599233255e4906918880b099e277a918c4cd09a2203a57dc5b904a21752259c2e10ca248cc94f8afb142e12cc16c8fab0c0209c4135923124821de4956cae70bb149069569295065948c6038807907c600441ac80650446153c0d74afb919248cc95787cb15f64a7c170924111560b847ba82ed2526234c466817908ea48c444352b1911e2244860c58321812bee57d92af89aa148a955c5ad119d2bee466929f24664a5457d92ab0f8d4ab6039807b04b20f8c110801100c94aae3eb84750fb218547f487891eee4aac3e182f321314aae170826b05aa0bb484c4afb95f622aa91cc5bb11652bee469847511aa185457d81790eb648e2954c60b07b64a9c467433984a20ce2953d109254b16e42e852a38b5a2042950c8cf11a216ec884529fa51a17641058551221a174294ed23d07c54a6e1ac8018a53349441f152418ca20c2c9208683096617dc3bb52978b0618ea94ac25f0bb14a4e18d92918c621a0a947c65104d62d9a946c3db250f07a4943528b89d22dc2944c35f08020f8a943d223119d4a161e9803307ad48ce26c81132465294608f8a509eeb3dd434152838b5a1c8a940c5b9221149fe3078ae4a4fb164493dc52d0b5a3e942a252798b5a48a2884c52d0b5a442293bcf6b088a111c1ac80bd003149d63088ae58ca22b92939c4e516e149c630f84ed0d3149be0688c94a4db3e24449520d803203049065245a4c61f4c92288b0a4d701e419642f7888a111c1ac82f6a4cf00441ac926695831854560526985ca285a933c44b24cb029406052638c0e182447b526185e648c292fc61922214976009801503fa01ec1f4524f80ee01e4927525b82d20caa386c70d06752c163a38b04a4b3005400880c6829b2dec092814ca1e743cc7f4521f83d2487a55fc5ad157d495e15d8afca4ab18841798674a4a72b9c2ea525186ce0d642a7419d833a063c2a8524f83fa005c1f44ac58c2a11d45629094a45f48bc3d7524d82ce02ac08f51f58c2a47d43b9524b8a623b1e31585769bdb3b0c6f685151d8d3f860688fe0a12b107484a47798c5229da0c4c1890ef149267bb9098a48f012c1ea5245a43e239447688f702f2408231ec0bb0c79490e00881aea4831a0c91fc5e70cd548f620285d48f531ea47f4523b8716158a2d4c52f0b7616a291cc4e90a3548de0c78554a46b123428f5233897a17b43278ae4a4632b7c7b6522f8f1a428a916c6070c16237a915c7230f16428a914c7230f164272913cacd2181275e239847513ad489612485d6a447182490f413782f204da910c2490ba5433e314868281930294064509185ea42448678674a43f16b429685a6a43b185456550b5a16a18fa8f1c6150c36224a888c46b159541162419110969f18845a7503fa08a40fa83fc58b20fd2ace1198ab28f1f02343c7519f8c02478a8c5c025233d45fe1d9917e8d1b462c346512182be448285dc5ad2175486e04380588957131c25550e78466439a3c2c0910f090ca63038328a0b3136c82c520589b248128f9c4d723e547860cb91e0a34f0fb48d351c382d6470a90cc16b2365469601191a49f3716b47cd512f82da44ba13cc0ab04f1485e1798ff68fd305c43f44b39899a2ce23bbc2df0eed4856327865102460054090807907d205a40004f898c0e3e22892c16b2249484e0b58aa2a42347f49058066a41f0f941f18421241b0d642254b0387ca0f8c00b8365160607ea905c00f002248260fb807b07c5481e332867f0d0a17d416884bca40b044c25f52038cce1994900c113097a180c7d551ff8cca47da8fec07300ea07dc00b83e2a3f7102c124807ca3f3101c55c4f758bee0b5234ac6951ee947de243851ea3eb1e3431d51f38226472a8f8c26b054947be2438526a3db17d47ed51eb8622) (q (ReplayFast.packedGroup 6 0x12ae47688e511f2223c2738f8909661e3425588f48eb30f9403d83e7002e101491381f716aa2b4495582df06ce005403c8fb307b61f3c08f8fd7158a0bb43ac8773206623bc47384e720e91dce42288fd0b063dd23acc8f9206623d22d3c4ad240204dc1f3835906ce0d94008801707ca101403c807b1f6612b430883db22121d642d384df24ee1184528861514ea2b343b9928f218349f42eb47738c2a22cc47788e709ce05ec3b94acda3ba48da528c8b724464af22d3c52d0b5a0b841f3801507ca01e403d860707b61f3c2d34759a21204dc1f3835906ce0d94008801707ca10147d984ad159a294426f927708c2235456e88e5116223b4273817b0a361d648604add8b6a153a528c13707ca0f9c00a910905c201e403d8a5107ce0d641b383e5080a233c2da855504161752566c5b507b61954262922324ea111430a92c12552168c5668adca21304dc1f3835906ce0d940088015002e0f94202807900f63ecc256861107b6482c8d881f724f248dc88484df24ee118436388b7257b23ac479902182f64082884c07900ea01ec8845237802e184426292eb24461114171846114ea48dc95452798ca249d447288f911da49e4273826b16ce12cc47a52b59f8a0b52954c8ef098e239a93ed0b90af549e630388e511f222c4476888f09ce18541798698958b3ee42fb8581158a3f1412582d89f733eac7dc82d6a4eb239426388ec8f9f1f3c3e884cb11c51f3e26384cf0f9d498626d90b1241912ae56285f70955488e4fc84c713e1487e3038acaa403136c29151ff932e131c4ca51f5a43e0b6a2d3ca5103d2169a884ca510cce4ad2860c61508d63fa27cdc3c107760ebc7974773a14e3fa209bc13711a5158e30f852d0b76168c1c585850ee61d8c2b142f78b2249e209bc13705ee12b430884d725ca438217bc4ad09ae184487085b305ee233c303927c9eeb181c0d1927a96d33dfc31c42f7895a108426b84bd023247cc30890e125d616cc8ff876f08c2233c29682f70b6a16ac46a8839117218542c786390f161d840d185448edf135c2108445162e0d6401e83828ebb16248fa85a285ef0c2c7ba4137895a135c17b81368dcf16cc95446c78c0e487219cc6150c2e280217bc5b3255216cc93a413791a604dc25684d723e6148c9754137a4c212b48f9886f026e1f4c25691f307b60ce43ea8607221216e429682f68673181c3cd876f0b464af43ec92930f850bde25686070842135c25e861107b604e41f1801700224a3c17b8461240104e603d92de826f4984256842109ae12f415e886f0c0e03f41ed85230e9e1e743c6875d0d8e23344558179027204dc46780b72212488c223844b241e08d4230836907d6430419c8f9b0b7e1b9c5b452618b6a12b426b92749fef0bcc7b692610f12143c7bb8ff693e727cc2678810a5db27e42678816a5d7233426787caa5d3135c21092c3807e00ec22544ab89ce1d243d784ab161b3ffc07e8b0ca36316cc8d850338b76168c8198fc0a56316cc2e852878b5a2782940c60d0ca209ac3168604a3fb47f40fb4ad18b660f941f3840515a246c2913c5b515a1480e9618f8aa1771a4c31d50638ba246fc2eb4fa384d60b72690c5ad1f4642ca53ac5ad0b46160c91345a98f161d1c7b244ad895a2322259c5a320664252256c5a914ea12cc85d9063095a183c2d98d2105c22b941f283e709ba01e453b923d002a0d9c1ac85f7023e46242aa506389664a022f3d0b320c61d9a256c4b3217616a41f283e700f6005c2f381f710de29dc2fb929321a60f6c96d929f0cca199c28f8fab08c203f4305879d0e461d343c584ad256223a22f3c5a909660f941f38a770bce17dc85d801500f20f6c2da8ae5098a137408f928705b534862d98d20a177480c85d52818ef20f9253ac4b3061629d434252038b66480a85dc5a909660f942028a770d0a17dc18583e7002e0f9403d92090c160f6c95590bb03ee1e743a692330cce3eac07e84ad119542ee2028fa58b6a17423a5cfa5216516a690186650a4612cc90183e706ce0f942028fb30e963b1c2da807b002e07dc00885b306b201d433385ab07b6235492388cf2176232c2d4859311851d2e1ed84b32406199c2d9874b11a948de947832d05aa17dc562c1c30b011d2e56288d311961d2c4664ac5958a23da8fec535246d1da695286728b531074305852f0b7618742d185a90ee61eb43b492810ce942ee95588d5119e47f43af90bb117147f63a2876f23f94b6e26488caa40f16bc3ce45a98a5e107430587470ee21e0425692070b5142562dd861d0ce52d6e20e8b1a8e97107429686150c16425427387490e961d343b487750f62099c55f8b5b1ffd3e060d18f80958b239456288eca5030bb413382d4a413132426689e8a40f07a490352038966480a903c0fd04ce3eaa901d29f07c9294608f8a50a3fb168c473909511dd34868d8923307d1294652882d8896712cc464472581321c92259c4b31a424a048fe4b038cca480c5818405240d47f6332865f25ce434c2d983db11a6233c3e5920924061e2c0f492da9eeb16d433386851eea10142e491fd00f94b9e3288629219e1de433f83e3221a0d9425e82cf0c094a062598d2107b61344869860b0b6616ac391878b24124a02830c26b16aa0c1431682af1f8a0a92690c4b30b6a41842d992e71a42233a91ac00f2171) (ReplayFast.packedGroup 6 0x4cec93990e909164b4c46b533ba4e610b446592d385c6044c26c92fb25a62c242608fb909fa09cc99e52738b1249cc874848b119149ce43790e908c2182c26388ab02f649ca980c6511f723eac0099300a6671764992c4f107a94c0e53f839ca603005c2159030a4f7182493d52d3801e004c99d527d8292052c93ac035018d47d61269122a297153c830c03f0351411e20d85e4964b194493a458985c6162426c865123ba2c927bdc4e308b52d6e26c8113160612fa582cf7b1fd11cfe30c8ac68b131cfc1718b2524fa2334592873f23ea277c464920b0b66182c2c488af0e461c240bd928c8b1343a43058461241616cc1718b5b0f360da43a2858901fa43920f0c25303c1260603d824920bd1df605780da8a33452c28c476981c2146a39fc73f11c61cfc98091f513be235c475860b0b661d7639187ad0ed11cfe466873f0ef9129e2638b05094d1cfe3ae91f511924aac83084c705c610744c080fd208e1d2439f8fcd110d3e1e0bd92d30cad1d763be91f51192482c263875d0bee18047ed917108c24c923aec60b2416131c7c3875ca5e3100c1f2475d85c64c0c9789332893b12743ae534182f62dc299fc4911f294cf61f180112677031c0a447698c3e13a43b452fb8226136417192faa673107c2728fcca66f423c2a75009807e40241c053359f8a0a2c16a5333965e01c484d4b2f9f562cbc16b52f9801e004c97c53318026005c215532fa4f2044c93e52fb8c0610a47dc800f25f13dd618d8f7493034bec2d985890aa200fc4c052f184d618b47dc801725e1400e8018888a65b1334464532b80ea1422592cb250ef949e61859278a6530cb47eb4b2589b22c92993c40307c54c8e039909a8efb47d44ef922d24161df447491f515b6235a98fd21d11d51df646991f5245a1df498f91f526462322992c36916b54c8e23a920b23ea277c7c89309110d1df68fa922d263e482c4ef88c908ea1df43008b5b26430da48b8477da3ea48b490588c913be1e7439b874d0ef93e1e07e8f87208d4c7e8fa89df11b2482c56d531d8b8e174298dc18f1f6d4c66298855296af0b8c5ab4adb8c322b6a98bc4e30d054c261719308a62b16cc60a531382f60cea4efd20913bd4c467c88886a61f16cc2ab530b8b5e21a25abcacd0216043c985477da4160b8c20e904716b610c407e8369016e4bec3be8b570aa9411e82388d4a61b003c00b8380a6172d547e28631220d4c26566810b06364a4c89393078b8e140a4efc9df260b131c4ee51b7a36e4c02981d2fb0efa15425b2c60f0a622d9284ac4e321294c062d7886aa08f107482352ff8b5e21b24e3c58b0b2a271a97ec53503514bee30085351f714be60639276a5ef094c19a4473918a23c423988dea5eb04dc979d033256a04da978c01308564912977d2a105a94b9e30a861b0c2e251a972c0d905454b8623588e8a4fb18a418592671fca102c93e8502a5bf100c20292c8a4df49bc44352d988e211b447852bd892e111295ac4030a114aae27484e511d549de1718148a16b181c85a4f2980ce053a792c4c711953c8e95082d69c070b8c95080191bff043c7dc451385c62b3408782e3159a49dc08580d88a23144479285171c05144628985111bfd38067008f230a2a3ca2950c27104e60062908c2e305b248440a5527985ae17dc93c529f8f361d14872527d82d640ca93cc30b1fae0b641248680a4ef09ac18d8631256a0ab293ac2d51f9e1812933c30b0d0549861ac83e2a48b183c32882710a6a181243ac5af10e948de2728b7102f6267a5aec52f0b762d747e052038b5e21ca8fac4df164b0b8c3078651164947762d98a16a2b703f416b51118bea10dc7ed5109a2b619d2883c30504d6441a2c4c54f25b2155a24ec589214648ac3c48f77093a4252860c57d0af241162048394a06701dc0b88fd6a0434954179915aa007186c8884f89832606a27bac62d04d629d61718a749d8f02dc0a44acd84d60c6c16b4ac584d60c6c16a4a7585ae0b54085810f1f8a441a528c4e920051de61ac83e68ee71cfc3a444b38b6a2b9209bc4ad026e12cc2b1c4db0912147a259ca7507ca12cc332929e896729d4256813707ca0f9c1b28359088a122c20292b10c2229442d583671f663b1c3bc83db0ee623542b188cb09ce12cc4684a75826e12b430884d725ce12b426b91f3026e108425e92670c224a241f1807b080a294456285ab14e92b16763857b25c214e40e1456393ea158c4dd4a75895a135c8f98421097a499c1f1840525620f6c975877311aa18249504a51a1c22b94919477391f223b43b988f4903f08fc2e9477389d212ca09bc13711a51d664f784c713ed16a627390948b4f18cc29c8604895712ac50a84cb104d12ae26384cf103d04de09b84ad07ca101425590d314ee1a142fb861305da0c2c90083e70022005400b83e50b4e16b42d484df24ee118490f91ff2552160c82288cc8b53101403c860707b61f3c08f91f5150e3ee22d3c6110ca20f6c2d384df05c619ac2d988ed24ea239481088b08b4f0d641b38015080a01e41ed87cf023e169c2da82db247a07a410585552489169e303920b2362480c45844ab826e0f9c1b383650022005400b83e5080a01ec7d984ad07b6169c16f8ad1244e498495581f716aa1d6426f927708c212ac2d48a752182181c95482f68b5323ac47985a924d9))))) (q (q (q (ReplayFast.packedGroup 6 0x16b430482e311d613243c088d491d7179c5818fe7158e23aa581c5e7119229d458186090b5a2c342649310961b20f4586888a94eb18c418d8a74a08f18cc2bc4fcb85e60cd2349c41f1f95189e3498f6c8bcf189c2f388d2a0670c2c1a485cf0d013f6603980668e6b0ac432245e785ee17dc17184dd0ca2285c94b85ab04e6099c304873524fa03f408985e711924b6c20e90b10a5a2354271861f1fb12cbe139860305ee1374171811316121304279933c8e6b0bdc301902b0bee4a5c13582670a5a2324597841d0c0640ac96d85f7252e0b8c26e826b04e649f407e82cf219e138c39a4b2fa5b618244458b2f208d40ae27a8b0893ff431c20946278c4e27fa7f3c2e305ee137408992728bcf235c597841b25b6179c2c988bc9eeb123429349ff9eea044c43788cb0c120b8c46a89ff11913e4631692969eeb0bdc17184dd24e52d6e171810b20652d5e30f87410ce527fe264878093cb1a7402e48698f6619d23bfc4a30e551cf631592968c4f2c0c3bf862713de13244f2462796060bdc31492971eea195446584c910d224a44db86272162107c27180d10346164c22d873d1fcd1d26171831f02160b5a39ac4a90e921cd48dc836b16b6248a439c4f90d091dfe4378b570c5221cc314862f0c1227fc3bf876523d12d5e5ab88d305ee4a5c7c8841f10de20ec432836b26853e4620f82f705c62c0c306930101fa18247c8900389c642c27c8d20709512d5e58188ca965f0dac4dc4b0385ee137427a920516064aea446c4df088d1e062768b568b13181c90e88f88903181c92f42f785ee1202234c41f0f010bde9a7846905ee09ac41f8b0d111912b67e9834c88d33e449a782f704d612b47928468895b20f4235858888d33e449a782f704d611a459792d909593e4617b826b0c06044c26c84c1269e099c238921105da49ba7c0c5ff084643026efc537238d2d5e20f879d24e21d34176915b09511dde39d8f77083e13b422d8677019a377a289c4ed0a250bde17b84710eed2c3630d8b3685ef1ddc17b883f0c323dfa3bbc2f726991d063a0845a8bc7178c254473f8e5e1b3a17bd34f09060bda289c78b0f121d1c7bb8b0d09510bde28982f7269e1cfc2d684c70c121ddc422859124511dde30c87768e7f4d3c39f8ac78c2a3dfa39fc51305ee4d3c56392b901fa1cfa563c51305ee4d3c30c8ac70eee224a563d34f0c32144c17b84e516ae1dde563877696af49b420f934a966f14b42d68f80958f03f456345138a2611a496c4ac18c2a1ea2289c2f7269e2b0428985ad0c122cdc2d684c70c1248da59bc4c724392b0617b84ad269d162641884e5083e4d2c7b644ad8b5a131c9a842f7895a4d3c23485890c22137c8158ff725c22b0479288eb0c120bda560c83d05c60c2c5ab82d5111607a47b6878b0ec21dc49a285b90d0218bc8f488e68b1312b4465934f20060b8c08982d70b123eaa55fd09915821eba2c4c11309b2162497985ed1fee07a499682ed09b22afa256d34f0c1211a4256866d166e40ac41e92e10b623c9498f4e0396ce169c7014ec7a0f21e2259bc4ad0cda4d3c3048469166e20f497093050b624c7a59bc66d269e0b8c08984d905ae0bb47c8883b1d8e2cda7c8c2e302263eac0f482d705da13642d8932d157f18243bf90750eea138c8858abe895b12b4801902b261223aa256d2f5269e182423484ad205620f497088af111616c47c844ada5ea19b49a78469095a235c904883d165f4b849aa44ad85c6044c26c8b2f206612b297ad003269e11a4815883d25c23c949aa502b82260b8c16b8611084247cc979867b20553fde2d590e09f233fdc7c8473f88d61cfa7c0c5911f01400e46a8589a0064bd49ad90030b12236c266860710de2b6a9add0030b1211a447b5359a18e103a9abc09308214d562d886091f22222a9a9c7110d353dfe2d681a30b223dfa801d00311994d3623488f0a00716244379003269e186423a84cd26994d463049310a69f11a4469500388d2237c2d6934f26124c14801534f8b5a0b8c0898acd265a400e30490029eff18e47bf8fe6a69b1824565534b9f9a4d2639d878896b7189c0688b5b0951411e3139046a5eb16244764dff85c6004c6ff49f989da27e294fd0cf25f2140a7c2c49121d11a66158906a88d323342c488cf0b124d2423482e310de3e144654469a53e4d2430f860908d21834171811309b24bcc8708603084216ac16b82ed25ea481499684e30d314d2623488d4a5f709cc7dc529f8b12233c2c4846925f621bc94f860926914a7e171899f1f0b139c26386090a5a187c20f8699253e3e1417680fd04ce0b5a97dd2fb11954d2626384e5269103d605b80f48eab1d5428d534982f611b45b853478b7621829a2c52d0b494bee23492fb25e540ae328902b1f7112b625684bea5e7136408982e316124bcc2604b37966e211297dc42125f54c162669304a687164c2f3533b84923f92997c1bb0ac9481e3a69206a5f33f9420590cea4e74be47dc4b5b8ee6116a234c2e3265e11a4240c589119d11a6240846924e51ace06880f888d3194430682e3098a19ac2638f75119622ac443932d02262d6c21084fd098211a490780b724220bb40bd80d1066e03d4359870aa4e749cc45c44818b1249cc43788ab117218243918709090205ec5b88ad789c62b5c86752d386d622e2939c2e3265e) (ReplayFast.packedGroup 6 0x49243834eab85e24bda656ceab195a38c29a5d2f30bad493e0b882d69103493c593485191024d2a427c84f10a14dfe018804ea6fb0bbc44953778b2a231a586c11116194dbe11e81f8a49f022c2d9910b0e06174291ed1b107c5053603d814ca43b181c90e510b8b66466c8048c14a09300cc02746ef8dde2c9a820cebf1972081c721503d84a6079a3a8c07720811bbe3a88abb09be1bbc04584d916b240f4038910aa07b137c26c8abb04ca01dc8854ac3a6222dca3a8c08b0b6630549588703a5e6294a377c4dd05ed141e2d98550829b01d4132408b96b216cc30782e7011613744d1814b029e40f481190cc81170b9c1988b590b66183c0a684df21c219ac327936f03fe097c6b990490442069c0d2800103fa2b0c02783db249e48f411387030d720f74003850707fa022c3a886eea6df16cc26f903ca4bb1a7490dc027243540f630782e70cd617e48708973207a15520a6c2e716b216cc307937726de4384335864f207a097c82482210002493c92e814ca297063c0fd503d85ce052c0a7903d0ef50646300819122954dbe9bb82e716b216cc9be937f04be06949b78220a6ff19bc9bf538182d204929bfd37715762dec9bb8abb26fa13645ac8145024a01c40b386d509322ee255dc01315754df617382f704be45bc1a48305056d4dee01f854ea6ef0b9c5ac85b30c1e4ddc870866b0bf215544b9c14b029e40f40529023007a4a6c000495d88ca271a23cc95d12be11e44b9495d88ea25729bcc3e70a660d642aa537796b24ddc95885b3182a13642a885570bb214cc7df825b0702173403c803d1bfd4dde2d98b5905ce35cc17b4bb9977234345d280e719c935ce12f822497732f745dc80ed1ae52f7607080e317b94dd615b916ea113422435c537386822c9a9b8c3810a6615429b7c3492603091c0fe521da4164872427d301109e139c3d4503d802e004c3278125207a01e489ed13d00012a5e1548a9705494af626f92bca6db3dac95e536b8bf619aa9b4c42125794d8e27684e9142921ee2dd887aa6bb0bc49b25211849607125acd36316b216cc9ae8037035214d42a74987849e1732479d21111e525264c382ef12914d9e1788336a6cb4bdc421536396b216cc9a38556a6c30e9461f535f85763c429aecb59261d4d4626c9350a6b73bac78786711e254d46214811126a24d5699384c0a6a3136425e811100314d3e20f841b14094d3608684bca47348e48da5277817a043c93b534b8b16219a140c61505022bd29a3c2170bb1248631992e10c09243e4878920a6870bc4480533d85e2404a8a9c5950b162582607cc0f17d2454c710532988422d6a4aec47f12b94c8e154931f815e1812988c07300e20caa6f4d2f30ba92d6601c8de916b22c9a440c59511014c261d583c5183942ee17890ba969f13a45a748818b1a22028d4d1a923694c1630392e715954b8613692e0a3534d1c8d493018b76215297ad223243d4bce03980750b994826274883e981f482460752718a02108493852e184de00626f4cde9042e2c9a96cc5cd0bad4aee62a8db301ce3872939c24d03892c1630a8b04917f4aac45f4dd79d7a3cac1608dd6a4e3140426c84c1021a1424937c40b0bad46d630a91b492b3177c217492192b20bd4490526d9dd2145c6f94de9807237a292fc111098148de0b6832aa45f40448c2922985e244ca908c4cd13cd48260ec81cd17f537a617485b30c1e15442fc85331bd1481e7ed91c79f2a18b4158469388e21a4a8adcc251d92074c746510b824a2dec0a2507989be3dac00c80bd088d41d630182a4a05711d44824c0f9cea454c6074ff784ea1eaa7f3c03d018d245e4a782f5122d243e17982f1121d3f8e8ea816f05453f5e05380a90c093dee13782a49393272473a81d7181d37fe092814496b7136425d44a789ce129a596c38b1df928960dd8a24961b10a425e4ac785764b92526c6190c7527260ea81df17f5268e26e866a8f5348bc8bc474980c2088209fc2e9021604fc03e824304410c1e1838a4c8d27119c4d145e7884e0f8a234c40707ad0ad6233846f1391099e13385e70c220bdc26e8ff7158e0b8c15a8b55060a0d2412d81f7001e1d241358dff2572042c7e291070c2617d47f4878b0f121dc47bb8b0c856b0ad43a4861911aa3fa43c4873b0c32232c3498886856b1d2417b84dd05c6044c8f9814909c602fc7eb82ed0c321ea446a4267856a09ac1338603158e179c30882f709ba0b8c328866b08d20bdc171811323e640ac5ad9323265111a630c86091fd21e2c2968469119529d61eb928500950ad62f38ac7056a235430a8f7f10710ad6596863714ea3dec15a85911e213dee17b84870b22137430c86390f121cec6908fe306d202dc2258887083203447bd90b09fc7186431c87930d6a1e2439d8d211196221c45c841f01a211741d380f6961b0b8c46a8b5d161a23427ecc11309812b1e7ec8ac6965b0bdc171842102263ee400b8b2c9fb3179c17b848911a52cb626e91f3165a13027ebc11305ee1374171814b1fb23f5a701c2bb05452cbe039807106592c363288e0296070aec1544ac785ee1e0626e85268eef187c3bb469389da1a4a3a4c2f709ba0b8c32887490bde17dc819866a8e930bdc171874906160d247f190b08bcf23243c0826b0bce2cbc2d6860925b64c42475c0d11b311e0641c8b031192)) (q (ReplayFast.packedGroup 6 0x6ec4124195832a09140e153b9814642bc06f53b7a02e00c4039804aa76b072403b80dca76700bc06353b181ba036c038800d00994ebe200835f073926b69d789ad02ee1fea9d7c17b02ea20a2522c3a91489051e2da8146a75b269c1a453ab89aa13d425e53a9849a07229d3c5c10aed4e961f68410836300fc0d853a3807e43049cbc1bf03512dc62678b70957f11ac55f51f789b647da9b4c4d1017610ca946c6170b7619ca3ccc5ff097a13041b393268eeb193c9cb47398e721c3c94647659ed61112277c4ef0b7915163348446857f19a429141ef89961c8a0c5c2bf03161e640f7452d8a5a1d943ba93690a89433617290cc95af43a4230872316e21c2456b53a188ca4d9457a539f9e4602ac00c539d8ac2157477f539b83e20bda9ccc0ab2431336e07680e719b5472e26b91caa72f136450b5395a1d20ada98bc2ed262d4e4e13b82b68de7187c3799098959317dc2fa811316120b8c56453919e223bec2af8e889d53366c7548c22a71f0bb4563538d82264e2e17182d6a71303fc872538790de487a9c2c4b305ed3b1e7639190a7070e9c79f537189be3f229b6c37722e145a60719168811b023404880f884ff09a4177827ea6d34b6c0d081e904394d963c593618e66458a9aec6330932180415653458b6e468e8d18554a65316cc97ec377212d4bde124903122854b962b99272956705745594fd989b23f6296dc5ad2689462e326917aa16716b48594a3982e228e2042c08523152c3626c8b0c8ddf16dc3774b2989ae2ca27f8c1531fe10bf60ab82fca59700c47fc425d92ce0bda12bc25d04ae01f2904c4d52411030e01e8fbf018549fe29b83948d8b05d436252779f7e3f9a938c02f0099492629084db09ba031291cc41f01fe12a2919cfd3095a199c2ea522f807a0e02914c4fb0a452b7e56f863a95c7171c571500189f229da362c4cb083a02ec21886c52001488618a831300f9482627a8522a36f05e4267851aa207440c2e851ab807200f40a2468d8d1a30d49b08c52a3530a3c302515d8bea17dc05a5153812a019a792cf251199265629983750a9d213e4278994a1774dc42ab4fad85e2225a4c6c5bb13193d8e07680e117613a9630085f3054d37fe2b8860496b30b9c55549798f1646dc98548f182e20caa373c9b7099a26ea24cc6330af904fe174814e8273108421281248117126409c82e901162d642d9860f11e21b9c0d382bb027e268c02786a8827f04e45ac82e9093223c437381a5027e069c26f936c92b70f9c00048f182720ba409f85b316b2137c1ba86ef06fa006405e814e8f1f137c93b80188ddf14d40d28550893304fc26f8ea488e742fc0f68578833b06740fe41ed8b8a07f209fc1390b6611cc60a81a5034e14c48cd82e901162d643078b0f163e0aec02786a90cd60ba402782bb0d52268c24c8fbf1fce0e041ab855909b204fc7b186ef1bfe19bc5738eb11e0a3c2477d8c2102a206243c781ed12b504fe94785d905d2098410590a90afa15ec2fb85c3027e4622239c08b057604e41748b590b66183c23988f112f2069c02791aa91e311cc7524479829e052c0528b7a88e7022c15d813905d22d642d984dd093223c47d681a7034a013c3778251206a454c23988d50c2a22ac4ae90bb08f13eb617489789bff01e46ff48f18b66176409c915d034e06947d682e90b66153c29988f0a2bb4c3c7d6c13909ba126404582bb16b216cc7d681a7009e176481a866f22a73a2461081d71e213eb67df8fe705760ba4111822504c2014481c8fbf028a042c16892e516c225fa4dac26f024925264a489b49ec73eb491281fc9d570f9400049798b6625e2752c1390b6649fa4bcd0d512bf14d428348f1a54200640879188910300640878f228ddf088491081fc8dcf16cc11182250aaa096429a81fc8bb739ac62981cf1d4904e64bc919b11021b9c23086ef011604e4293895f05ee11c490188b50eb223fc47888e90bb62292565c1eb041125ce2c5898c90f74b6c464484f8992264a373c5b312f230548cd803f0a62183c42786ef01162d64373900903520dd40c68973218217d431982b310f6130409e8b61009e25fe7b18bd522ba2e7243dc08b12f2466c2d9860f16b21bbc4278973150e170c43d497392ce25cc4d14979811625a62d985d10e0617621e4c0470791259e32882e3134521ee2d985d90ea2142c291484f909e220437785b310f623fc43a88510842112c2a78557017e4bf243dc84f0116220437788ff10ea2144210813910f5214630392230c322b2a427c88101161bbc427919b027221444afc42110f74ca4260816b24e20534284485185ee214490188b511d21d6445288f10bb70bc49ae84e70e121c1c3918f770bb619da428c2f715ea18543ca870f1156214475586070b5e2b2c436c969098e259a428caf50f123ddc41982f124123ffa427c2f70116213c45a88a505e24d743838f7711f64b2c7e0484f90a20bdc440808b0dde4da457a87950e1e213a428c2f7011621449244139a4c2101409c485191020bdc0458af50f123ddc91988512652138c8da8fff245248e2428caf50f2a1c3c17b884f9156213c4288eab22a5214657a87950e1e48bc755860710a24bfc4bc897f093a257a428c4e712cd213e42891a9109e0bc4582887b09ce21b2919c08b0b6648cc9305249916a23c445282f126ca) (q (ReplayFast.packedGroup 6 0x29be04383ed2816015a523c60d04be0aec570940704be291ca0286112766097ca0a8a6f154a03845444a6fa80e5014130825f14de291a5a2c40925ca15cc00b839c94df416c33086632202505457b9411169a148c5378b45029e04c428a880ea82b183415d4a4587de2912a06c00f00c9501ea03860d04be0aec0ee8b50a4af183492b540784be501ca02825f0c1a495c30880ed16f65042a03c60d280d5016306825f05765034a0280a3154a039c5705405a81a097c3069404a82710242e854118c1a0aec544540d801a098412f940ca81f10241ce540d8096291aa05d0c70821502681c90350445291e30682bb148d501e15d8ae0a80b0aec57080ed15112fa65f48e4f1d1a500e0e78c2497d3500c0eb81d117d1500e71081dd17f5456e16d816905a927264e4915aa80302ec3ec5343832206aa70fcbf9180f37640eb8bce97f307740e88bd092130bc4179890897cf02c408e49a5980e2fe470f9401180e2fe470f8be692ef0bcc9a14939927225dc17789a497f3301c0ed81dd03a22fe2a00c1d517c51c360bd870d0a354ffe17380c4a7fb0eb41d08c38a7f74fd42ec53f98132014a9fbc3b71e8d4fd604c8050a74f00f405180c6a42f13444f14fdd8c0e3e2a7b4c5ff0bea4e9a218c41b08ca10c2671cf6d1fba3da2646cc8d19c52cc61bb8b3120b133e667c9216a33b0f141df8d529a2b08141018d14a0af17dc30085769b6b0ecc8ce4ce9a0ae33a2647cc8f1b6a04bc67e4e1f83ae077c0ee8e1e955f2abc0a253f3883e12a2648c55f188932260978c909907322464151d98bee47629f8cc5f0a8231aa9f7c4d509814fb68df85d085ff021c17f53eba0ca0e329f4c2df05b14f9e00b801504e94f962da8a168fe7268426787f296d32da485953e38c9a19aa9f0c2e127c207cc97753e18032046c79153df8446025c032486985e221a49b353dd899e1c8a56fc6650ba120fe47681a3107d1d2e2d6874a93af186c56f49d193a2275c4e253db890628229ecc5c50ba54cbe31982ac8c4b189499753d7a752479c2e95299a5be4a629eace8d1b3a09ec77753d380c208929e8c61105d22a0a9e7c24b224512d61b284b507d14f367eb8018a7971844991c2a5055205b499180d8945f003c51753c984960a2c891524f8b6e154273ec5c12561255e0b5924e90c321840f58956980f39f46038bf29cfb39f40e981cf1c7d39f671681d91cf94f1e1c2848707054f1642081eb11454f0e28a817ca7830a4485653bf8cca199c0a55393802e003c17192eea2eb184432784d70cd51d0620d861f213213a42318740a2bf135426e811ea2a7199433482208ecb137c3b2508d805a454a83ad13d06b200026dec03d08892f1617a826905852f0e6de8bc31789409605280a909793b1e26f844a9b7b04c45e24c81826204a46404db99dca157c73f4d938bea41d248fc9b312ae0bd448f4249849207f213fc625037609fa686cd0d1c9e3b240e68e8c9a1b34340ed81d11ce9343671b81d51c41341e910868299f31ecc8464c9789123f6a643cc87025e04a464b4c87990e04c46de4c83990631b2679cc1318c133ae008804c99c731cc67c812b1a19324e679812b1a0d320e684812b19e9304e675812b19fd2f16649812919052f0e0978db89783068c47b4bb7911e068c4184b9380623e22532d15f01e6039c6cc49ff93fe03cc0738d9293ff2ec40748c12852707240e28293200904d609a84411011270e7eb80c09013136c29346cf85ce052a365d03103e904d626d85270d9e020c9e081350046143419880e1101248048fc89c304f2336c4ff81530d9527fe5e48bc317960fbc1468291178a2f040ab82372049270e041850d176e2ed41f789ff2349202607686cf81064f0409a833109b614342918527090e12248fc86cf10120074365815302aa4f0c13c89c319c5202626d93c1026a149c24384890d9e148c5d191f922e91b3e291852723f21184271805516b2020c198850d100e20245d18ba107de29945c881550d9d29968fc8ba107de020c13c8b9302a61b3e0be8a650d9d2026041850d003a039c40486cb82fa1b2c34e8058901318640ab8ac1101248243ff841f1d8d445e0738ce69ec7357c22a8d589ac7126c08f4d25846e08cc6924ced82ae358a670c383002a03023b7c76f098104d626d8527090e122409a89c12782136c293852323f211040958131278609e488b8ba117460eac5d449c3875a338209ad3c10262136c29384410a0a10dc24484870a4647e43088f63026a43843358ced02621414093816b04f2048408e9209001a0054058838313864e4c5d08b91277e2d941c58a00a72704c488bd159075a33be0738ce099db04c4095808300aa0cc467a8cf719de0fbc1a1833d19da1a5c11681570b7a445c9c98300826b04d430c85ab09b6149c230921ea77b00349de53c399ea33dc1d68b92a32709a41624f6389b6149c23081350c2a3d8c2d5921e9ec73d8c9e0813109b6149c22084610a4647e427186110a0a46d42dc85d514d2464a7b1c4db0a4e121c45c4cdb82de03725cdccdb1ec62e6a0d8c03f00320dd40d853c189b600cc2938487009d4efe0688930a77b00541c14ff7802e00547fb53bba34a471438bc7170d49380601881af15ba06a2412ce010abe394c2a08f188fef20940bd87f69c03388c2a08e908a23144470047e18fc2) (ReplayFast.packedGroup 6 0x261600a839500da3164a1283cf2841260e5959424920f004ca1145bd84ee071a1fcc1df18ed0b260e9890685432bcc632406d80da0a84632823f18c225aca198b8285432bcc6308c6705220a820c2c99918e1041e24d83e880db260c0838c6900da318405580ad00ea06b40c28af318ca319c52b834105b609920c2c10718d20614633828d130906160c28403002604dc0fe41858156316c00f83eb00da31842de86bf030a31e4834906500ea0274006801318de07f415e912118ea101c6368c710ac20d5483b838d17060e7c0264185813a004c205840518ea0b2463741078156316c056809d00260bb408383f90d7e260c2058405030a31d24c1c06d0dc7318463b868790f207540eb8c6516562e0a0c2cc6f22420b040c243f9820e06b40558c5b02ba02bc056801f14c629842de8c7107de0fb46368c6f151a4eba083c107035b50dc6384185a0ba318a083cc79020e02ac62d801f02ba01b46308185214240dc0d6855d18ed06b6176806d18c202b4055801310f241746318a67223506161fe83f9282d041e43c81070c660372083cc790156316c0ae82ed00da318405780ad003e027400a800d0026298c53086050a62417463182dd030a0b0437190e703fe167c63790730b7a1afc08381ad0936317c7d081a318ea1a1c3388982a0e700541f583e28dc7007c04e86e320e61afc87b810707fa0fe424d8c6d1f6631ba82ec1fd227607da036d05d00d915d62b685750c090b2689082bd03f90a8643c80dc844f004c0e2406d8026070a00fc01f044e004c0e1801f00da31e411d942880db0b24204840b18da31d49a68013003e089c03681cb14c6298405580af05420a6c63492f7287101b6164840918da10146378355081631d4638801f00da027400a800d14c629842ac8c7707560e3438d904b225e0af4950912112f602cc62d512f8592172c2058c75081231b400f8227002607f4631823318d244bc9a6c45518b10b2600f8227002621e403e82c903fa318c1198c69283a5052164c227003e0054006801314c6298495082c91bff07144bdc56b1bfd0b2600a800d2542007c113801310f202bc21480b318b20b242b98c6d0d7a11544bd8c748d7b44ec7e282dc8593072c2e6831b22863e8a00fc227002621e4630822b04623194631801f15ce07da00fcc610462318c113801303fa08e463c840518de10246368355081631d4638823118c608ac632823718d201b404e8015001a0af495082d10592316c89086bd20ca462462f81810016007c5c19405269951062cf8c6ea87f056459e543d865a19b42df543b82aa3172a1cc23318c550d663694350ab631daa1acc6d06a20fbc1cf8b6b871a4194396878484fb31ac636835107de0e7ca1b8879080650d463c8c5d07aa0264595912b04fa09046308c6318d215840ab93eb16d550d620188790486509e59583d4a83f102443c941984862caa8ddc879044e08bc5958c6490f350d45c19419073e21e4636807900e246eaa0ccc5d286a2e0ca0c8c6902da507c62c541998e250dca1a8b8318ba50646308151046e507c62c816f167a31d2a0fc87918da509ca0f543781223172a1ad41918c250ce0eb8c7690f331c4a0c8c6102a221e462c816d02de31a463a8c5d046e0244a198b83075a2cf2a19d43118e221e462c81512832318462e809102da31a411b816f18ea0e7c59e487998e20fbca0c8c6102a250cc6398c5d0122115463a817118d208dc834906501ce2e0ca18839f07a231dc43c8c6aa86703a462e543180e20142a17cc5d01ce3162a16d03103f950ae33285d8a8532f0c634542780f201c41e791bba3760132a0cd42718b201c403b94191706012c007905d03855066a138c5900ee319ca0c8291202d509ea139425a84a2e0aa13c071019a31dc3898c6503b6246462f5419a832317aa12c0e718b9508e13b81c2920f012c5c147138132012c62c8c77003600c401993f118d631dc63883b701320144a1083cf18da0fbc1a8890706df1c6c389836ea8433174a0fc0e918e52dd60ee8c5f16ea319aa0ecc7700ea01c4039941917062caca0dc1db18c950660ee8c76a63f02b498f541798de4ebc63647e986821fa259ec3f1167950566338aed18bd4e669cc84b915560b8c813541182ae08b42ce4b6b846641a25b1c7ab16d5241e1c68b630ab2157c63c8c61120e49caa03c09307421cb49d25405874231ac019839f009d4d361c692e58abe31da91ac09918ca076c63b515b8126105282ec29118cd40ae91a804c896b100c25a4bc38516319a579c1d518ed27ae1f78c7093c3023c62e499998ee1a461f783ab03aa076c6338c6118be2bb462e8c6902ae1a445b1834f06aa2bcc637851513311a460ed8c5f18ce31740ea8c6115da31a40ab8093045e0fbc3484999a64e31d24c2c15101b925ae63b81d109e2317a4aac2e900c2053a4a9cae30ba925264a48c35075a3cea4a4c3a1074e312a362c81113d627844cc86c512d5251e5e1905c923f247c4c282ef128d24764a289b105de260a485c90b123a0bd44aa490b85e60bc4485490d923e0bcc178890c923737e45ea80eb1ad5243e48789489213246c178890905e640aa48dc91708ea246c17a895299af03ac07880f319ad38be170915a969b1ed405d883a95c313649a64aa5954a38bc1168e32954b08a41198e388333005c0cc85070709)))) (q (q (ReplayFast.packedGroup 6 0x7740e88c050a2a30024dec9bd1bc239b428a8e66937b26f44eb81cf1bd6145475349d797c2145462a49bda29e3a824dac2ef02ea275a4ccc5b52529260e174814892d73bbc75982c11b99218e2688862923709e47e2932e920f465416a48798b6a1762431c0bb15f11fa600a801101811d4e05d87d08e3f4b749ed41e783ce32dc652820119611c4e33383448e0b13a450946e384d626d2078d1d10dc633740788bb28dc703ac0728b9c8db317d430182a68d870b9c1a346b184be0d12348c949077230fa343c2e705be04722dfc279054d16f6532891a8a27108430a8b17089611841b48b6887c309ac1f044b986ee11242ff9170894316dc2aa44578be617d4580444f883e144a1f0c2e307c10a0617a826901a211c4140440185da2c121fec06702890f8658483e11fb10fe62da917487c3255c95a436589e217621aac59114450c060b8850885fb0b8c328861115050b269b18672857b18042f982a4855709e47d142a1818a25fa13ec097055509161e89078844f0b9c1a4400387e2021c25281030d861afc25086a107c2000c02c41e783ce3ab41028e3e83cf081c1018e34835b02445394185831a40d40d590612335007e0c68b628013007c00483f91705007e632801f18ed027e0ca90a9044501b680281c4803f00245c1801f18c22dd4a17401f8012075c5c1400990f201b463c809f0012007c63282430b8601f200fcc710012027c2ac818518da01b463c8c7710f20fbc1d581e7049a01f4202801f18de1cb41aa93ea8013027c2ac818518da01b463c8c770012298c53080730132319463883ef075606b4630857103b6317c6338031202e0634143801912f62d8c1a7836518d60e346379065280d06b61138c76813f31dc0d68c61013e089e03980750d0d027e0c28c6d18ee06b4630855f00da31e462e887903ce3194121809f18e201f463783ef0756102c1aa8b6b18e9079e5798c60837b00cc02541ad80da31e41269273203e003c62f92350095061663b806d18f2507c632818503b6317a0c2c1ad18ee01b463c941f18ca0614039901f133106b663b806d18f2507c6328573133106160368c79283e31942048c7710f201f4126899880db31dc004806d0ab215742ad8c6118da40e4631818518be00c40c6801906be51020c2d23518ee01b42ac855b18da1574630903918c621e4a2084012256506a036cc71030a31b463b869118ca4fd40368c73030a31b463b869118ca0eaca1b8c5d07a231ac031943520ca31d4396827d035901b60c28c6d18ee0eaca1b83fd18ba2914396872f20ca0e341aa844f08a631bc63a8c5900da100c8dd86b0835b4e94637418598ee061403a8c71258a31940d683930e32014c635931927e20edc4de41ad8b7206146388c5d080e31d428a89f5030f2b7c291418598ee00240c28c6503aa076c6308c5f0062063400c835706c638020c2c879013244ac4b58c60813f1014a0c406d98ba21e40ac815318ea316c20193990972140a031c3ef0742218a00fcc5d07de102c63a94050a2a456a004c0150b7e31b404f8c5b00120fac1fd83f5030e31d2004c1ad00da3164a1d806318c206f4634800904820a82004c06318c200246338277037a31a42df8c6d030a31d400f88790d621c149728af318ca1fa41a0943d18f100260c2800918e906f60368c5900c631840c28c7504f600260de800918f2102c03186e28013018c63085bf18da007c2b0906920ca420c0044187830e31ba0dec1bd18ca01cc0318c61001a0b220dec06318c216fc636801f048608f463c8c630ac240b488d4063830a31d40de824518c6093463c801f047e31944f0806d18b2092c634816103ce4284031807b10f2317419981610a1619b4068830083cf027c62d84b9288106f6638806d18b2079c63c81bd2849079e04f8c5b016602c40098a6314c237fa0dec5bf18da01b463b87130d2231920c3c4b907d106160368c590b7e1154636409f844e3184150809f18f201b462c88790486260c04f8c7900da31642df8c6d0816115463a4181a25a292204fc5bf18da061404f822718c201b462c824118d209ec0d68180813f06b42df8c6d013e06160c28c64813f01b462c822718c20604633827b18d216fc63683fd02b6007c8508753030e158443c809e830316fc63683fd00da31640ad801f0d621c7c8509037044e31842b08009837a2bcc004818118ca0e3462f839f008e1c645c141878b7e31b41fe822718c2158403680fd18b2056c00f8a5f04ee09bc05a8419035a428435890370e3e115c57981bd001206040c3838d0db231c402383ab03cd089e00982bd044e27847c68c64844f0af44838013044e0914125823f18c631a463285bd05f9089e15e8226920f16fc4f58c6c857b004c15e824b1786070a181c67d00090bf616082fd18b90af663485bf18da27ac03685bf01fa299c12681ad0ad631640ad8c6d003e0054006801310f2298c53090a100c6241c22a8c7508160af4336850b085224840e142bd95660c0c63182bd217d299e8ae90570aee17fc05a4a57816202cc2ba499983aa31824c2c075072916fe0368c59003e00544c283eb080e100463a8c6f18e2058ca1b86b10e5e16fc1cc839f274916fe4c2840718ea01b462c83eb02c631c4a1b801f0d621cbc8508753081231e403a800d0ab20e4c0268b8318ee0f1420a84e90b7d) (q (ReplayFast.packedGroup 6 0x32fc0958dca9b670b8416a4dad87da103c02dd0c700b52ace24384db08991bf67b5844a82bb057455982c10dfa412c0824dab8c9e1814214c429084e00626b2c031035e14c47004c7d8722295c00c40299b5236b463e8d6519ce36cc0148daa9adb17fc8bb41018062012c039901f020206346b6856b1c0135b69b193b70062012c0398d6d203d4d8e018804b00e6407c080818d0ada38024f2c9e50e550406080854d06c94d5e340850a9b77202c40a8c9d15b535b60c68faf035d10561f98414820300c40804d6188763e62676c037035d056e676815b02aa05846dd4ced99da054c0ae8d6c99db33b46b04907920e0b723f6caad15411f8e1cf8410859f05a41678be681af035c3f187ec944713b451153518616495616f82d49ef33db47bc9254a1cb139420f90e508b603f40668172a69b44041565337826e2ba2722ce4503a23a02990c02f27994bde0d18844a5cb00cc1c252e39e2e4e7474652dd88ca2382960c40b0ba924de2338471126d345668a8008a3534b848d452b582da0d1c3a85295828a44e48134c9988e211b44ea40818112020464c42c58b6e0b14377908ea4f317dc3008578a4db16c441c52358fd2483a915c667262a475e10a85d88b032dd42c0474b8c121d2a37bc2ef0dee45ca4b1c97712c54756341875b09c646da7fac58b0b2a230a28dc7570e1205ec7fa93170a35139e297862481ff139c07f51d181d22e42162c2c50a9d1feea0088e0858b2bac0d3855681ff03fc26582c481af035c3f1c7e30ff60bd43ee51bb8176226a8cac7d70176237a8c9d37d114d45de05a8ddea2e70bbc8c947e385e20bbc3f1516782f24d9a8aecf771f8134066878b9503be34026bacd0f22d235d28adc60b1159454e3008c5c96e32f9c7ea811c8feb05e45b847f38fe6134426687f4a29f1804137933690d305e4434512f8cd2199c3cc8554a25723b43e98179116144a669b8df301c23652890c237046639c2400c2bb18b91fbe3f7817b1001447688684ba923b0bc4560490b9216247287fc5f70bde17f4301942ca1d702b487544738c0217dc2fe8603206211ca87bc6010bee15e414a8680a16f2dfc26040b18162048a22cc41f09da116250fd363143d319e30e8c66a14f187c971509b87564ff2565c5af15952c661f9935694e7004c84d42678a7a099a4c0c07713010fd61fa8b188bd717ac539502b813240aa0a3c25f028d28b63368a2c9ae716d46b94ae989ae2ba2813c167204d1276303849c95b7182c56d45e58c161792440c2e3110142862da90d4a13700349a84981862626025eec0e517b935ce1728d72856b11c415a508385be49e22d3c26d0b4d41de2d992c0939f0d5c1b0844a9397273c27489caa0e70b7c7914ff9835606bc0c791528f0f00ec7fc477f8182031401e8b2887ef0fdc28a91a70efe1e1a834c33f0cd53cbe2fa91d68d5f059433886ae929316cc2e1839325811a46348894907620ea41d18c328d231a4479783bd076a30f2797cf2f078630ba348c6911e6140de8bb8ef894e717cc30085f914e540b605f80bd1bbd408e12581c8a00b482c3914fff883217fc990842e9fb313649c24fa38b6a4f427d0c2ef18ed3d1e092927c9d5b071481a85350aa13a861318b269d3f17048f546f381a21bca71ad0a7232138ae27e8a769bff16d412f8b871ae5371e315924b229a3054126901683cb162c0dd81e499f30f644be83d699bb0b9c8ba46f385ea09a43794cb782f233e2658d21f0b56174223bc17b08ee45ca63cc1bf033d31de1348dc68f67187c17890d90f6619da63ac31d05b1218e305886298e7181c9154c718c1e459a475c47111d51a5626880bb0d2a10c259ac611166931be905921e98db16340dd8e9e98d74ac4205910298d313ec27c8fd30cfa0d2a348c6911e8d24fe974893e8d630b943584c5998b23d9c16a4c678a5e16ec2b24c658a7207f2631d26d1dd5318655d91d298bf4f9c53f40c7807a11047df80c698bb0a9c154824b00d9316e6f28d8501ce2fea62cc24b039530fe2448f94980f40149394c018c0e42da38bc3ef08210db6013836d0e2e0162287c2f10d8e2bd456087950a1e1c3c9b34bf9857a15e25f8c46b23212f4e26f814f028a0b8c09c4bcf9fa6089a5c3c1ab035e16d487f44ad8816093c33e8bcf02e22e1c5f882e7029e29242568fd30c2202949d9809a895b093c0b8867d179e2e1c2058bf91492093c0b8867d179e2e1c5f882e7029e0294811840b060a44940c0866b0c662f4c302828509592fe62858113065d2fc612781710cfa2f3c5c3840b06562fb6089850a97a7377c01785cf01352e1e0a586cf170d2f3e26c84dd23a92f0e300826f04da2ece847917097071fa429d8fd12239178e31784f90b9619fa162cfff0f5a1be43a385e305892dfe08e812302d612ea5bcc055040632b25baca7f07292dae39e90bc96d31f5405d88dc92b325647f4487d90fa1a0a584c2ef05ea264257cc3f716fd1bee0a5803502910b0e2d286fb05852bce370898705a90fe617283f89507029408f4a7394fe0e62533c9ad1bf11d56273875494cb10148944a29a6c628a2531ca6314ca2f4c0e78de294cb07640e68bd094c7376c5e781d31bb12986013808302562de40814a5f8b6a426a509caeb0aa527861b383e6937b26f44f08c0713d614545f649eb9c56075c5f849e197f2) (ReplayFast.packedGroup 6 0xe7c319855904ee3a2459e932304d611cc758911b0dae1cbc3c28df8967b3c3c31985ff0c0214dc154827907c6130c4714317862e2cf222ec6190c6611741534b3d863201f20b2c16504662cf2a2ed08712f650a632f85d89ee7196c1c88a8d015e412a362cb45265d02c6a2d94290b8216e43628b450162138c7b98461236a23527b9c3d7250a012c002851f89aa149a058d4290d8a18dc15d85c50b8642c428f8f73018a0a6414a85230cca13542ec80b102e62cac4bf544fa8ba46427b9d42928b642c4362856b168a18dc15d85c10b7218cc291865b0cc213543028f73054e0bb4a2785249ee74c7c0578071085600441ad92468a3f50a42e185c521621b142b581bf0c6e0aec2e085b90c66194413585bf0a3e0c6433286690cc2135403e85d90c0a09847b98fb88a3f0bb4a27851e8b7f09ac2df46c58c6e0aeca1485c50b82519c135826f0d8a23c4151816f158d1b16292946704d6148c26a90b108c2164436254678c6e0aeca1485c50b8617042dc8633054a0aa413c816d14e2036400a80af28ce0c0c26a9354a8cf0bb429290b1289f11845828694936316444d846958b221a52a14d45b0ba216d42eb814d0ea218cc31b82bb28520704595944f0aee0f5429b83df223203644bf544fa8b617443328c8f201e16d42eb87512852070429184e30a4e11840a68b2b037e2a1c31983910ada513c13590f728ce51a62c888b0a8cf235448e88a18b222282a27c751263e18dc15d8605054e513c3728f9912fd513e0a687511586142c25b8fb8a85317442da81ab0c6e0aec2eb814d0ea2513c5958be88b1f27cc2c79428a8cb14240b584c0a8c7165445c54619b2e039c60f518385760a9c0b79183263d249e4638595124d16fe2df86bca4ff15ec2bc840724fd33b610e8ced044127162ca85911389418e03d807520c5517e5238750a8bb21bc31b86070f163ec464e8722a8b716442ca88c09b7b36f422349d18c6e16542c889d0941b21bc391482b8f0e112a34aca0d0d2a20aaa26c5c3072615ea463c8c70b1e23e255fcaf50f121cec7bb8615157e429c27482ed0b7249e4a26857aa33f09e48cf544d87124cbc066845e927f108449f477fa89a1dfaa2cc0a502452efe2768bbea8af427c20591ea95df137c30192e106f22bbaa2ac0bd0f0d45e627686191eee1cec8bc855b08b1514e135831b25260ab427d827901b20b740099142a8a318cc20c85ff0c061264156838908bb033422e544f8c66513a3bfc4d50c9e18442438b170efe02943cc8fd6a89f09041218bf8a89b121ca2683711651513624386110c9e1084a2385a7017e41e2a25c279055951260df8498a88f184432784210b4e3b1c1bc837114e6006249fc6110c9e24faa22c0bd0df950be05182a8a46b0c3c03e4b4789d211ac8da4b09a85e1ff2269c4d3136d1dbe210876e938b11944e249cb8cca174a4bbd4010d862d1c0b890b08a5b16b4296496394be4dc24a5d0031581249e27689ca9227249c48989271612252a493c96305de25dc4935173a46a4c9a818c30b24ce45cc0b590cd210507ee81881faa88709ac0b7816b0d7a0ab2a20d24d055916c62d88f86a87b13fc8678169239550ee308864d09be0b9c54c8226a8730c4486653718c224dc2a1bcfa305ed50d62308780a86740943bf542f899626e2a14c7fd099e26eaa12c14f00720862a11c1a311813fbe8928fef0d054e069c08125284313ec3414fef95d24e026f7cff7070527fe4ff8dee98ef0bbc0bd8fef18ed507e01c8382a83b09e40a4541b88d6274aa0ccb610291505e9f38b748b0317fc301858090e713ec1a482631fa62b8c4395173861645cc93348638836218aa0ac6191801501e04b8068a60f16d483e5173a60e1a027f8c38704cd325627a92928bcf13d49d585e7097d2a7e2318b1a89a713443fe433789ea42c2096ca9f097d040e134917305de32547f88337014204b4081817f09a5177e58d85df243d091e0fe8249048e1a02929d00124a53ce630b8c009ba33d0c79c84a51ba107862c581e0a1cf09cc06046e589ea19fa0c1c497162d009601282050306015c37290e6a08f06fc823531fa63e0362a02c4db09295006173834c9d4739a462881cf1d4540ce16f903321c14ff66ee8e4d0a2a39225eacbd51846145460f4bfd9b0e039c5fe53f789b64f8a9f8c0bb19b12c4626b8b109b07073c6c151cf992e12242fa91ce9c3f387c6f08be1039e37aa8c0c2e323014fae050849b02054f462db93d0a7b70ba410e53cd88823f9a9dbc4db0a3d4e660ec8c02a707136c8f7510788423dca365caa901562d840b3910685a7181416986caa137426c62793831e9547d630085f70bfa180c2be91f520ad473612390fea137473484d8c42a70b40e48f8537d99b61f7c8675367816605229b1c4df08992c062f985f509162c02218c4d1017610c28bbc6111fae10ec3c351318a6a06342a8487788d6119443b4ce99e2a3bfc22a8d9c993705c4868832698ff31fc6744829905204bc0958d0a905300240948c9a903b20742768828a18f44c45aa91be991f197c2e84c7f991e04c40948c7e91c74aac4fc88e2a097135426d842a9e9f33040988dfc9c030804650498586ae0f344c24dfb874a4fda209cf411e9e0e847ad405b80b6104a1b7c02707420d441b780628fdb1fb40314dcb8dc6241c0924cbf9bf6))) (q (ReplayFast.packedGroup 6 0x180422f8850821318042ff91f721a6151c08484490896118433288d50ba216e42b5845e8213151c30085ff008218cc1bc8ddf0d5e042459e8447055a199406a86d99fa61762084c3790c66151c35791f708c210f40208ddf1332042413c80d51fa6269c0a486d8821301046ef86010bfe26649978d6d140e3f4c08486d888bf2bd422f87888db318644378e308a8f14a42ff91f70082266486984d7162e511c225846106d221bc30c854725da487a2a3c86f15ea1e2c3b0921f0a8e4704267883e8adb1bd42b4d3830a01151e32a854713e5117e3198b4701610cae308864f08421812058c777016107b6369908882cb20fc63f85911045033637a861906aa11ac5f8934928a102c62c88a108083516c05880410b82170c066816502e202c402085c10c6e516c06685c302ca4e0c280816f09c618642dc82bb0c660a8c75282a70db22d142fe886d08c23fa48da879313620d543ad91b70fb22bbca238371215e0f520b2c6330a161dfc28440cd8c6e516c05880410b8218642e285c30b720aec3088633019a0bb49c1816508be06fc2b58295065605a42b48f6b06f24a141ea846108722bdc7f48b05028a07b22b4ca0712f61d443548af709e2435a195c611065601f432886051ed60de402483d488bf0594a2d80b10c6e01042e185c52706033417685c10c3216e415d849923b617fc29c853702da29c406c832b001a028c3c7845f07ae111c04c942a82cb18cca2d80b10c6e01042e185c52706033417685c10c3216e415d8391168a15a40b2931114e20aa47978aef25c20f8422fc4611fd22c140f6c795136226b43ed41658ca209ac9e540cd8082170c05886110c66117c0df856b019a193c2108ae909ae1814137816515c2483400883e282cb18dca2d80b10082170431982bb08be16fc2dc856b168a0334210864f10da11842e185c5270606fc0f6839f00fa2d2403f88d503562c148da8b47107e0592066d45b016218dc02093830576117c5a281bf0b8218642dc856d1ed61b641bc9285019a09e41ea84610872010c57b8fe9028a1e4c35a89e1135a03e22b6c63328b602c431b80410b864e0c22f82bb168a15ac2e086190b7215b415385fd10da11847f4878b0f121d1c39d89e106aa2fe4872859114312fe65a49223270d2d26573887890db18441e9928506e224822b6c611053225ec32d90750d521e8c225445f8c6e516c05880410b82186415d8633054a0a8c6c991d9019a09e41c4839123964b849c183e108c23fa43c4873b11c6117a1f0c3791bba0f62020c6370576516c05886330082175c2b6817104824e0c436857b0aee0a6c2ff8b3d08c20f8483e91bf01320f54220897e87c30bb42718ac102e2437c280835507c226b49768e3490db403c308863307220e4c28485030842135c87b83e30aea130413c82a88adb18dca2d80b10576010431986f517f215b482b8577054e17fc59e827902de121c280850909ae100c260456d8c6e0aec5fc81bf28b602c437a86190082175c1288a87201e18cc1c8856d2232380c1bc93830a022ca4230946921e605862c8912a8083418c31b945b0162434c30c82bb0c6621b41768cb10382175c9c18251008215dc59e84611fd21e2c3ca870f169205a40b091cb11c62b025a4d0d30bae094417680b10c0e0cac5739337141a0cd48ff40418c6e175ca2d80b1057632c414a81bf0382403c30883910ada15d488c8b4906f22cac573913f07b206ac21c8040996318cc2bc92790a720aa413c816d150e175c86f8ae71f7121b631b945b0162434c30c82bb0c662fe454385d704a24e0c72490570aee0a9c59e82790b7e11848e58fe90f2a1c3c8c18cb125da21b486c91fea307137c81681489c9318dc15d8bf90382175c5a48e48a23318447b589209e270de41ec802f08993926319945b016218dc15d900f17f206fc54383910ada380c0e093830bae18643088b2b15ce4c7c153826b17ce4b848e5837907b221bc2308e318f9e487a701c61109be2bbc30282a71ed609e437d4ddd805e11225fcc63317f12d2e8df8f9c969301c49f64b03a6c21eb2503d45d0bad05967188ddd02ca39224f0c8e323691abe2e183930d5e27842bb46d78976198430246af8b860e4c206445d88ca16445034161866a26c2058d45b0c6618dc05881610b860e4ca26857709262cf20b0c1610162516c31b845d0cde124c35782950dea14240388a75050e37e414c8d9907224b842de80e1005e34fa357c0b10c6e124c337845d02c2516c59e863305762d245a586050d5e0c042e0831b1e2612d485f8f050b3e3ac2357c6330dea460a22ec161016218cc31b845d060205c42e0907d21ee140c2bc86650f3209e4581445d8dea14240b78e02869f0c8403e42ffa2320f520b0c0b128b618cc31b849302c2170c1c9944d167a15da0b0d0d30c3202c431b866f1fd21e5438787890e76124c15d8f0f1e120fc45a4945b0ab21b5c22e826b08e60a6414a8eb11b323bac11981610d5e2d141eb92851df62bdc9708cbd069e0bfa357ceeb1e1e3c241f885d71e264d6c12886af1362024419d445d96962d24319845d168a0f4c94287ab070911763198b4b16922cf43028419037e15dc1c4839108ba0a6c6cc8df901c234fc7eb93211fce0f6259ec56d0ad60f5c9428fb50bad1b5e058863709260aec3378f0916962d2478790d328b6) (q (ReplayFast.packedGroup 6 0x1e43198637092e11c437f876f05ce137c816822715320d1c2bc8577050e2dd23b7c86f0fd214dc1f184878842135c36b40b1819a117c85786370162124c24383df07b102c6020899908be0c3c03c80710c66033430880b105ce137c81680bf044e019c0a5810d07ca000454c85790aee411c63e40b1808226640d5845f019a1dbc23080b08edf0c3c03c87e9227a266485783d9007a1ddc06092e1167a028c99740b188be01e40208999019a1fa41f18e9f0c3221bc21c843f0dae4bd4066845f00f201043f483e3087210fc36b8e9f016216e44f040b1819a117c03c87e907c610e421f86d728b22bd43c480411d3e1404066830f00f218cc3c7817327820a2455f80b08daf42dc05284c088bf010474f845f118e2664437860708e22bd43c686d70dcf1654373874e8daf117c23880411d3e231c4cc80cd217a18dc24b86ff0356185443786d7205a02fc3b78501124e31440ee8e688edf184474f86330842120c59489210a120d5c3bf46d78a6e032c26b876e8d5f3f9c9d983d488bf0104066863708be03142498487001a02941ef83d915ee012c9df856984c61762243cfe727660f6222fc0cd00823a7c319845f0a1214042e183930806108426b8577098240b48e4445f8082266431980cd09061abc7e985d7134e16e4020886f1d3e0d24176861908e2117a241c6330842135c8128ae92396036494480cb205a33742bb84990b9e121c24145479fa64f6403e451f8a8e09ac18292b912362d52066c637019a147c02085690fb61e04411899910de3a7c36b88c7138a1b1a36bc51f00823a7c2b487db0dae266406683d908e2214242dc2bf068d1f6e31b80cd092a118428f85690dae01044cc8e9f0fb6147442883d50726142c0b5885b289d2146437863715ee21b23edc637019a010474f84610a3e15a44cc886f2162214228fc0410ad2147c2308e9f255e138c27b84f31fa6175c2dc91b50df716444fe45698082033474f85690df51e3e5439233061e0d1a37dc9df1332042631b866f10de04222b4c041133221bc0668e9f0c6e19bc2b488c70d8e165437345698c6e033433780411d3e15a436b899910de0f6457b86fb05ce44e236bc041133221bc0668e9f0c6e1b5c3c7851f0a4a001454e8b59104611c42c4478f80823a7c06686d7133221bc31b846120521e3c3ed8005153a21b65ac88518b12208e64e8fb08fb7010436b8461133221bc74f8523098a16262c885888f1f18cc32792af09ee13cc7e985d72852269c1a4834d14920a1404d87ab00724f1a36bc0cd0dae01044ef899910de18dc066866f00823a7c08446d7819a010474f85690dae0dfc31b866f0dfa29d41c983cd0a1205bc5dc46fd80e24caa36bc569019a0dfc02086d707220e4c1e6838500721bf4187830d1fa6026c03e46fd808203342b486d706fe0e4c37e8391070a4a2431b866f133221bc74f878f04f246ac37d478f80823a7c31982ad0c0612ec26281088dfb01049448637019a19bc4cc886f1d3e2d142eb85d11fa6199425f810d0df7490408446d78c9e0f7c1bf863307ae4a14972804b1bbe109c1ac807104c6126436b80d9052a120a2b4c637019a124a243c295140d120e4d3935d068a0a1c50340cd89062c443198041019a3a7c4638615133221bc24384db089617fc2118569089a43042718461037e3f148da86fd16aa16e429b9125150e1bea2b4c041133221bc74f88c70c2a42c42b493b6890f120c588886f00823a7c06688c70c2a121c9b184710a6d163e1728dfe8a8f0c148664487819a0c02241c487090601044cc80cd1d3e151c26d8005153a2d642c785268eff170c2bb458f808226644378e9f118e18542b4c4610a6d151e0208e9f0a01121e2388041133221bc06684831d3e231c24384c50d8d121e02089991d3e231c30a886f090e42c429bd21f0b2a2c22243d3bd145e010474f88c715ea1e247bb89990c2a14dc2dc85c50cea07dc24382e7029e0bb40a48a9d00e2372a243c86f090d14de020899910de3a7c4638a870bae098c54e814f090f163c3634483808226640668e9f118e18cc21084d7162e118424184e323f246d42dc8a870bae15ec2bb85d104c6096c29b90c7277a2a74993814f216d120e26b8523060318dc24b40cd80823a7c066830115662c442804301819a010474f899906022c5c2b44301819a010474f84870a0240a421e848708c20dc41bc92e1019a0104319944706561e6413c848306220c04a26828b12fd120e43786f5021205962c889f282131b1c2408354819b01043198999035604240668305061e059458b86af03663f4c2ec8665088e3c4c3018c791ed505968698041019a2664084816516221864230830f05da47dc31986af10de3f4c2eb85b908bf2c1497a4165861e18441b88379086e40a449090dd1fa64222066c109008226640d591f70c66151c58b86af07ca00043bb844907a611341ec93630c06199457b85d10b722d1415680cd04f2117c24181648eef18cc1b8837925c244640df9047033e0ab47c182792571151e08491f721a6151c5888041133221bc30c846125ea151c5888461008226644378f250d8d151e308863306e20de421b92e10c0a437483a4109808218cc2ff8109061e151c3bb86af088e199436c4777a1a611842a3804102120c3c30085ff133247dc31986af1fa6175ca2e85b910de) (ReplayFast.packedGroup 6 0x17cca2a8ec684fb09f4058804101fe29d419c8a090c6e124c15d882316860b1400a8a730a0225425a1d21d10ea487a53ac99904fa0ce441189f5941231ba4f9ca2114e9208e4f9858b104527ce2c589f492c7162c5134801816209f431b804101fe16cc2ab837706e6281c5398a090a02200415d849312a3238c78748018b66155c1bb8ea10926440c2e8840914e902c613e80ff008216cc31b89f306ee4db44ca930f0bfe17e42f9853510022544224846111aa207c05882bb057a0bb49528b04816327cc07f804106ee4db42ff85b30c6e09f44ca930f0bf217cc40089510892112c46a84c508c202c44e690cd243920065e1860f12c620024f9c27d0c6e124c4f9899904fa28249208abe93e7282431b89f2903f0714939881e967b4b2c84783d4940f16cc2ab895f211d258e5e185b3140e4dcc4b14a0988ca11ac5044affa81e0f52577c535038a0af2219cfe90f161ccc21988c8957f0ce46374a098b162822538c04516850c3620d830c8d8f162c507430d95fe10ba058d16f1d422f0c2d9860f0a9e4c3c2ff85f90be614d44fd8b9301620c3453885d108120f5213ec04101fe16cc84b8633262a29b429893291786183c31b86c704fa0aec3548b652646124c00f86cb9fae02bc078427d8b66425c1bd8949262a4ca45e18ea105ce151c1878227219a09f40d48abb21f22dec8988b55252a4cba363c04101fe16cc84b8633262a29b49948637018a1b1c15d84930cde2972363c04101fe16cc4a493290c6e2f0c7508547061e433433789490b66425c1b9913d16ca3a8455b9329018a0dec98a8633035244c48a6932f07961b2c64687d908324ca492085b3212e0da43634ab18da62c9a0e0c6330b8a07042bc4a6d879a04048a649a188d611944d04a43a5fe11d498546c795ea1b1c3c591af26152886a0785d0942305d43fb49738b661ffe8b88a430aa11ac621b860481ff1ac431b804101164ddc07f87ff0c2a3fa42ca879312e61d6c2c589d3138620124a8c0a3018200ec55947ff8b2a162ca0d479f92a2088207fc6b126ee18dc020808b0b660c0451080ff14220a348668aef0bfe14d495b8b5515521ffc3cf854b08911ffe30a80410aae2acc84580a308e22c5c7f48c8d0b2a1e2440291790ffd284602085b31456183c5588a6d0bfe18042f9853508e227345084a6d808216cc51591710aa20df423889cd1772433453640ff808218dc04586b10602288455f916f0b6628ac9bb8aef0c0217cc29a80b1053603fc55d8be881ff010429a85f30c0217e42d9860f15662d8c07f4aef8b66154455d8a2301b12afe2d98a2b0b79288618080410b6628ac35893770c6e022c3378a21139a03145dc90cd144603640068abb2175288e03c9102944345bc511930d20c2288c7df930d008218dc04586b1060228842d985510c0217cc058830f01b1288e020863701161ac41808a210b66153c98786010be614d4058830f22de288a510c5b3145603140784a07940e45c401f92e114420ab2503c5b30c02281a4e6c2ed06823fcc58240ff808216cc559916f0322153c29a8aeb01624ba417683050b2a162c4e989cd100a03fc4b049fb8c0227ea559c5570aa2299e1be8aea93a318044e84a5d984234fc0768df894574dfc824855681630a940e2927304b602c2511cabb01b128862d9913124e6489c0d44a11855a0a4c939825b0ba5281e29a82ad24e640d42e949fb8be6258a4f9c2bb13c7031469f858b16d127460c88550938b1c6459349638552258c15349c389d246da4d7c23f0525258e89892108d6318dc02085b30c66466c98a8531007e125c23886b1132a43040df81010dfe4462358c637008216cc045919b262a11c424b86b1007e18cc1c08b0f009e0d5c37f914d1f5e2d942dc82870532299c77d8d9908aa46d2358d19b262a00fc29886330b661ac44ca90c125c206fc080832b2232140486e90750e020e5414d86c1124f11542d046b1a3364c5401f86330b660e04587848f0cde0d5c8a681010dfe2d9414a82870d62064248dc631158a3f14a2948ed9fa23f5a463c631064650822c1c583116521b63288ff090a30044a074823899a278a404d1b7262e3faa3edc42909851e3e26a866a8eff162c4d74777801a019a373c5910dcd120e2c8848313e612023b7ca2314211c4e8e58403090d1b9e2c58a2a80830104367c5910b1627ea357c61908e2487a28fcb831385120e2c58a2088bf1644476410d85ce13640868536819b0fa400b81f481631c4c2e940418082147c22f8041016203344cc80c505ce42c426e848300e205ac29bca5d0d9d120e02080b1019a117c062878108c242c42718e9f0c6e496424182ed0a6e2b044634537a4b203148588e9f0a6e3f4c28585d714e649d4256453780ea101c7ce86af014a297a241c7812162089c5e790cb080e0bfc24a445f8162136c020899908be01c418785272706148c230816b09ee4bc430c886f0a6e00044b1445f808202c474f848305da4e0c463880908c2252c22f4483808202c44cc84db019a120c17390b1017a089c05f8bcf04c64dbc03384f31b96052a241c0b109b64e0c293845f80823a7c4638615133221bc05880cd08c21dbc29b84f3090502c6020851f00823a7c303899910de02c4463861508be27447f4878d0dcd117e30880411d3e02c446386151332033422f90af061e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a2425d85f50bfe16242bc45df85ce010431b8fd300fa17142bd858984960adc1a2410999ba010431b81090b12193473e862f20fa170437a90d315de13ec2f186e50cbe199c2eb82b904820994595809703562aac92c8f99279e2fa22c4ccdd021216248cd83690f0211842ef458999ba0424a1a85888f3701044a24673a80219cc1c9944d21721c940078dca8ce71b0c4bb8263060d177e90e85df11c104260848cdd05ee010433983258b821bd464d83250482175a339c10919ba0bdc3398a430082268443b82531fba242496e4673808216248cd836923c63fa43c5921d26c223822c4c86f0b1104260209463169e04242d98cdd05ee0cbc4a485470ba216e40868d9925ba181c521879b1eee478c47186729b330104a318b4f23c631ba5a7c64d0c5e41f42e086f5062a197c2eb8fd3072651347b493ce90a736645a788529bbb175c854857a9b9706641ea432f80e601c403a832f179d264e40b84d113cd1fc64c984d10fe120462c88fb109a220426dacf6d0f2a1c3c7bc92c51f95242e0208591121536662c8887e90a716444294d6d8726140a66ed46319624ca473e8cdd19c74a9c4644cdd8082478c6378465119132c62c888ce991b3e5c63cc0410b22223a4a2c591128924ce0208591126520b64968871133620b44b64ab189aa2ac23cfc79f04392ac62f98ab098bb462c0454c518c6e4dd25fcc487162d21962d7886497e3170c2eb4b8389ea0b3c3414b6385c216d4977822104b20cb25aec2170bad2d166da917f234230ba5a1d309183e0ecc77c4af5a26206a2577c62f2002170437a8315157f3f4c2eb495d818a00222efc8750bbd20b60f58ce28163377c2bc4041905a02c4020895d06ee16cc73e85d1261e2654a079332956714c44ca854f218206fc0b946b18c1e152c35846e384f21b8c1564ab18bfe13d488e86e494eb503c51d867e940f2aec80581a90856064a4e6c631269a427a12bc25705ca0d2201bc0370076053a4b9c077263d2566298914d06ae4302416c0b1008216cc2e885c7064239f4318864d0c1e27344ac83690a9625cc5e183730c0a281c19185d916922cac55d8cf9085611849048823241620b2503c60f0c9a18c42a58bc30c0a0c8473e8683140e02bc8804a07a03e0ab24b9c9cd12b200fc02080b10b6617442e38631261a06a44b9868306462d224b9c9cd12b200fc0588041261a06a42d985d10b8e25cc4638b4892e702c44ac8041139a00fc73e8973261a06a42d9881f140e17442e38b48940f02c402085b30ba218dc27f82bb1fc5256605880410b6617442e383211cfa18c4326860f0c6e45c430085352606207c4ae89c712b20c8ca1385d892b325648b849739cfa16cc318864d0c1e0c4484f8b0f0326207c5038973219a402a503c601269a433455d49cd81620c840208e7d0b6618dc28386010a6a207c98e89c712b20c8c03e85d901320aec5f449c7864218c47508311213e01f44c6c16f0559257605880411cfa3fd24acc2bb15dd20b6303879d0e46487c39b878b0c2e256446e432186421724893417386ea05ca3e6c26b16b918f62f986010bf217fc3078c5d0146036403b816d15dd0c360398ab682e714c41be9118816301042d9882d220602c402085b302e62cc4186860f058a00342ec8261009618dc4cc82bb0d520e1c06280650ba20054416940f07aa0da44f98461067243d475685b90816148c26284d50c7a2c1457a82ed0f160a8c39980ab128e458c3e6482d808216cc0588173061a26641628b310c1e18dc84b8633262a25245368b4901aa0aec3548387054118f6416858b143a18f4507482d8b1620b2186c0410b6602c40b985d121ea17645e1830d04ca053404c92f30b66425c319931506f60dcc55d81a9247a44c4558914d16ca0f2c8258526861b01042d980b102e61744186882b081614942308523098a2afa346c5b30bb200341bd9325140d11f626a868c861b3a842d985d10bb22f0c30790970c664c544a4854706e60c3c89e8185229a4cbc1528f7314d105ce05880410b6618dc0b984db132a134c970830d0dde3dac4cc85d90ba2098402682bb12ba1aa459a8b6524e616cc573821508fa15424aec4db12a10c36058804102e616cc2e884db061a20ac4a8c40b0a4520ae2d991028d1b13dc29144d3801a0df42698ab28b2b132c4f644d3932a183c2a785ff0bf217cc415430d8b662654319919b262a14c49d14295851229ea0b9c6370082022c058859502e64ddc4e384d30c2a0a541b4830c852b165402085b301621764130898d0daa069c2e882510c6e022c0b99377138e0a54377881f12a2102415d895d0082153c31b82bd05da1254346498d816201042d985d10b72165431b808b02e64ddc4e382950dde207c2ab8fbf220601e44ae938f16090c364ae830c92a316cc2a785f315d6261c15d8f7a8d1b2c1457a868d0f2a46644c6447d857a05b44fd4295808216cc8b7847d139a43320b9c0410b662c3c8cd85311f7e030c4b98b1f164e01048cd83571f5e170c98a8633229a0404307928f04c208545738173052a29248558b6682e718cc8a6800116ca31c4143829909aa048c078851d02e5165602086370116442c269895d157d134e2ca84d2900302f4763423d83ee08f4912427da11e03fe575854e816303fc02085b30c1e02c4400827d06ee4db44ca85ff0bf2) (ReplayFast.packedGroup 6 0x396020946302120b842418651003616d459a899925fa00341bc80db02ca0f64017863700820acc0b08d6b1a0603946fc416582124c1c1708651003616d48ba85b9166a11844f088d4822b180c2fb912324f1035e274876e8037035c09381090b6a07fca31839f008218dc4cc82b300360d5430782c50dde003400a81c714e60f9c08a807b00f20fac98e832d110200041c385830722430c0b28ee91972021c4f284108723010403d8079065a4c3c504804102ca3bac73f8e4307a2073c60c411581ae518c0848355058a0054307801b0b6a18dc08a864d070e2d24038849313e50d5600d86ce822b100400dc637008204244cc82b301ae518c00d860f058a2524377800d002a0f8c2c18261217229c41c3804b0cde124c61081d71d11006e06b801b08c21e0422e401b8212160c12884830b724c1c4cc801b12162c143cd86271361006e24185c30212160c57385c51332035c174810b0036430c7de8aae803704244cc93070c6e035c2da8583148e259c02094630906170c57391e31fb214041f289df021616e4159801b05da2c141aa811527f9006e174812703fe0e7c020863727160b648fa820d07224a8400d84931e0a3c245378cbc8b0721e4084453f832a070c0c6821c89073e94084445f8bae04245738259260e266402081950386065c00b8e2f07c6242c1938ee71de2167c757432582de05b4341419184e6151a08ac115243d035e08480d700e201d45a440d7a8c604240c882c5001a010406b80791332012c06e86370082200211cc63700820acc1928b05158237cc73f8ee9012208e4a1f4191808204242da946301ae4c7404f899909061b9c2c1819108c221e42e8825108120f4c1b493a112664a1c1798fdc832304242da946301ae4c74020809f0dce26642c181090b6a17442dc8f7918f1027e03d85b50b8651342eb8a870386503404f418782321f6a08ac53f13f9035e08485b528c6035c326907d030e064430782c5001a00541ce843308be13ec025852507aa11841b486730cd613142c5831f0229162e02086191fd21e2c3c487330de2458c2c588ab12ea3e8449a467389f60afa22fc1090b6a41f4020863714120acc24989e288674884866419181ae04242da907d0d9d035e08485b528c6117c16280d704e621e488185472629035e084845f0082518c0c882c5002a478c2da8327227a10048cd83690ba248ac8bd85b9098a11c406b87fb0865035e582843301ae46ec05d82f51111117e08485b5008218dc22f869510f2174412885b90ce61a4c81089368ce72c1445582f318f1151e573820b1c5d117e0208c51021104561708015001a4bbc79181f1022a01f2200c1090b6a440a192c04102cb162c0b24191858a005400686ef0b6a0b9412f922700ca088437082490a8e0c1c08a9072830f16d4573895282cb243448f410d8bde47d2084c1870212518c086870b0d9d04360c394632706518c084810d030e064422f846b02c90646308864d0b664db41bb931d0c0217cc9879303266505960b2886f1919061e20085b3021a518c3bf85d1263a193408480410c6e4f5c0c3832521620ae4339867909ea2fa42d9860f0322281c981868c830f010408684010b6617640c38751263a19cc06e863710030ae41504187821a10042d9931d030e1dfe08484010efe01044008a090c1e16cc12e858b10590b76139831f022a0b72411cc830abe20466798c81191236da400c4010efe043432685df098a042430c89f48eff042450492410e0b1864637432585ce42c419284fb09f22afa339c5d921ea1d445954187808218dc15b86730cce0d342e78fd309f6061a339c5d90ba2098c634922110b50c9633e8872821b042419284010b661c14a31832508021c2c339887511e60424020810d26091c2e2d984d389be4db41bb84d30bfe2004575467388020c942d981090ce61c162e89103081642c2339c10914120424411921c897313b4382440182121b3a192d463064a32c42d98b31021210044c985d12206102c29284610ce5100608483251962010459385b30ba2440c20585b90c6e0adc381852508c2148c3348401068d120e31b8810864b0c9408494630e16118425c84828b07160c3bf44b9a6da0ddc25c85350ef64c3a241c86f09051c2e3859463064a0ddc987936d0a6a010408492e7109e1314637484f8b66134c0d4470b8212059402092e718dd16265078475144d0c9619285888df7250423a89348d8f046c97d467390ea0104982458980820424973924118dd0c960848a08821b258c23a86c68213518c0208cdd0212137c086832523de0bda192cb4f06490436a318109270611c466e82f728c6042499488a10df631e430d8fe90f161be45e281eb10a5042608484c5021a18bc2e086f505da19cc57786e50bae213c12883350a4e1c2c230878d2321043666e810d0b6619cc2e8878108c2162446a4673833204222efc5b30c1e3f220ccd32d1199043608484c503321184293810c85df267c17789708b1316e480191b483332354020946319ba04340d58637056e19cc0cc890b04ce24ac6da94688333252c66e410d99ba0bdc0848041021a0c9c48580410c6e06ac1598e43265a20fa086c04119ba0bdc197810913be043426294630c6e06ac2c485c3072651342eb90b9001e066424983d28b130b9c02086371fa601f42ef85090b8a)) (q (ReplayFast.packedGroup 6 0x16ec31242cd95ce4f4c03e4283858a31720b2c65502c90a062fb8249059a1a02138c6690cce468a133c46508d623620f2c2710c0907863039282826710849aa91ca81eb11c407a888681f305dc42e40f7a22642f40a740f583c203d400d8267050203dc00d861b0c721e5438787910dba03e40ba90db107103e63da87c904a6011c7e581e50fb239f43ea40f7850220d445485af008e1f1c30d86390f261ad406880f701f204cc85a4281860218dc15c82810c6e12543394281850216cc307861b0c721e2437884db15ca15b430d86390f261ad40ba89b5112e011c35942818c3618e43c486f10f161ccc21885b30c1e186c26d8ae5112a09a414080d1116e0a0c73e8102860318dc15c8637092e19ca133c1e101ea16cc31b82b90036099c59885d921ea03141808751029a037459582a086033c342d985d90a1a2d4c1cf81ff0eaa085410b82c522f63e9c660801509aa021c6d683e71e0d099e0f0801b0c6e0ae46fe839303c2006c07a83010b16099c99485668b1703942b3c6e70dc10c0631b82b91bfa3c443aa83010726099a180d3290925099e31b82b923be41fc45941e181ea186c31b82b9003618e43c587910f121be436e876b0de20c042c58267157607845bd85b30bb213c413fc0db12fd07860d0860f0b66259c30d86370572006c2b3877f011639f413f919703c2228a2b3d14b0c6e0ae444a88350efe07ac9bf88a9008e302a133c63701ea006c15c826684ff09fc7d0885484ff14bc0dd827f0ace0e2c4254267a62a16cc9eb82668b17183c5a98386860303d431b82b90e160c043b785b30c1e097431b82b90efe125c2c5477fa296006c9948eb323be41fc9e243018c6e0ae4180876e867702fc05e8aea860303d40728637262a16cc15c83011c960cec9eb8e88860303d407283008edf006c31b82348e1718dc07a870b003618dc15c82348eab4c5413386ef038d1c2e17484df18ba039416283770dde069ca22433b839e073461093f51d89099e788930f1c9e3a348149402820706ec45940f5919e006c455826701ea006c2d68ce3216903d630d86390f161d848be86110e16143426d80f50966470430d86390f2a1c3c0ba833b0c3618e43c986b501a2076407c40f58c3618e43c58761216616b421683690f2a1c3c3c986b50f121bc437c856d216a132c081889d162203440ba80f48e1718dc15c83931bf914b626790b484cf22ac00d861b0c721e24378870b0eaa099c31c87910c6e0ae417485b516a60e1c5238ff30a591d5631b84930b1718dc15c88eb0b162d848568a808e17006c30d86390f161d84859836911561e24378863705721d54385826784ce3e847bf88328e17137c17485b50e151d5600d88ab0c3618e43c5876122fa1e5438787890de21d54133883f1f4205ec86d88328eab137c31b82b905d20f840688aa71f4510c63e3843111591c4e0d188348e172cd42fd86a90896416485e46e78b5e215a370c61b0fe62b52367c94f03d6216234ad2eb0e451a4e2d788468d1b018403e46738b164ec4475462781ba2d84856807107f9162e47590ad14b90e4e0ba83928b0716bc9ee45718c9a3e8a084c109101915b63e38fa10f8915ae18c9442882b1944a1b40938126105222cc61f08b111ce2f784728a7f0244522440181221002138c5f704e1121e29c904689070d6c6b0445f802a29ca166c2cd2399117614b90ea805b197432d802d005e053a208c4c70ea909160198244819f021c067423f847e3ab20d6c25116f1023e047941082bf05640d6400382be000a200c1592785062e119818a87c342b4a0c439382f61f421c8c4cb11950de62da8b3486ab3c8461683a71e39032e24383e300f2032c389432b8cde3c4218ec01b13be42d2138c60317064eaa01ec7ab007a0e1211cc4610a4e19ba11ac4931e2108c618f831d00f9065e33286590c0a3f5c9b3419185c6053a0b2cc9d1b76058626589dc8213131c407409fa42e204a00dc09f003604242da946302c24c74658899506ee03941ce933282c3010404f81091332006c2da9463073e32c4162899506ee1bbc072800d038e058412c84f121860f640b28461064e08e446a4165841600340c8807916c505861bb89950bae4bcc0258afe81cb0ddc987409f8212266400d85b528c64bf49838611008218dc159809f05d2137c24185c502c2242c1938b3f01c9058600d81090b6a0bf404f40e59532059204fc109133218dc02082b3003616d4a3192fd260e0e7c072890b064e3ba404f81610b8617140b282152186082c8548ae722ea32e47578e7f02a20f94043823116be3b9a0b2c5b5134e3afc29f81d51cfd05867748999073e175c6ee8ef104b20984861820b07260fcc03e8cb91d5e054404382351529027e020810913324c1c0728327003616d4a3192fd121618dc1598e4302c201040848999260e0394193801b0b6a518c97e890b0c6e0acc04f85c5038615ac2b88197065615b48fb88e31dd9027e020810913324c1c0728327003616d4a3192fd121618dc1598e43008204244cc930701ca0c9c31b82b3003616d4a3192fd1216175c130809f08be05860e88e7e81cb006c08485b528c64bf4020858301ca42a4a2685470c0609c493c81af02ca0f82072c1090b0609841708651003618442da946309060394032822303e63dac025816507b20f5c1b892a11519) (q (ReplayFast.packedGroup 6 0x48c543801b0e3e2a9c54384db0c1e16cc870856d155227ea543c34106862a1a091cb2704be048a52ec0c51d7a39ac6698d5d040a2d324f8d20b15a91c7e1a386670aad048e091930e8c7b031400d89f08247048c00d8581a482482c38f41238c7a3efc98680c30b022c9c0a3826304b6014c0e28123067e0af428341238b660da4a0381470036183c1a3878f0622048c4f8c86b14e518f67df930d01860da42c08b2706820d0c8249407028e006c30785b30f1e096c09181c510d629cc4f886010a0d1606593814716aa3edc986884e83f7297458841f98c663f140fc8f8303f601ec2c042718aa618f41384aafa5821422555c60f16421542553d20b06720e446004a878b662cd48ba937900012a067bd9101054527ee4fd855094e7203c3ec486b8c2a42743c5873310d529c603e9049013518962fa862493030dec1b988808df726040fc45df8c9e177a250c4df09420cec9a24147828e03d417386370df623be26f80e518b91bee07a899900364c540a380f505ce23bc0cc920b0df523be2d9860f134617e42834147828e23bc4644a6f9d422adc98748ef910e006c0a38ce308ca186c31c86f18f161ccc987836922c514b623a852c828f03940a34617813208920a3c61701ea18dc6b9814704be444c0ca82b7181d1a5621e8a688c2f1bc434a920b262a006c477861725d6300234ac6070de2482c00d863f0d2a1e2a378c0e509b603d437882e50b6e31c42fc85508de31bc49fa93150de218dc8f382b717d11bc698a80f5003618dc15b8a6f21161bc46604a6f81ea18dc15b8a6f109e071c6074a6fa09242f4138834c94bb1fa406548ef918611fc47744cb89961c8a02dc08700b529463348224948b458c4b24a29851a0002513d44122750c3618681fc82c342743c48f770c2a31cc0b0809f212a12ea435c1610b5e4c2c8dc886a943f21d485a43c9933626241c583c8909b16bc4264a1d88da294250ccbe91f6a34324f5c9eb03ba07446024a0f88c227ca504c061029527a631889e8940f1dbc1ea88b88e3f1c7c85a49f595d636aa38fcf390e3d27c6318934d252127b69c190bc8aef17042bb434f86460d3a4f4c32301aa0ab24f2caf709e208824f1c5ff0aa127867128bff039a304233dc5b50cf619f492949cba3ce089a166c5b5059915de31790d10d0215dc0b88d6c8df742d437d8c009033106c20f881893731f7c86646f782f21bda4dac1bb01a236024d8cde11afe039c5f949ab95d62eca4d0c38b18d925de5718fd3139525d603c811c91e306ec06893f088d311a467c424f849e23c23f2c6090fc9258e6438c930011253e8ac8f52929b19e4574494b9f0606cc340494599b61a0a49dc12102d205ac341416195aa32740b0492b9a2a344a195c493065523c692d88f10979218e0bd88628acb14ac2b246fb8c2e186c37d486382ea1ef2413c92b10c605ec413486392561fe20fbc07703ee24ea233c46710c5250616a832d12770b540b48faa9273039c6d241cb80f6072a429cd4f1b4a038470243c18782214c5d449159f7617421aac91506a924de38c85d8922b245461383b31e3124561df83a51851240e90c8b7e8143028417a82f31299028648182f11229000e0508002926b3ad472882051985242603d926a91e7193c71348a1914223cc78c83b71e3d228679089091e4d12e600880171b560f92209c4b911410e8e2098f9b07463cfc1d48f348827104c6fd8f3b07563cc21d1c3b507463d2a48bd3df0439241649c891705e20bcc4824933897a130c33292b2925705dc0ba89aa923f142c292490d81d23652485c54106dd24261d08f1c91e70eac1d28f1a8f1f193c3c744cb8996133c4f448eba1c62862454c50110ee3c3a451cc251bfa039c6ce44b98972139450e48a18972289a43bca2909ca287a439d42d0435217649d818890b7193c755459f9eb2167c75e480f901e2e1242bc12b0049202e6be81cf1bcd0f1e2528c488787385c1d68e10878335d40769116877b062451883bb877a202c1e383bb078230ca1dec80b07860ef41da8c4e878730e41e18f3e90ab383461c80e71b510a4e12582929017202c42a83b70772314a42acc4b077e3d6a429d1691775213e2d985350aa9203e63f81cf10210ec61d8880e9097280c27689ee906b11bc64c482d9aee36041028c7a902f205c2ae855f1e01205e741855b1d1d1f463e88bff0ab63022407cefb231e3082406ce1b18a6039c6d8480b9e823cec1e28c34900320048b08bef03a638f2400ce7b273238a22b9c5731f751fce38e86d28fa31574648427b9dda366c13d8e8a8b3f167c7b0479b84164c6a3bfc20517151dbe5a2909a8eab3d547a2859f1d751c2e36f86bb07421b02378c1351bf919ce33986f1078a0edc60d46f1984a0ee477b46e796861b9a370d0370dc236fc60f43b18762307c1d48c1c87630ec48c646e7984a3c341d68efe8dcb28dc7dd92c88dc345b41d08c1a8dbb01ec83d46b39e023a3c2af8f168553484415446739e1a307c1df8ef48bcf193c26c8c708b2b2c2430c85950bce48ec26588168c4b10947f745958b2a204a2f3c9f1137248ec4f6458b931248ec4cd416182c2202a1c8c3910f951626463863109aa325427a86e5025a10141f185e7002a04722b6c42102660d64260456796ce377c490446b8c2e18542c44431a09a16645e243018a5e) (ReplayFast.packedGroup 6 0x13463e284d11135144e388884889032cec8ae875e861f489c0d541e58b22221c30d816581f6068431d878b0ec245f207dc30f01f616b49758481119903ee07d81650e3e16b446a864d0082235431881e50722505207dc1650e3e010423285ad18e61f2c455804121461e4c35a8615072210842898d21016e0da4594905908c222e40ba804701f5059638f804102ca1f2c46488cd0b5a14b20b2c71f0c6e1c8439f816513251cfe46485ad15b51c8638f804119c616b463941e58c22108455881e48e3f119407a46f1888e36f467084448503484c481419b83360a022b6c4d70ad904ce26b81328c7b19349b845e784de27a22dfcb010c85168e90a8b708b374bf45594599880645ca169d09305a5144e26b85128b2b0244a1f458b86622842188c31113991626136914e82a7054c530424586e209122c0c4d728662c5a29bc3ff21960512265c9af0559119623284ca860b186418244cb8c320c1418744a19f6e4bba235cabd277d119631b825f1ae645bc8668af7056e0a2c4d243c992ae142219bc2b728010c3e09188ce860b2cdc41c42c78e7e1e1215ed3e7223d08d617388f282c30ba42f341478c9e10844904123a62a027e04f82c7028e048c1bb84a08247058431b866f02c2048c00d8637057608d20a3c2c701ca4c3c0a383050c620b1c1bd836902c2027c00d850712be180418782bd08c2141c2d9837b103e16cc98e860106422bac4f4807d164e0c7604c8cf8860b0584163837b06d2027c00d850712be18042f9830f13be0c1415e430f8c1e117c4fa42d79f5247ea163c4710c6e048c15d816100361c7a15ec63f12f20c720b0c09f02c2051c09186370b66174431888c7066e400419090b100fa0c0c15d82bc84e309aca2582d682c3027c26e85b30ba22544881410981c635ba04fc47104e2027c00d863701ca058408484970842135c58b8537165236f419d80c082c3051c091809f02c216cc187427188e2006c31f87950e1e1e4c3ad85ab028e0584318864d013e048c307863701ca0c841e484970b5e09c415d82c70a6e4de4782859b1d6243fc0fe90390a6a4c8a138c8ab04e21ee21e4c161013e16ac0a38123061f183c31b93f7061e0bac3189001118e0ce65738b26861f0c84318831b28a60aec2df41098c0e18fc85a81090f1509c640492fe82c311c446a801b067218e43c9875b0f221dac04f80e5024605841e485f9013e16cc09181470c6e0c3c59a82bb04e10f26091801b067218e43c9875b0f221dac04f80e50b661554187816182c2162a19dc4d708c90c3e04f8369061e048c00d80e50c1e136c25983390c721e443b58721079223442dd923b1f5a0ca2187c1470246006c19c809f01ca141c18786390f221dac19d846a861f17cc307863709b6132c3cc8279061d132e19c86390f221dac19d859518e50cee19d886488d74bac6394465823615b219dc5af247621c2084c4cb02110c3e15d830e858f18c4170831b270a2b1204fc8c9013e051c31b82c7246205962c48164858f119400d86f10c7d027e04f82670672006c091809f0c761e4c3ad88ab11aa058646689c30f95027e238816106720cec170809f0036048c45586390f123ddc44c88cb177e235204fc16106760b8419c801b0246027c89780fd19c618e43c586f915aa22ac44c88d505e20b1c2cc9012813f058419d82e10cd2006c091809f0b021fc44c9846b12c916061b4816106760b843348339003618e43c58733024622ac52289e708d7405448e409f867211ac3f8809f132613442dd933d0fcd11ae1b493650c710cee987801b028e0ce431c878b0c1e05842db878f0c6e0594399895f06d2458c19d8261156e428413589dd089e279a19dc2251bd22ada0b0c01b0b0211c42d98123028e006c307863724161c14262809f02ca18fc3c785890f161e443c482eb13261dc43b58f7704d616ec63385a3251a404c0da83db09c60bb40b084bf0bea512a182c46b1486300209ac07b200d048e98a812301ca04d212ec5ff06763b1a09ac999026a048c0a3825d060a2c9c1a082e70b663a84987895f13f62a7484780a32529097609a814705ce183c2d985071d424c3c4af825d103e18042f98a9d055a4e9c94a430f8bfe17e48a941358246039409a830f04cd04d61879241003629bc6b98134857b16cc283895f103e0af2187d315061e048c2d985071d4214cc507430f82460394593825f164e048c0a3801b0c1e501c48d80c50c7a0c14188830f067e16cc98a930f12be1e3c1b483d1103e21ac0908a728c7b048c48d8b27280e051c30785b3262a141c98785d112be278c2fc86010be644341b483d1103e0ab4152827914d24fbc28e909f0c79246e5939407003616cc28385d11f9e2972477c37d003114de5fc8b1716520d64065412388e218dc09182e711de2c9c12f8147024614dc59391eb0486246c318831105ce16cc98a895f04c6207c9878507153a49dc30092950559246e173891b05ed14de0918637011513ae26e82e70a6d048e98a8b2704be2c9c0a3860f0b66098c091864d062218c484f94570a0e08fc30082bd055a29a40b78976826b482c85a412380362c9c091813509d618dc38fc4971e2113ae2d9860f06820d0c8ba8ad1000219ac26289f10c2a287a09ac12309b62c9c13180510b66501c307871f20d217e4275868b026a155238fc147164e)))) (q (q (ReplayFast.packedGroup 6 0x3fc245942b036d162e57b81b709b2196c025807300e225e43718271028a247492c92e1055906e607f800b15ee0ba40dc84f100624dfc7fc848b036d06e600580ff2052049c57b81b91caa394c6518e510122486c352872f0e2d06e60058af7037217a41588a45044e432c429843b83a2095e69480e11b0d06e600582e914ba002c17480ff0c822bdc24581b70cca13641129409154e09c40a292950dc6214c0b581d11d32361c22a8e9281ff459407f41b7829e052c05293b282bf20fc0bd8713116103fe0058af701fe432c11382b081ff09145b081448017002c07f84f126fe123429386690692057a07fc00b15ee06dc3209029091a42f4028804f143a01cc038800f001a22840e280d910a603fc156860104d62f9c2a986971006161c40240ff80a201c4027800d01b201d485e82b104ae03fa0dbc00b21d23f6c31685e9048a416c857852700ea135448f40df9cae03bc68b400b80160abc0db81b900160abc0db843b01be003c0e3803100662bdc2f4885308e6162c172834927ea0f3c24591510b4e34a46a580091a8a351c2af890a8b4f2da441290ee8b1706dc005843b01be00c415785e908e600cc987830e81ff00c40198011001e2bdc039807100ea02640248349072e199c16f8687145607d434b91c10531037e1578af7009601c404c80df0692091433382e50d0e40a434b858b01fe06aa2c5ca13238211ce68b80e11af510ee1578af700260034025804f00e602641a4866705ca0b7c0d481f5037240a42f483cf0aae0a64187d1c102ee20fa14cce551c66394c6518d7b1ca22a9481f80ce837317a412241b7a0b6432c187807300ea0a62005c00b02bf4594158409d9e5603bc6a7400b85620a9c57b9029061e10ec6a78cc51e4e3c744298023234a0a4434f869b1d3606e40db815f1e5a440400a809d1476002c1a88f208877161c8958b2709e24c3a187c0c5091642f2153c7f70b1605dc4d442999fb618a496c4245848a03840748d4c848b337c0778da284033cac07980ef01d230b46a793b91b4907e60bd8ad6837f006c058ca210c6602c209ec03f00724352058c47101620da431f878b0ec242ca058c13d05d216d405884df0c224dac225413d827a068c41c413d8a7a06ac23286370576393a058ca21024e18dc058865d05d20b8c173813d02820aec29e81ab0c22393c6608dfd0e26020c0bd883f13da4e0c45181f90f4205b44f440b1817a02fc51086110a7a18dc058843b054e06fc15d8201201e169c94d8a211b8611cc39042018c6e14f451080b1087606fc15d8611017e137c5a985a7153206bc55e80bf048a013a0dfc0bd017e184418785c50b86186a058ca2109be14f431b80b1088a17ec0df84651f4606aa0dfc4df088a108c2fd80bf0c220aec43881bf20f102c605e80bf1442184421c8201201e169c816801920a614f421c8a21040218dc18782bb017e403c05e86110ace42f4058829911450c3e18784648403184451080bf017a10e4153853d0c6e17142e1861b04010a9e32887e684030aec2e085c30b8a137c308853d1566005c2c881fd157e01c498882cd0f42170415385fd15323acc7278ec91dde1c4c97b820105e220ca55fc0bf09be184402586a915322af66128e4f03b23b22559c439017a02fc308902d25c2006449081bf227a48dc96a461b88ca06ac30d85910b1e44f40309234954f432c2ec4a61a05a3b1a510c33701e9286e50d81bb12791ec651083d48f5b006c6394769a26a17423adca61074a0efc5ec46e983d62b2c37492da899b118c27484cd0836429c5ab87ad0f621ccc3ad87691a092a1ea0b8394924f249c3804a7382de4c7a4f0cf8f00c526de031871b0d3a2a840d1836e8e2f0e8438b48eba662064a06bc0d711d517a606d80dd001a17a20e9c9b703a629cc0e689e108a62eba539cbeb08a62eb20e9ce2503b2074c73c4a6f9772335c5378bdd01de2eaa537ccd723a22e52533ca7f14e926de4db84531af2360c5d84a619c0e0ecc5eb4a5d8b6a185a4f5c9eb1cda31540e78ea6948b06548f3821a94873a6461581d71e59185e57b861700a128b61208fe4943f2bdc0a749b793c238ea491d02327523f92478c9230ffa26dc47889be931706ec0688cd88fdf342c5ed80e31ae105d63f7817702ea262a50ec39b073201d467546478c5a191a508c91b0731283e3f480c125c250ba4fdd18921bd27c651b8fbb0cfd27a67278cc11d6637340128eee90ff09bc7ea485f90be05ec43f48578112215a438c5f510e10fee74183fb1d150ca6020832893cf258c64183a1105320a46e08829191633da4f1d21124e63f924efd03924220b524eec751029a142a4e6c5b3047d270e319919b262a256401f9396934717ac806854e84bb299c12e499397a63b1a4bcc1c5266201b24bbc60b11b51fc631987f092cb2ce47f68a1c92af002468a82071a5d24763d0929492371fa44e74903a63e3f4406c4677945a19da438c5ff0c064c8a151d2d725aa0a8c797824f24f10dae1b588c890d70dfc3b748499606429a2f2c41b0c46179235ac6310d69202627692388fe34b540518a968fcf09ac2b3473f98ca42fc24c4721a60242fc152471f8bfa17bc4d1471180ee01e42e646b5863647c231dd043068d186e2c887868c2b17c491f4591802e490a19bc6370b22097c19b81e48b2314f4296c1ab08c9) (q (ReplayFast.packedGroup 6 0x24c394859d0f4e058c3b946ab9d16379404b8e751d0e0ed442d86ab1ce1216e04b809500e6303c1088ace90a73794424c83501da349a41fc12b1b8920d602180710f42316a412c3b51d0e01fc207481b95723a22401c7a70fef09e46e243b59d0e01d41cf87f71d120ed41d48e81218a3a0a3fccd270fe63a123fbce8700ea1fdc74683b715723a023fbce871d060eac74647f3824e04ac6e280a523651fb63d08d848fd72fec6f280710f651f9e62d80ed220a349a3d9cc5b01da1e8469347739b8a09e46c24753a34a349a39fcde517f6316c076903b1a4d1c968988f6e8e432a4c548866a8e3718c49a690ce8e2b10a492f801886570aec195471380824612385c62b09291b4e8a384288d732dbc8fd935683db00040f68aed0d511ab60f882208d5708a42ca44599eca1dcc22c46a799823c346128f15003a0fc402d469f857634fa344c7c9017622ea343c85d0775074e0e988008d0b0624462435386a62be49a980588cbb17fc30080b48c9716d49ed461b8c1225da2d3c64d14cd162e4ab892a8a83003c53542458a8209121fed1ab07f915062a083b307562f6a2a0ce0f078a2f621eeca39095906d624d8500809b2f044214045892e4db424940078022005c02680070b4e07b43278011002a005c7d9929b0e15001e008804d0d52162c008804d0ca2005c2d386a7000e06d42a040078022013400b858b0b4e1a9c32785f90be219343289087214a1aac369804507ba1ab47d98007122615f42af825f03d6219a2d3c659217243b40e141b58bf217c40da81d50afa1fcc35c458b8022013412a4541920206ec4b0404d8c9a194402680752036216a0f9c1f305ed132e805824d8a6218ac860901700f609341ca924a85870bd416144738b660b84377862d103e09c221dc6330c1e19440b9826b14f50f0e0d393e0871b20d49b6866e86df069c0d280188533470c09b4257856218b415d424587862f82115c6e7118908062f9860109963a920dccc191cfe075c77740ff8b661744886840524c245c206fc7eb105e1ecc3fc40b99092464c45b402b8b664944015409d83762212015c3e3264e1014342400b8056094407f800b275a0aea015c02b045603fc05c90cb09e2091414881b901be074404e40b98056080476880ef0f4634d2015caf7205202e41cf83cf005613c40808ecf196a3b2c7698ecd1cee02441f7855f13c2018c0bb925d0e3500ae05c83cf205203fc1158af70056396c72a8ca31c72394c72890cb08e6345c8d282910d3e388c832855f00c502e69fa90bd00a2013c69a8071001a038406c8d90805703fc115802b1e4e3b3c8658d4b01c2368414881d11d2900ae1e7839f205203fc1158af7012200ac020825680573c747908ed3198a00ac1a890cb1a9e214c09891a505220db434d8e9b01721a2212bc00b11a508ae07f800b056d080676880e91b2103fe57b8cb9010603fc8148ee91dc608048948d37234a1a94397822b00a2013c0388a7884570f3c38b8ee484033ba48148ee3217a00bc1cf83cf00963bbc772807307de0d4438b872d20ca1c541c691c50ab236e480f8e428017002c10080ff81fe3bac07787a31a6d0806005822b1dd22bdc1008099208232e472190291dc62a8434f871504ae42f41e78eef1dca0d448e24257801644a459985e88457002c57b8cb90402390c028804b006600bc7718d3701de3bac1e78ee91dde3b941a893ba8403002c278803102024dfc025839f20d6192c37e8ee91d7e39fc1158eec81ff2434775400b801603fc10090290e4d0806393937f020218ac1e7857d0a72359207fc0ff040240a421d825705324fd485e804f001a186c72a8e391ca211cc1db82912202388c72c822b8456165214cc2570876002c07f82012052156457b83cf09160dbc017905b219603143d19259276601cc00988810e7e197414c436f86de39546518e511ca6345c0318aad23490dbe2a0868705220744748425788760abc00580ff040240a498c85590c1a2bdc2c5873d079e122c895836f03a219748658099028a012c13c800d0022169c0168257029e0a1c33284d90ba210ac4bd436f9caa328c728836f1ca519760ed8ecb03b63b3c65a89b71d99162e005820120524c648de88a1118110ee00580ff0bd2162c239865d0e7a01440278073001e070c21d465d856208042f4858b08e603fc814800b26321974392843a8d0f367c0708d448cbb089c1a482e5061d162e10085e9001603fc81493190c56156457b8b6b217a00bc82d90cb079e122c039810d0d0e15f429c8ddf014a417410d82990b1619749ff83488d0f421c315860d224602a49d9465d90be186e2a081db1d95162e81f89351d723adc4858cae84031c9c00541b99d2e03bc69440ff8016156457b8cc51cb603fc7698207039a3a6c10081b91e420f3c8de42019e56080407482911b4906e657b8cc520523c9c3f68f1c81ff2bdc662800b219602644298d4f00a2012c07781310e7a0034795910109163c9c79682790a2a05143a9881a8017002c07f93f5134e42f4a158a1e81ff03fc81486410016183457b848d079e122c30d81b7037219942ab84f10062089c2c582b08c37199c2d3804b013217622d3c2e705d2199c57b8031005e155c0a2827902be11ca0dcc1b90356002c57b85a7219602640a2804b04f2003c23988531f1a10ea2d3caf70016) (ReplayFast.packedGroup 6 0x23ea114c11309b212cc56485ef1c564e345048230843f1f7c4a2420da32a2572101cce70abe33620fac3b7173d05fe05d888882fb01e403a8f9c82f301e403a807b1695058e84681b682bb05e4887863f05da47543c94157863609ac4834155837600820a9c5310a9e2ae46e34141964e13c42d9917126660d8c3d8413b8bfe152c2254131a6fe185a095d097182a371c01f8a30820b18ac39a40d38be61cd2066cc2d12723812064c2f10651028e29785bb014502a68b5862b262a132c7ed85b3262a466c298837b07962bd42be40a38b5e07ac13482c28127269460380930146315c0ec8e6e8147077c0ed8bf481273b8460b81dd1c81022647d890f0111023e9ce86b2811336e4777408582d6197400c407f85a24c02037d4650a01018e10f83872119017601f83d7070101661f783a10045015e59387190a0d00860108de480ab031406080a9088900d686784928047021ca0580588043008c0108bfb006a3614070905b1a4d00d613c802117f6008c01a8d2701de3a2452d90291d023714693812922023a2c02a839f079e3a1c1fd80910a2a023c57b8ca680ab008c028403580422fec011905a8043010c0768c5b1a4e028c0498e8b00ae008406d80d904f21fc403c8dc512fa4ebc7408e85094a0fdc743402180ae010c0798e89012603b46938c5b0146022474180631b8a01bc01080c5085a1104740908506a2030401a8ca702560db2010c16d2716049c03c8dc51d16028c04493cd1d02008406d82771b262b8402a925924ea329c1a983e91d090156010812702da39fc03c80771b8a3a2c0ac8089087e0154653814b06a60ba402e80cd1d090156093816d1cfe01dc0ac80890086050402e80550086063c607820d256901be02187b280c7010c13c8c5a80af010c0798e8901263a2c0768d2718b6028c0448b13162a180c2fb860100c6329c00e806f04ee0a5c135826d1cfe4f34740807f07f625cc3fb8e8b02b202240958e7f003a3a2c02e81f5049207fc7478057047641b203fc0a316262c5413c8dc502560d4c742835f275e1e1c2bc8e2104920094738406f808603b469390ad18b5018e021809301da349c62d8089010a42b40b38dc502da39fc03b80351d160564051827704d609b4060812700aa01767389121058204ec160810502ba1afc277405583ea08341088c0e804701c402a85f71bca008c653809517f6018c09380ed0e7e349c01a8a0e8047008c7458de51d0e145402e40639bca018c6538e8700463a2c1f88055076a01fc28a806f1cfe11746c2808f1d02008c745807508aa114440d8e82811f4d6490d406f80463a2c743805500e201bc20083331cea0264042cc5b015a0362037c0231d163a1c1da82c680c73a1c0118e8b07e2015403f80971cea3794031845d1cfe0ccc116840110061b22031c09518b5008e3f580631bca01540388095194e008c09581311b8a349c5f3802f21cd008e0118e811d0e025465380991cea018c02a8de501a60ed490d869b0d4a05fc3978b191d1e01bc22e82cf060636149f58dc480df026473a806300aa379430085f700e22c4c58a8e7f06960ccc98f8a811b0a03443ee406380463a0402a8de501a60ed4743807f024e018c6e287eb0132025473a8ca7004e486c35086a50d9a1cbc58c8e8f07ba39fc1a58333045a05f44c487970a2e0fbc74483cf1d05018e3f5812700463a046f283b51d0e01fc04c80951cea329c90d80630d461a94347872f16323a3c1ee8e7f066601ba011c0551bca034c743807f10a62fec04c8095006639d465380851d1247e474183ef0192054c0aa8d27028a008c03180570d36023c2ce8e7f045e12b4747415587a242f20a9cde510a62fec0198095194e021474480c907a247e404c80550c0217dc1da81531d1a15f4402912d102d054e73a8de51cfe0d2c87d40c9824e04ac0988dc51a4e110406440d382ae055473f845d1b0902166f280550c0217dc0388b13162a03a498f8d8480c7015430085f70c0601cc58981ff04060b4c73840559bca018c5fd805501e63a22031c0551d1202141da8e8700fe01c404a8ca71bca145c0318e8101a6049c098812b1a4e37143f98a831d0a126c1f68513234d034e04a8ca71d0e018c74080551d12379428b83b500fe486c352872f082d018e03189851d05018e7438de5012a329c02a8e8900e214fc395869d234a349c22987ec80ab0214743807f00aa3a0c1f780d3194e1fac6f281631d02009c1148e7f1d1a1c5c396872b20ca128c34e806302a6205c24d83028453379404c8e75076a3a1c03f822d02ae2a520b1c7eb07a20ed445c415380fe01c48d2805907ea1fe2069c085012a024e6f287e717f5015602a8ca7012a025c4e44055810a47e41da8e8700fe015473a80991bca2fec04987a51d1e034c9d793a51d09034e7408e871d1a02141da807f00e22c4c58a8a8d0ade12d474283ed081e143437e8fa920d619f424d84b700360a946e29115125e054c0698d8481273794395869d106a1d4a02ac08500aa2c54589807504a2024c1e7809a812728dc5ba856f0bad02167438e8b010a14546f240859d161aac6538de51d0e01761da859501263a1c1f8884917f6026473a822d045239fc73888250e561a7403f8073010a38840c78acf049207fc168883f00b9024e74780931cea02643f540939d0e0fc41da807f045e))) (q (ReplayFast.packedGroup 6 0x440a060c5b30a9e14d42f986010bfe466c30782e50966085440f80f51552174c12782ac80bb048c30785b3003a1e3c02e8081842a2c9a02ec123007e18dc00e84d50b6606a455d818d0ba22c9c291920908fa3e7488084f31fa64bcc07a82bb0545016e904801c80730c1c18b80f4803b007402e85b3018205643bc80390a0e024404083890212158c02d4109a0ce18ac106914d15da000202dc5b3018200e40ac801d261a207c14a860f0ef202440b6829d0102016c02e810904060b041d989be8407157c1018cff01ce2e6214ac60f003a03040ac87790b6600e404882bf02db3efc06c829502da000215fc08100b60174493808105860e2c00e80c102b216cc01c8091041a4c3428382bf16d10b0e00e80c102b216cc01c8091261a141c34482bf89ba2c8c0d4429d8b6600e404881590182016c00e860f04aa04248e783c1052b3efc06d8b330c5a0a52144c28901b50a6e06d8a6e810316cc01c809102b2030402d801d0102095410689150212384462180ed1ab108362d9860f20ce1c9c315848912b229ec143812a810316cc01c80910182141c0ac8779003a183c04090670e4e18ac2448959161e04ac7df8aed050e00042b3408180ba1494060801d0b66245402d86c1021202048e7820d161e00e430786410c0a0a7438f829a853b017415f420d80b637d40768c1c8213056400e805d018e4922040c05b018216cc00e891502b2473c5d0930d0b66207c0eb8d2a807305643bc80c100b6007402e860f0bf218042f985330a6a14c42a58fc30bd629ec322922f1f7e00e408480d904f240bc06d80772356450c86782910e2208346418755053600245d08d1b19ea351c698808100490a6e344858d16d10836106829b0d120e2c5b4429b80122ea46878d2319f6353c42b8d32841b16cc106855f16d20a6c14e8b96841b20441068b69100a0ecc5cc420d8ab61f4469683b30d1104260ac80c11f860074299922f0a6217ac2a5853500b601741e08109041a0a6c160cba708aa2e4214ec1d1103e2e6214dc5b303ba075c40f8d10841b2e846778d088213016c298801d0bd60834084829797b208ce0708bb4821303b4084420d803a016c06081590a963f0c299922f0782083407680e303ba359a106c5b3003a016c06085350a6205647e18533245e0f04106855f0ab608cc070881f17a108ce5de9273175d08360608fc30a6201748588b6882b300742d9919b122a016c0a9c76f1171030602e801d053902469bd855080b7007402e85b3126e15449878533006648041c0401d80ba2c9c292801d09e240a4987401d80ba2c9c2d985d1018242c428693830a4a123400e85230cd2196c307809100b6308c0ee81d71d52393401092b501b202b4057897b2069016e02e9383216216cc292848d01822c9c1cf85d10486016c0488153018a46545ce415380ba0e7c59385b30ba2090c0608525091a016c42581d71cfa08fc0104091984a37f407680c51a85016e091801b0f3613c47868eb31bfa3c54048878507e20564394859d20de08cc0108eef11460a6c80b401d83fe098400e81230036292c27886a6803b03140ff91951a8234f41f882c5001a0194025820d173a007402d40c180ba149424680c113320aea060c05d0a461314292848d21622c9c9c1839f0181037e0e88b8a8187329465581cf171d030606282b70576427c1a080c111a6048c00d879b1a1e357c6ad8d331a9e08cc2ca40c1969a46543fd85af0f5902a61358a2680bb01742d980a905a613e495640a98152017497884e30b66183c038807902d605c40b784fb219a00041c38b2704a217448819315233648ac0d38a4b04160b64061866b166a18cc28e80c114da162436283d6818703d4159890f190a037a060c6d501860ef414b40a980ba16cc05484f909f64ab2054c05d25e216cc169807902e200040548711256102a62d9860f262a466c393862b0e7a419c0a981a712b212241438a7a80bb16cc02e80a920fa0b3a054c05d0b6602a416092b10b9213ec87485d921e212342448b0f139a183c28e93e30cfa18a432680c10e6a1b8c1758145018e1e84100854e8583277416987110ba50306054805d0b664ac431485c90e6a17644e6945281530b0c469405da5620b042d9904f0e224c542ec84f10586102c160904f02d61c449788005149200042758069015216cc2ec9315233605bc30780c10a3a4d0c55d900b20962a3402e40c1a62a16cc3078a6918c225fa054c5b30bb24c548cd803f0c1e136c59893f5132a29a41ca80a9157603043738947100d0b0e163851d098a006c2d98adf0bb2102c1618a5313ba026473e8cf90d0e2194a0a42c38b660b1c2ec8adf0816048c0c7851d09b6006c16184e30582098c7e98a4902d64fa43d492dd1bae25c2163c2c325e216cc16382c105a601e40b5817102de00042d9860f21c2048c0c7801b09c6440c2ec85270a62466c534846123f200fc80881a9031a51249ea896b12210b4e0028f9c858316cc16085d8858f16cc091863701ea0b4c73e84fb0642174480f867d058d0b4e2d982cf93ba1762163cabb158d0b0e2dc92b0858313e427d8fd2856b16ec47f42a58d22231214ec525280a148a14bc689056a1a7a136c30922a909a600986c6811f0acc047423b902e4b8a0c7c18f256d08c697b88f8845f013457e422d853a01b2047c021011e) (q (ReplayFast.packedGroup 6 0x3f6c31580df08aa027206fc03f09be3f6c315800507ae10541c7409d9ff600fc02a8fdb0be618ac28382e709be0f8451781c71c3e03ac04e88c280ab00fc26f82e700aa47b4222854d0c2a3f6a02ac03f03563f6c2f88fa2807f00fc06f8af726fe00c427885bf1ff21e0c02a9111088d037e06f803f1fb617c40e58ffb13322aec14d41cb8a821e0c221877b0a9a49a201fc03f01bf43a406f85811ff60a4c224877d03950a4e7fd90ad01be160487481cb800a3fec46688e308da36bc06887c302ee386201fd0e9000a037c2c08ffb039600fc14988cd11c611b475143ed903a13a41f642938e4e479a01fc1cb01be00fc23784511f2a3fec3068fdb222218ac14981c70a8215141a4403f9ff61df48568545007d11be0e58801000a077623688cc839743a40de8727082d037e00281cb09ae037a0e5d1ed00ca11142b6800501bf3e7c7ed4065a42636f49328446800b1e0400284db01be00748f686f0800b1e0406f8f951ff60314002908116c2036c06e85e909ea004c00680151f7e01dc03880790cd2070c0328395069200744dc90c9101e1a448e0868908f9001639380df1ff600148de81cb018a23c40ee8fe102fd0c2e0628b6903ba230a002c0c501be3fec0028b69118611bc67280d111210776023846f17490016062800515ee29ba002c0c501be00148248a6e800b037c0ee80050a4d0776062937f14dd00160628a6f09aa19a433280c501be3fec028804f27ea04c42928073001e0d2400281c906163f1c0ee898b0b16211a06fd0e901bd07760bf8b69037603446c78d8b1b1231ec5058d8c81bf149c06f84d50e7a149400281bd0096004451d83d281bf149439e84688187030c06f8b8903ae327a06fc1dd01bd13de5db8fe1284620da27accdb0a4113be3be80ad0c0913ae0ca91e70439134e2c38b6888a31c0437f84510b41132e306864d0c52299a25ac0c515ee06da256caf7215e04e40a544a381b626e4006862687ef2b8c7f241b383664dbc11343518356339468f80d1176d03ce1fb81aa81d703ac60180e9175d03ae1a880eb01e635a20f1c58703c511f65cb8d1f01e633f2235c009035611ac68f8d1d1a32282c68d446ba3822edc0dd8c1288bb3d9c8f0902324a905fe0bf87c288af15340d54455831240341dd4453a046272a226c1ab1576115c5bd4225844a11ac10d441780e601d413192d8871f3f6c2f88b2305ce185431485f51ff60cbc20b8011071e012c67c4417a75e0b9c1ce8a3b00f22d6c52f8125001a02947944345868a0552207d1e516f5072e1cc839b002e072a200c00d00220fee1f190b6868b408c8f3834487ef2bdc018858e87eb246c1ca4007800e44f216bc63105c22b3418d8ac5252605ac16b868087e3007433743ed89ca2082121c2431459076e1f683f11bc6076c6f543f183a207346f843ed9bb637640ea8de0839f0fb40e881cf18190fb673981dd17ed03e643180f90f6d0f7641680e717ee1dfc5f143bd84b217242e943b588da14621c4c01b22f90db6025939520350d8e96f83e286bf117c175405580aa113214ec531053904263ad810881a7034c2a74289a4124e02056c0ad05110d4e29c9448832f199c0cb43518086202a1a5c4fb0cf50ca630789f4860718cc2cd42cd8c62514a0a3c611028d016617482cc804f009c02c42e5864e0b4e327800712b50b3e3058ad6858f446c37542c39b660b0610585d8857f28944a142b9a0462f4460180ef01d22e6487e8bae855310f41bf42a3858a179c19c429d8c5625642a942958b66134c0454281863609ac5928aa31599093e17082590d5909366ad83b91aa908ae3168642841b1c9c2d9919b1b8e0f2c1ab824d1829080e7168e4f16164ea44d785d6830b0aec154416da32a079487741099c2238341d38be08183122c469405d8c520c6c135805d1fca467c156405da5020c6c13591ad015e1c6a02dc2e10f9900fe3ef8348803b183c2d9801d0f1e135402e8b270a4e482408493150a62466c91583cb007e17d40c2857c807f007426a805d1eea183c904810923360dcc02d9383262a031459384f1007e14c429184f308fa030432793ef12423f4c5b082b912fd0176060801d09aa16cc0ac84bb09ea00742d981590182135402d860f00ba00540088995216e42ec259900a80bb007426a85b302b2030425d84f3072a05b427b805d0c9e43d42ec910316564c548cd803f041a0adc11540c18b664944060416d82da0424307801d0b6648ac3c7416d8b6600740ac864f02124c549a18b648213007426a85b30212148a02dc60f0b6600743c7816105ce016c0b68203138625a2101c20302da016c00e860f0b661e3c17381610c9e1744593858916ca1c0a101c16d00b616cc00e864f08be183c3c782e702c2259c2fa85ff0c06056494b850722e22c9c00f8ac30ea22b1a0b6c01d0b66135429184f308fa149c307896700b61e3c173832700ba174487a85d922062cac8cd872523f2453431582b3121e06e20acc421161d017600e92090c1e16cc00e878f00ba0b9c07a864f08be048c31b84d501164e0c5938b7b1496148c0be8145220612dc2c48b648183007426a93270a45017600e84d50c1e16cc3c7812300ba153c3cc8ab1018205648708abb0502148a0acc123003a135430785b30f1e01742a787991562030429985ff23364afc25d810989e6) (ReplayFast.packedGroup 6 0x4ea034c62f003e18c407a85f326da00742d989950aa21da4034862f0c5223ec31882b323be08ec010867901970afc13640698be64db431785b3132a1da42a880910a9e18a400f863101ea23ec8ba802b0032063415992bf129a08ea015c33b06bd007e2d9863d00d20ddc1ba801f0bea17dc2f98551031e4d4402b80cb09ae45d4099802b15762dfa065c5b3003e17cc317801d0c7a01a43e783770c52184c22f88c5008a115200fc069003e16cc31e83750c1e032c26b9175026638ac870802b16fe045c36c40cb8b66032c18a856915c61742065c06906ee00742d9801f06ea0df4326860f0d021a0c2e385030bb205bc9fc84510a0e14d40428443088229a42de401f86ee16cc326860f0bfe180c8888159084a120c2a8801f0622015c3be82b712fd00ae2d9929d067e00aa034c5b30c7a183c03484d708422c4487086d72362032a01dc03b08a101a61a985c700d20c547e98b2680d3466c034814101c901a600e81c12336067c2d9863d08da1a0c7d4806906a6171c281816f23fa11ac49d864d0c1e3eec237930f1576402c2a7876f0bfe1e1c1e087fd104626fa237c5b30daa155a236c5b30c7a00741a9919b0be6184c314936d1f761f3c22f88c504ce0074022869088d74d442fb903088bf11c463744518c9a3e221a9d1710be619fc3408315003a16cc7d48f9c86270d044bf41c180ee01ec18985c920bd051e29881c126da39f429881c1024618cc020801d0b66466c4668471132a02444ac814702024aac28082551ebe3c5414386b084cf4dfc8248554838339f400e819905a21e3430381c10b561d3a0e0c04105a200740cc8267119a1e2c3998353233614c404881c10c1e18cc3c48f7721322d1c17685b901fe3ebc2438579000228c463e83cb2286167a226c2bb015d0d4e96e88e122c60da484b42c785a21e2c13ec6070e45038e0d580fa815f14c48b8837306f64b84319860f0a62038c1a9931514da1aa45b2854d04fa02bc7eb897e81c7038c319860f0a6201041e58649262a29b4354837306f64b845b286cb003e00841bb922d06de06841cf853d0ab209dc901801d0b2e06643b686d11086075416340e38a62141c29880e30a6211341e59170889b466c1bb8f110c920fc2071c353093245c40808c250a9a16245a985310c1e18cc5b2908f16a602bc7eb8d9d01c6350a15cc1a105721e2c16844498cce154498a8535103d111e27c86b885270074170918b05260b5a222d1df09d510ce16f934305a90dae1b588b8882f26444d089b287ef48841fb43fb862a43321ddc16902d6433a167c8c70561096631490d30b8249fa0fed42d266207f2124c0051701087e244800481e7087c45e80f3003a09242f9862922e24db49a78a1524061d641b48a9f1409092607988e9003a190c0cc88af119a482c46b817b059d03ce00e80f30b660eec9eb869911f60acc0aa893c833b1bbc2d9819d049209642e943bb8dde16cc98e881f0545087e45e83bb0b664c74750922107f600740798227139a0f7c37d88e90c5245ac10f889d11ce222c41e81eb13690fee1fd85bf13dd0fee00e85b30c1e1934270917b11d241ac53489a687bf16cc00e860f21c20bdc27090310be64db21ecc42b0c1e23ac59e43bb8b664c747508432840b325c12b8c3e835b32b40d682051c6d0e4e93e80c4871f46f4786911319823bfc85e90491a863bdc7a7802686e313f427f8fd28613402c55d83fa857f286c27282be84db3c542af8efc82170b9c184810b04da05240a5901d27d10db6310909086a30aec0d9c0c5104e06ca1a4c877168223ea0e7c5b30342141c29a8557163a207c95b81cf07a228aa186c08b0fb10c2e143933485a3010452642b98ec20e2214dc01d09c10a4e56684b125250a0e00e88cc844b117c141420f8b6e425a101c96d1336204c8b38a0083e7201c492898f13b632dc4ea41df928e20520eec94f0fdd074e15988fb02aa24ba0e5c665122e199418690d4835f4b0c0d74177919a0e4c0bb87c683674654681419f838a407c42740f38a6215da075c5c10bad037e87781a316990156828834c807f2a24545866a800b1c9c02a90e9000a01449fa934a800b03ac06f90e900aa2bdc0798d73000a00fc0ee8ffb0bd2105c82d8351033e199433381b30b0e053c5b441b3833e199c332805501d643a420b8ffb000a00fc0ee8af701e635cc2f4905b06a2053c877419f80aa43a420b804b002227ca075c0550b6643a407540df800a07747fd80550bd2037c0688db081d72c7420b891881bf0154079800503ba015457b8ffb1ae62edc7354055807e01542d98fdb163a17cc048917101be4c344cc81a881bf3fec7ca800500aa16cc58e8fdb03ba0274537844d04be433440689ff03aa077c15c409d81b626e455d4055807e01541ef8fe71ff60a6a02ac03f1ff60f6402a8b61215a036c25189b90776004c0068015061601ac34481c7073211aa02ac3d91ff618347ed83bb133217d44608885118606ac27b85870376080a01fc72700aa00fc04e913726c602fc3b28ffb08a6451c00281f300aa00fc04e913726c602fc17387651ff6114c8a385fb26e2108c2fa84df07c212b40d9820f0426074c1a48a750449027602a803f09be0b9c7ca8ffb1fb644442fb85f30c5618544468dbd013a2bdc82490cb06e2089c9df845320f20db4168819e813b))))) (q (q (q (ReplayFast.packedGroup 6 0xdf4247866f1d46062427489da830b23ec1cc82e1273e4f84156887705662cb40f940cd8c02023c89d85f304da007408782c504ba4b3c045408f84da266400e808f1212061420a82b5001a033215ac01d030a14c417086010b6e2bac0878fab0582176411f8fb5033d061609b826d1332023c48482b500ea183c259807b0a6217cc30085ff05c2194437785b700da0b2415d8185152e49340068fab00960b045f442c98be600747ed82cb25a210f498781a705910b2e00e85bf09c10b2603a804b0be63f6c30785310bfe01ec036801d133214cc2db92d10ed210f43b782bf917e05d45ef42b585c2180429885f30bfe1bbc4cc801d0b6e45d4261811b04f20b149688184854b21dc4ce833514061c1c7bb8676811f180429885f30ca2183c981808e85372bcc0388319007231641a4408f8a6209b4170860115e617cc4cc85b70ba6098411f831700721cd4047429382d63e72136c5b720fa16dc14983bd0dde070c120c99900c908ee455815d0f9500ae8ef802a840723ec10188fe8193032444c42038c3a23343eb88b5114a0ad443440c98406235445585bb019101a63188068844b1b544bf420989fe4a420efc199103210bc39887371eee1e4c16882c9105d074e30784e10965073e42085af0c6e1abc00e88cd0332133c3ea801f0529062e26c82e90449060e2b8801e82a305e441540d38b66034a081ccc51952075c5c640cd858a4b4404540c385c2194414d93e4817b00742484083a0d600944cc82b0804b017473e8183004a019634c802a806b040c441402583be0da403285b313a2060c73e805d003e0074326860f066202f4314906b1fb6132c7c2931d0f561184750837b24424df401a8b2700ce0fdc271837114d2054411d86fb1196074c2708127003a066446480c31c3e020c2838529003a10748dc87310e8a1cec25488cd0412062c06689b1004a073a104d3391259062e8dc87310e7610742f293390c46178422d855f01ce0f745fe818b17ed02f605e820884770f7c08c9082841308242d9931d1cfa019467c4209803e082400e866f091e08ec00d88c48477077c0328183003e08ea104ce7d00ba007c00e839f1f0a19bc24782b704123c4211dd0090bb5082600d858d11f507ae98e807d15c6174c120868083bf16cc2a785f31cfa155c8058a75140e01962d981df0a9e17cc03241df80663ed459341d38c9a2aec1ec40658c9a183c2ab854f0bfe2e4a02ec5b300ca060c4e881eb03be2c9c04c805d157600740c188cd03a601948b588aa80bb007400f806525a2183c73e86310c9a16cc4e88a6707aa0dec1b489ab003a007c0cc806522d643a4318895f0c1e19340c9841908c201747ff8b1b0e6622ac28d92fe83d70c8c2f3871a80cb02f403241df864201f44a994570299014e36a80530aa5019631885b30306274403280698646263494840658b664c74190806516561762032c5b303be07ac00f806520161ffc0ef81eb00ca18c400e89c313e2007c33781990a961c1415240658b66174400e81df0c624c7400f866f0332155c283812306d244349018065269e2c6c03441eb8b664c74190856900f9077e0c181df0b66162498e89c683bf16cc2e88e7d0b664c74593831d14a5060e2d991311cfa207a05ec01d003e124a02ec5b31cfa060c02e8b2704a202f20c1d13113c502f600e801f261645ac0ef88d90332060c32b870f0dda02f410493130d9d077e00f801d11b206642ee8653245a20ec8b590e92562456c23085b904a64c4c386870909c61dc494985a503d6226a0c1c01f003a23640cc85b303424c54034916b21d2155c4af9029103e2c9c128818322b6074e0bd8e1e8307195c38780bd1f0e22b205ed31310b101a691687230f160b4446f4065803e0074247866f00ca006c9af4065803a16cc01d801f091e2c3c73e89f100ca1a042e48069164d019601d848f00ca01cc03485d303022d6c1a8406996561a12032cb730bb100ee3a885d8803f007c593402b81ea074a00fc0690b66265400f92fd06ee039453a9332803f16cc4ca931d07c600ec00e802b003e135c21084c115d2125c032401f8056007c2d9801d0ba2170401d87cf017a125c343809924e102f643286af138100ae2d98069132a193401580bf017a2bac28391770a9d00ae2d9813b0056051209dca4b012e2a742ab402b803a00ec2d9931d132a0f8c09d801f03060bf4813862512fe4fe495e401f803e16cc4ca8069263a0f8c0ef84d7084245d42608b1100560bac165837d248a0ca20efc5b3263a00ec4ca83950276501c11d89c10b662654034931d280e08ec2e890f503be1b9c49d871900ae2cac2ab85351f9e0b74477423b8246006c38c86e71dfe3c346a18cc11f4e0fbc011cf4f004508ce38c93f90aad04ee00f82bb007701a400f85b3003a1934307864320fa4a6483589950076137c09d85070aae17fc29a837d25621c542e38b27135e4fd43a88503033f26f4466414183ba0f0412283c5075608cc5d0413b89be462c034860f02760df488884508277137c2d9854f0a6a04ec8c385d8807701a47ed85b320fa190c00f801d0c9a00ec50b9175087a153c2ab8535103e17649bf907d0dca05343a885030ede232c0ba8bdf09ca26ea01dc01f0b6641f4835864d0c1e0bac01d9111164e26bc02e8698807701a433485b30c1e153c2ab85ff0076) (ReplayFast.packedGroup 6 0xb9450b40ab8e6a0b2c30a40a7811e02142db8add0aa200741b292d105964ac450b8a6503d9023e04285b70aa22b744cc8995222245d40478615142e3f6c32285fd242a0f9c22082b106de28a405a408f95ba10f47ed8999238d021601985b70aa2024456e86ef06ca02144ca85bf20f24f4426f80c70a0a50742d080e10d1502162db8551003a266456e83650eea0a0c3778085056241ac8338f95267e140440f83cb00424ac459382170e222474044cce903ae2f52042c01d0b6e154456e83650c1e18b49688373058a2f0c59383e7042e07b43028fd701660512041d40f2561006629986ef0b6e0dbc00c813d0aad01a6019889880cb00744cc80f5119a006c31b80650c6211c411d406580a600744cc8033005623340a382d10f2a1c3c064405380a600ac02285b70c624a44191806503d5014e0198999003a014c101406584c22c9a029c02b008a26642db82bb0c66051c8699315233600740578959011604043548303036500ae37785b700561c9485c85d6805701a40d3899900660acc07a80450dde00742db860f00560c9c4878eed10ee062c214806501060dbc029894901fe130c08b833880a714c44cc82b3010a014c0dc408585663bbc010826103aa3afa041c99503650196193890f167e022431a8c5f00c900ae4cc804521a600ac0344081926649442614069933200cc15980f5008a1bbc00e9315249e23ec0e385ff0be614cc01080650d0621f453a81691266032a032c02111f60c9c48780891dde503c2ae8ef0808b00cc377806900f2019403f8045003a16dc280864f0106477404081a72206183c298862b1b55020e032806900f226642db808301ea051c8814083803a01942808069133200cc377807702e201c402285b70c1e020c298919b262a02446d58633121e0acc0e181b90daa0f4463188cc8107019403485b7144501a6032801d0b6e05f428440659cfa00cc0ce807f0b6e0194034821d263a2b9a034c5b7268e0194019819d00fe266400e85b7044201a404181790a05020e03f918b0c9a01144cc860f095e18143188629005501a62db8033033a01fc110826100ca17cc0f540658dde16dc40f8045133201a4032408182de01c437785b7249e155c86a8533027a2adc0a1808480ff16dc040924f0be600744cc931500fe112402289a704c207ac0349315048101fe881807902f22aba022c5b70c0215440228215134d01160478e7d0b6e17dc2e881810dde18041de81c50066066c048855113320074307807f13ca02ac02292e11502265496882ba808b180400e82b104ea020c053804501e102ae37785b7077a39f40e2931d13320a8c34c82c50566029c4bf408f8b6e18040488add1332007430786fd037a01fc04782b105762f0c970899525a1023e30085f70c8a007402285bc80ff18042fb85fd14e500e657985d6806709b40198039011e180413982c500fd023e17086ef003a0f24203840b20ee277a01cc01d05c209b40198039011e47642bd840b0791023e019801d04da1bf42db910300f23e7201cc2e1003a16dc20383c90bee180413982c515ba25644d1403384da0b844cc801d0b6e00cc2a88add007201fc04789590bee18ac31980ab06ae0e54822807b0bae082c4a040ab8566008407a857b0b86151c05581d51d863b046f683ab13a902ae1c789c8811f00cc01c807f0b6e15441708999003a268c05580f50186023c4ca80cd05820b542fb8734819b0acc247866f272223ea061c999015609b44848987256102ae01c803315ba16dc1368651003a183c13580c3015626541ad87ab250228fc147848f04ce16f2055c26b0b6e02442a882e10ca2183c1b780cd05b602cc05580a52352089413092f316ba0882066c5b705821542061c26b0b6e00cc161855080ff0b84377807f038e09ac4ef407f8b6e024456e82e10dde01fc5b6819505aa4bbc1ab810c80ff16dc0488add0dde10ea01cc5b70066024456e855105c219443778373007201fc79192ef058a4a84059903916ca065203fd21120322bb40574039806616dc04881370dde01fc4a48039030e0ce201cc039006600749b681d2807300cc56e807f015204dc9028038815325243158727157215f201cc5b705c22b741b98091133209b495082c5021e3eac0f886ef1302252400e80a900e20c6401c82b3071a011445440a993321134196407f80662b741b985b701221544170807f058a4a8408782c11f5501fe0198add06e64db42db8091026e09b417086ef13320074054807f12122cbc1ce8ab7049e0cb40c392a101860a6a03fc03326da16dc04881370dde0b1406680c300fd033608d87da80ff09b401980a906320b1413585b70aa20b8432889990c1e01fc30280b313f62c9a03fc5b7006615449b6801d133209b446483f109c209ac1768add06d204dc17086510dde183c14f807f019a09442a38a99054a103400d83cb079a2032066d34b0f3d01fe147861300fe082c10885d70b72077c4718cbe81532b741b9808f8b6e02442a882e125de082c59340338b6e18040478db3058217cc299808f019a194430785310bfe18046d981f1006601b4054913b058a046c07280c311a500ce13686010a62023c0668283133217cc29986510c1e17fc6d981f100da02a401984730e6902a64cc80f501520f0c091403393320e64377801d0b6e06140d385570066)) (q (ReplayFast.packedGroup 6 0x7c45c809f01ea1da405c80b30daa152c3b740b3814e16cc05a801f0c6e027c07a818f132a1da400d92e70116007445c854f00ae09542ec80b3086600643e78c6f08fe2332059c03f068241a4059843d1e2102e61318de8816b029c31b802a8167029c45c846101660ec2053ca21111e029c19b88ce81672714091400b801637ca057c6e1117102ae01f84b280a7014c00f40a9834640f202dc5ad00b501063e782c701c60b843e780a901f60684168878b0ec209ac02080ab089e45f44fe40ab8b5a2392054c02501ea0c6c94891270c6215ac2e380fb0152140c01f84d7096624fa054c31b0dea0c8480f82cc814f09dc07a40a3a3364c544cc9008813b127c7c6403f807e50a2042c591072900fe04e803f00362d4201fc03f013a183415b804115e2028c33086630cbe03643d0800d0e423ed40768a58807f184404e80250c1a1984331865f0bda517c01f82b700822bc404280c50e42028c0b3816f15a612f45be81290a460fb2042c60d056e010457886610cc61844042927d02ce028e0518ab4810b517c3078084807f1844330860f0cc62d441a3804102d200fc042927c813b02a430686610c1e198c3088a470356027402680a7147a0ffc25a81b7232a2a12053cad90c1a0adc33086630c2203b40538a8502ce03541c940a98c1a183c0548a47009902a6523860d0cc2183c30881ab24ae3f4c11c8c8f12a2124c58340a78c1e184407680e714fa103c54d40a38cc2198c32f80e701c229648658720813b183c30681ab045d00fe330860f0cc61834308865f018a05b401f40918176259202cc6551f82120488487af039a1d8c2b240379c7e4fd45f94025806e009404882d10f1606640f0402580b20094030c09100ca0172012c09105a21e2c02c80370332181c04e8059006e023c01288cd08ea0182012c025003600dc04788d9115a11c40ae409da5461c8a030c025003623343e9815d1161016604880a300b2048c0d28037011e01840228247252229dc1918ae70139028e01b8199119e0b440f0878a813b16d4174874912a50186174822905ad0166303803703320b443c5805d141900de04e809105a21e2c0518321118e023c800801d09ba19341748059070e291c03e803700c22e1a051c01d241221bc43d827c813b024400e80fb03420b443c587610712233a047c08f0c62024601280f4811f18a44694089995a06b47008cb2804b266401240838036073c2738830804b009404140878d06102c3404085a3ca1192041c9990a5902061c786e680ff193415e83e880d31f2c05d88c88033135c210900b15760c244ba81328007000c8b580808007006401280030b6608346354003810245ac001809d00d1000e59385b3010201fc2df80190276000c041806909e20314012801d0c1e021415088e30c9e29a2042c70114d23a72041c2e708f22aaa001c003010200648b5820d0109000e00180698b66020403f80050aae0f448b5820d27ae01a2001c07f164e02042df801909e22aec5bd831300fe02042df801915762dec2d98b27201613c495884090cb6007400280250c1e000c11a83d90c82238c74e40038b6601fc593808100f200640c789d124aa45ac10685bf15762dec27892b1080a10241f593d702760e7c012811d03ba221c1e0815b0006020c0048d25010e2a52041c7fb16d20bd441187c48007290c081869700061fec5a68b6901461f12001ccf11a92000c66f407f81022c9c04783430b660074041807f22d60064012888513a228ac002825b0c1e083424893d722ea022445f8a69148610f446a91fd05ea495444b408f8b6600745938081010645ac00c802500fe2214515825b20ce07245f48155013a27644e984e904f5020e002833f0682191499f85f30c2a10f42a7407f810616cc040916b1456001400c86450be6141c2a78abb00fd020e0418081000a16cc593916b1456022410689150c1e29a421e876e81131aa485282d28107020405e80048103020c59380190b66020411f91311386425c98a837b0351020604180190b6602044e190970a6202a2042c0251055020e0828081964e006495880250e0501fe9e6827e806700149034019810a00cc02285b7164e08cc00c86ef0a62207c034c9bd050500ce04285f31fb616dc00c855707a21bbc298881f050601144de4019964e098404285310a66069c2a580190106491a00cc0850bf200649e8854b1332007496880d2803302142a585f900322c9c10a917b008a1bbc2db8531103e0a0c31b8999003a0b2c2f581310ede0afc0ba80f309ca2f7a00cc0850be617e437785b70a62207c2ff82831332183c0b0807f22f600cc2ec82610112069c2a5804500d24ac404085b901fa2aa400c811715ce07ac09a84090402491c119876f110a1f2437b836d082d022637785b70aae04f40e5407f810a17fc334807f097a12ec04285310b6e4ac459390f5080a2b9c1dd85cc810b16dc2a891d70b6e0244377801d011e029c042862d1fb612443078bc31b550216053801d011e06640428033133216dc56e836905061bbc05586990e6a0dcc19385f50c56207c95885b9281e01144998aa901120f44288890508c602e2044c73507ae190404480208157193c048860f02b22c7c7df838102563fdc31492b1164e054426187110239029e0478085003a13842db8999010a029c05580332316) (q (ReplayFast.packedGroup 6 0x4b1c270818f04d210cc8e9830707d62c9c1a08cc11a863e9c0118f0c81eb01944cc82d10f1601840cc86072009019602080f501f60194905411b8f821ef42d487be81f7010431b80fb031a232207ec18d261503ee030842d0c6e006c19540f581ea18dc030804101f60b1c0c6819881f703d403092eb058d018600e8040804b0104012818300c1032e1a7820900f9010602088ce81632c44465405b94c2022a020c04103ca0ae407d404182360c14058805b008216d406581bf01fa265c4cf899b0b762d1a058c04102360c1405888ab01fb066c7d140b182360c1402d804111560fe444c88cb03ca0b443c5874711aa1f2c1c8880880b7006c08d83050ae218640b2404180820cc400d811b060a11c402d80f511aa233431885710475016e08d8305008223542d692090ae20e4435740418082006c851878b0ec2046c238805b0b5a45f40d080fb016203f48998b47113d03f628788cc80b7006c851878b0ec2046c18285ad22fa068407d82e90b6a04749c180b1119622e424e88d08083046c182865105c20de400d833101ea428c3c48f770f161dc4336811b0a7a0c1409b80fd0e26138c02d8ae9008202c420940fd82360c1419880f504d6428c3c48f770f161dc43a3876105da45046d980fd03d245f402d92db034219c407d80b10226232c95493f2826f0c14336813705da0a648a041378e26138c09b411b94420ae408d85ad0281046e18280fb05d2046a0d4c4bb1195069e8e588ca830309dc05082ee828321ec16340d78e3a411457492c901ad048607290cf21020a2c8b5839f0c5227c409093f50253281c22081408243000c1cf8085134e176433285b50356269457b902901ee04a407c81a681cb0e7c31489f100060214491869901ca433c9338315067a0d044cc85d9035619940ed89a501ee2bdc81490bd03f60c3c0908c7f02521ed2072c6990c5227c43268181068645249fa80e5087a281a0c0c5d703024eb20d2d2f90b8e3f7a066c6290c9a419c12c86f521a61704125828b019a04547b4840701e1066e12f9086832f06149d9411f891a001208dc5b50235029e5fa8beb0ac2078a042d0e9091a22e40cb819b0ede047c0cd90e9014e12340428a33002e00441b0906b0c5219340d489a50ae603347f2411f8486029c27d84f900fa025c0cd819721d2123445c8489010a1dbc51b8a33002e00540089259023e05140d281a92631066e05384f909f6066c1218b2a833743a42469113032e22e4042937f033604a402790bd001a047c0a289e70f71066e874848d237904a60d98129076e0e846678e65040e3b72094c19b02520eac66582071cc106ce0d981b9074a3b5c72f8207199106e676f8e67040e33420d9cccd1db6081c73141a7834e383c70b83a51c11069e0d38e0d0756381a0d3c3b7074238420d2c1ab018a069487780df0b26399c5f983b91cc1029e05386290d0641ac39a8341034d06b6204813c814f4b24314868321d2123445c80a7032e1dbc9fa81a7a856148a0cbd0e9091a12240c840a78c521934822906b050a029a0c8c00306fd04a672e8207198d047e90486290776457c1448191023d02f65e384a51861021687480bd091a4dfc24681290dca178c862820f017a123409486e50bc60212094c489091a22e4001886a817b02f413090e9017a4824314848d091204a426e851d0d0640043328669048618a4326807d069e0c7c09e81970312088a0cbc8b922262adc3b74129825213e42914129848648a403e40bd8c52065c10d8193017a148c90484fb088d02f687480bd032e026a05ec48900e6065c0c9821b241218a43268129017a0622094d209091a013c0088197032642f40388955001a047c244842b00e618a432686670252455c566873483373b641d58ed4832f065c7c9800503361994334821d059e06b40d384f90a4906b60cd86650cd2136c10e81970e4e00147c98073035a40e490486290c9a0ac41388188835b0d2c29241a780fa2dbc99d41a5834a46740fa8ba2834b09345d4419d891a22e40088a330edd066e2938197891a22e488984890c52000c2da837f20fa27c43b741938cca29420c6c183052901fe8c088ca807f00fc03f418b807e0af20c4c03f03f9061e01f851e830b00fc476417d807e37ba0bac03f09dd05b601f8c5e82cf00fc140415d807e15fa031c03f00c5024e01f809282b700fc1164159807e169a0a8c03f11d5050e01f8a66827b00fc543413b807e21fa099c03f120501b601f806c826300fc4bc403d807e00f2095c03f097104a601f8872823b00fc3c7411b807e23ca08bc03f0acd045601f8114821f00fc0cb4105807e40ca081c03f10d903fe01f838681e700fc2d140f1807e2dd2072c03f1531038e01f8a5681ab00fc2ba40d3807e3fda066c03f2791032e01f8966819300fc98140c3807e4a3a05ec03f15c902e601f8a68816b00fc87040b3807e448a053c03f14fd028e01f87aa813f00fc0c9408b807e1812041c6090b61020646687d72712229202bc00f002214ea015c6731171007e07a80a7003e028c05386370056006c00f802511720074242860725ce18e43c587910ed623340e780570b064154041405781160c3418087c2803f029c05a85b3003e14c498a919b01ea006c55d81b1031a015c4ac85d10ade00fc12a88b90bb2020434a8188803f029c2d98995016a) (ReplayFast.packedGroup 6 0x232c00c926301f616b43ce874d010100f601e8019019a046c01288cb010a013405a84c70093161c93d403d804a01f40148631019a02148b58fdb0c8a08ac3a8814d1172140c090402580fa00a41908631019a1934715803d08420184038802500922cac7e9826100da021c15d8fdb045604cc45c89f102510096014800300ba0584012404980fa00a401e86310c9a033409184d7084238ac0248fa3216e10040c3920e809301f401e8029009218c432680cd0246014c02b80292522135c210943b0b3242da02bc07d005200f421080cd00c2135c4d380570ada13049d78a07012a052c0fd4057934e01f401486310642193401e8421019a01b40308071127e01242dc84d701e6343415d822b01ee024a029c07d005218c401e80491c56021433e8ae907c644340958285021d01262eb807d005218c401e85d10b6616d4333868100c201c426b84211c560c84066864d1656025c0ad8087050a050c0458a0700ae1e641ae838301e60bfc0a7403d80fa00a43188e2b010a066402985ab0b66186c0308071007a012412885cf1fa6019434040498bae014c2d980cd007a046c297807d005201842da86670cca16ac0428049275e503c00a8427216e124c0478095036d012600c8085033201241b4804d0fc9012624983d3074622e201ec07d0052014c03080710b6618c42da894b0cce19940428e2b019a19347ed86450356032c1458285007a19fc2e784910286012450380a324c20e14096805f01350126038804902c61b4c0c1403d80fa00a4318864501960a141468fdb08c2014c042916b00c201c42d981991c560c84066864d09c619f40a185d704a22cac503803d026d032e02985b300fa00a42d580852522138c318916b1fb6118430d8199119a4d0445540618c6238ac19080ca80a717442ec807d005203ac02e82510b72041400c804d00c21ba40294105810a01f401486310bb20944075805d1c56041427f832116561744047846106e2138c0cc80cd0c9a1244099803f026f23341e0870d1166161c458410580fa00a431880eb00ba0214948810f05160412087c1ab0c8a02d402693fc820b176403e8029064218c4715929106462cac075807d0052021402e81ab033d03ae2ec807d005209843188e2b069e0824573407d80fa16d42e885d90b8e2b9c18f80eb09fe04da075c07d0b6a0b84066808505ae111412040b988aa22e2047c0cd0b8e02e203ec08f00f903961e78a3680fb01f4072819b0cca0412072c07d03361764841926704c60a4a043c1ab17d101f604282f7019a1934318832100ba0c6c1359293224e15ac0b386670cd2269c072801300fa3f1435e806d096e055a03ec3210c620c6c04392930ad601f400b800f0132449c066864d0d6a503c5038a2f070a190c0ae40e58c620c6c190826b019a071411e82ab055902e667c8687117101ae13a853b011500a607a86290c8a0ac407a8629019a0014014864311720394322402981ea00a40c68004805303d400280eb010a1934835802900e20eec1fd83151fca4eb42e780b909c214dc07a8629019a193401f83fd07aa05b43d8403f8c52000c066864d030a4f3492c87b0805303d4314906b034a03ac01f800526fa193404281c10312000c0668503253e3f4c03e867f067a05042ec81ab0cca01ac57b9029032e0f3c0b1893b021e079c0148b4d1ec5043e0d5810f09a643ba087c58b107101ae04d810f211601ac42883d4821f19947a38fd1228a043a075c0f50c52000c0668e2b01d6051c0c5813b0c86063c0ca84d903363f4c173845303562f3c0b192210bae026c33e805f0da62d6a0cdc69901e906560cd818f01ea06840ca85d70cfa4eb434c4195831e03d43148e2b0b9e06547f241a19f3a15a434c419b831e03d40c586291c561a0c09681952855063e07a862909fe38ac0388d070d3104ee07a8629049203d43148e2b0276063c7f285d7032b3f4c5bb418f819a03d4314818d0842062c574867d027638ac00184d7098203cc5e78698827703d4a1e813a831718a4326818b06c506360428490830703cc25e4165813e06ba0a3c0f50283266434c413b81ea18a404292ce81d703d4314894b13321cd2066c0eb0dea18bc2e08085019a03d4001864322924c1c437861b033209441768f8b1155033606680f4826f023c3414085810a03d2032c2ed1f160192091c4250275044608888ca823b47cc4654019803223da040c0190101030600c80c08237006447d404d8032013207ec019232903ee00c84aa81eb006446940b5803227da032c0191169018600c896e80a7006442140418b0a22e2012c01900a5008e58688ca803f1084465401b832a071c81193928033010400f814700360194020801909be177c00f80410036006403088cd085a019431b88cb098e266407e82c68033007c00d80650082008c00c8b5502464ba44cc90f8803301944cc80230082048c00c801a804701944cc88cb003e0b443c580230c0e482c0f740239196007c16887891eee018401280b502360b443c686070b5e2954466401f8082006c00f812300460ddc03291711d4214cc2d989190f61008e020801b2652007a00dc0651332008c07a80610332006c07d90a318e61e2c37c884d08621a4a07dc061004a21d40cc86ae816b2664032402380c20bdc03282df01ea010400d85b3003e02d41cf8ea10246)))) (q (q (ReplayFast.packedGroup 6 0x6d2056c0f500b60014245864522d6043407880ad027a10fc022926703ba2354276813718aa04247a1405b81ea0014332916b091601e406e9413019500f607a916b004a0014245803d01961c741fa8407020601e402d8097003a112a02dc0f5000a009403c848b0846007c21c910700b628cc0a9405b812e1c7402d81dc807b42b43be844a804b03d4002848b05ce137c01e916b07c202fc32080f7004a01e4085810d027a032e02d80cb02263cfa065c0e70196033461e405b80b604140678119185d016e0988c390242310a012c0f5000a122c26f82e7017e03dc320916b007a087c02d8139004a044c09081091885044e7a58113189d009607a821f000a122c01e916b017e190426f82e701ee009209ccc391e7e043c0128f3480b703d4002848b09be0b9c05f80f70c8245ac1f0803d043e016c07381050232009461740e79866369c0738e0880b703d4002848b007a137c17380bf01ee19048b5821f019603340678c3d004b105438e810d035a05b409e8a33073201ec0818097004a04e402d410d84aa1aec06786de817b043412a4097812e04dc05e81490196024e0498bca82933cdc2528dce817b041406780bc826f04dc08280cf186d04de62680cb1e79025e0a18dd10212025a098c109021e3cd205fc0f509be00f432285f5089602fc173861502620d1c1a681690432052a098c0f505ce41ac8b5821f0c7645bc17b412581ee1aa201ec0f509be0b9c01e863d142e4b34002848b22d603dc12a810d0e3a2ae436e8000807b03d48b5865909be0b9c0028441043e4f9420a803d153a053a06fc0df183a037c0928efe825f419c07a412b9832390c0ec8ebe824b041477c40a7814e3ee2019c03301e9046e39380f4822f000c07a41118e3a040e00f812a81fb01dc7fe40df81be03ec08c8c1e81bf049461240c98192306c0878ef2819304840848c1c810f015c04340a783ee358a04bcdd51eba12947ab4095997637240978d3c8127311c2528c4c80cf024c9938053010d0196171939b18e9018e10993be80bf0b8c7d582d902e2293a02ac405012901360988f02803b02946b14019803204dc0268999003204dc00e90ef01ca037c0d590ef06fe0dac730404d823e03f201bc0371cce043c732401985ce02dc5ac90b100ca0d34113801900be29247ef4019812e0b9c05b8b59133213740a490b100ce01d40268999003a06ac00c404d82d600245f6401985ce02dc5ac899909ba05248588065069a089c081806700ea007443780630012449480d82af00aa0a3c1428019009a045c531811b01924bcc07680a6812f42c405b84dd05ce05245ac899902d60024006811100ce01d404b41038cb2422451c85d480cb1374173814902d626645ac826300ca1ddc7be406589ba0b9c0a4878108c205ac7e9806504c600744cc8b5900c62a74033800d011e040c0ce8018828f04ec1e0414398aa0f1c5e641418282383c70b80fb17b505060a0810f02322f820a0cbd9020a384209dc10502320a5a09bc21f01e904ce0728047006d03866cb80e11bed04c678584a51b91043636081190dbd022e315914d249614c408687250cb24444045412d801a46ac20a808e825701140d440eb81d6039400188f48253087c1024125821e3c32091c4950e161912090c3a1117104661d588b8822b0ea445c4113874e22e2087c3ad117104261dc88b8820b0f1445c40fb876622e2079c3af1171011e02388b881d7163445c40e58b2622e2067c3b7117103361d288b881970efc45c40b588f622e204dc38b1171025e24d850a812b126c1f2409389360f9a047c49b0249021e25e88ca810312fc465407d8982232a036c1191195019627988ca80c313fc465405d89fa232a02bc1131195014e26c88ca808b135c465403f8c9e232a01ec009065d00a600492d8804b17f408a400981ea000c004802510f206aa012c03d00a6011403e80290c6203d43228fdb22d6000c004802506420334042864d134a01b481c828b0522478401f8159026208ac21b8439117204241aa83c11736015c2c6833310c1015e023815f17c9014e022807d005218c407a86451fb645ac001800906420334042864d2256076c03689e323c215040ac8d0121de08ac21b81091171011603e80290c6203d48b58003001202142ec89a70cca0114029912b03b5014e57b80f70c8606da022c07d005218c407a8645004a033404289e30516003c9488fa9009500fe03e802901ea18c400485b50006009432682e90ae2192c0a88cec807b16b4304807d005203d48b580251196021446684c703f222aa004c07d005200242d9805d008a4c74130834f2521002603e8029064200f4004803f22d606ac132809900fa00a43188085004a0c84066864d119a04c47d489bc809322b4041883a807f0024042803d0332033408d8019009a0122004c0f500fa00a43188fdb08c2021413094390b6a4c740ff803d0c3609440128321019a19340988ae7069e0c941dd929109c600fc0cb83ff01ca40a40a280531906258c41488110d2e08dc00488db115a23642d687f4801302ec00480cf19a9014e0cc88cd0e1a1f1a01fc07d0052098431885b5263a0d3c94884e3007a033457383251fb60214248943904a200fc7ed8461033204da01ec03d00fa00a43188085287219347d18025019a014c11588b913e24fd40bb824480a7) (q (ReplayFast.packedGroup 6 0x281c22084030a1205bc012404980de04449374037880e1c740374025806e00940ee40378282051c4a7403589ca27e2003c0d5000d00c61858006805b0a2c003402b850e001a014c0b30035009e06e8bf0804b009408c8105174100965d4810f1ab1004e08c80fb1899001600280131eba03ec7a440218b96101c065401b806e001a00bc049000d0036889902900a242f40388992800f024408b800701b64794006812f276a2862009c005021e04147a28f51094a374a007c0970101002e02980ea800f04bc012800b119a001c04f80a500420554379801b0125001e00380870182009c009800f11b9004e04380c11251003e005800f119a004c00b40278016003c0038027119a021c060819908ee1d5c3998d05016e25fa013c00b119a13a400bc017004300d403180ef0041005e0128017001223f40aa8c770036229a00bc0091125004e0dd82f300b60082003c00b004a003c08b86a9000e06ac7d180e8800f003c08b8be90392071c03d8017145e001a007c00f005e3ed4014400f804a00ac004808700262bdc81481270016003c04e93f51f6a026401083cf005a00c42e8810b01d6014c0da8ce91c8a07447238027194100c63328667029d003e012802b0052003c0e38d0c8053012c0398075005100ae08b8af7006206ac27882e9170d00960058087004a0304097802b222642f49fa805126fe013c035807300e201d40068d63151e07244a380210fc237b40e693fc8057021c01280c112fe11040154025822e009202dd02323ce477c0954025825e002c06280251a0603d407685871a8500965b4817f119a06ec01080ef03921fec02d84e901f9002e0978085010e0254005802502fe2da4063815522263d9c080902b0112086c5a64025810e025400580c5018e0094042c087012a002c150405b8ff605fc17980ad017602ba005c4dd010e031c042805b00a203dc06b82e30142002a02dc0c9010e0254063812300b503260098087012a031c0648123146e42c207ec0fd04963bb2086c0791ac5028608f80a11261037e27288cc81ab0a1c06a4049821a037a001c0030091047e00181808077000c01d4035800600d208ec0030269044e001817681f3000c07c4111800605e2086c00304ad042e0018a5281eb000c15340ef924603d2050c003014103b6001912a81d72c8c07a40e9a67e03d2073cc9701e9038600189ac81bf4a5c07a40dd8006053206bc003165d034e39e80f481a3444407a40cba59203d2063c48d01e902fe7ed80f4816718b407a40b18c5603d2057c003115902b600187c6814b000c459409f8006220a04ac48901e9024e0018894811b3e4407a40438f7603d2011c0031155004e07a8013183e2ccc02140139bee004c78480e901de365c3d18d3c802703d4049808d091641ac04a80e11a7a00bc9d99259018a012c05280750dfa004c01140958006023457b8df70f4609e40a28095119a05ec3e3408d81ea02342468093a17a013c0288d3d001a01c406c80e081232ccc07a40439bee010c0769461215a34f2046c0f51e12191c0468d3d215a365c0748df6811b03bc6fb408b946a0442043cf9501e901de07a8003091226b424582310356378407288f880c7000c45b405f8006015c08e80fd00c6017a035d049217a02c2026c12901e900f607a822b01ea122c7ca803780060ac2012d04900a2013c69c8d3d00ea004409083971a7500660298086800b050c0028119012500160028c40800f0e5c0574005987612945e4400381ea001c001811f119a232400488d501221f2c173800520ce0064468862d068a221a002c0f50006047c46680071192002446a84cd09d2106c0cc800508c20abc44380d1076a3f343a083f30e860be417d86b7011a167439487e28033191407a400381ea001c0c880f5000a001c00180c50922006402380251aaa2e7c8de8d510232354a012c0f5008e00140038003018a124400c80251752033c5d14025a37a00946ac80cf1aad009606681211ab5000e07a8007000a124417384dd01ee000ca0086c3024a285c8588171004a02bc0639424804b001c2038a33148249644bf400381ea001c002849109ba0b9c07b82af07c2009401b885506d6000c467403781ea000c07288ce804b03d40038190802b03942a44013820e0132003c99901ea00dc00280ad0c820abc01e848b004a09e406d80dd0fbe004c0068015157601dc03c8007038641cc14e817c804b03d401b803d000a02b432082af004a087c07a848b2092110421b806b15720d5c8fc807b01160f04072800301ad022e380809f016627aa035c0f52092022c0a081ab061e011c1e081dd02762e5a01bc99900d603d4002848b007a02b421e92cd08ae0b7c80690490c8210dc012821f017e09441a0814101960c3c075803681970dd41be9245094102fe07a8005007a02b421e92cd08ae0abc22e80f5000a122c01e90491349027e55d809f036101ae07a800301ea00f4002848b015a412480682af0c8202f40698437277a28bc03540ad81ea00f4002848b2092419c02dd00d01bd00f607a916b000a122c01e90bd009e01449fa91bd001e01cc03a805b08963dc4014405b81ea0014245803d27ea50aa01ec0f5000a122c01e8641005500f601e80f5008a1914002848b22d6043402d80ad019609e466d8175012e0d9c08340ad81ea011410f80ad0012) (ReplayFast.packedGroup 5 0x10c889800d001e00142258a070cca17642e8940708122b9a006c00f002202c405f8441001a49940178a07001a0044021800f0fd21c741ca8a33020601e400e400d8022010c85e80110162003c05f8441008610fc0098011008601d4938800c80270fd4503400d8022010c00780b1017e1fa422080e7140e1c740108a33012e0032008c04d007a004c9fa8013007a4dfc889801107360064000802701ea007c04d8e65199e3b7410380f9032602aa013c03d00220e6c00980270056383c07980cd1c2640a4704402b819e04648248e06804f385c70881150242386c8148e0c803f010408b80ec802300f40088012803300f4009800105c6137c07b4013807a000420a8013122a199450840138282004c00481b50002105408b803d01ea03b406f809b00823d42009c01302064ebc00c80c107ad006605c801302064ebc0d382790095004e0098019080e0174205801f0282038407a809b0b763d547a681051889007e06084688033000400c806d0012142200cc045002600142cc807c80270114002800105fa0b8c00c82f700ae017c0a5806500c20174346400f800200cc04a8414800b004c002801f0bea039c00481b5017e10d4060842501a2180c0008651140e1c74078810d001d004e2fa80e7082a0002002c0050bea02fc0609430800b17d405f80c1222610e45e991070bfe03449bf8553003e039c00481b50c0600040098f81003600b4002913b09da01da009c0130bea02fc06093f50012180c00089a70071004e2fa80bf0182004603a80508003002401e8001003602cc07388cc801b007c022871d006e040a003c00700263d240828c40800f3d7462a810f1ea100160028f5d1e7a04dc06691bd1e91001600280cf026e04648de8f32800b3d0c084812118aa46f47a840018a1a01240da800d000213940898e151c3a033c7054001806610f400d9049086e1104024800d002214340da800514220fd408e84090002121c0038173035e26f2002c50d036a139402d8004802314340da846107b61c74008904902820384272841f08b2129c009810f13ad004638e8a07009e01440088075020d0036019800d09be143402481b500a6009c220800f04f200d409b92ba804f00ac029801b09be01244e78399072a01e408e80010076260c013403b84f2023c071826f265d00ae08b8033003600345038437088202f426f850d009206d40598165137a00ac051941f09be281c0a7813f0cce00ec096838280a700cc006871d140e1104029805b84f20092029c359086e019a024c03300d601240d3810304f21c74025ca0708820092024c01f008a1434024850d00d600cc022801f006e))) (q (ReplayFast.packedGroup 4 0x1324003400380360004005800f000a008c0468199119a000c04188410b761332007c017005202fc005861f08c2000401188cd02f606642da8739001e001c272841115f61c32007c001119241c43e5400b80122352002c00100121824011811b08c216b4005800501a60664466817b001e0044000800911c2008c9a0846709ca001c3ec4011800200143048009023611842d6800b01a6008c466817b001e16d40cc86090eb9003e00088cd03324a2c4224005801603940078047107200042da93fb04aa03fc06280051751003e000819901ca00361b5874a801714f401181ff04a6068c0d581330002008c069819901062332003c03f001500160348001801a00440218079000e0e5400080050186006a003c00f001a01e400880b1017e039c02180050012281c21e926100de040c06f8006801f0034038801100860142006c00f002202c405f80e7008600043288117001200343328045055217642e881b500aa4fd42e18097140e03c41398d62801b004c08b800d0022010c0028001089602ac9de8a2f003200742eb85c30b8a29c200ec6670022010c00780010b9e00742bd9279014e022a00ec031217100660088043022e0014006844b277a036400785d90ba24fd42e183f50049004e0078011016202fc0008013087a02ac84540138022) (q (ReplayFast.packedGroup 2 0x3441d88dd001647a2006c0070006006c02380e5000a008c96980b5001a2104295861d0b76003c9368542801f008c3af87671eee1cdc33a91b926d20bb417887b500fe20ca006c0e5002a002e36d80a8800f001446880010006039400685bb0c3a008c00180e5000e0bc402c400780021314055889b09a2) (ReplayFast.packedGroup 0 0x2045c467400180122354000800301ca00140118047000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37164 : (runProg 6 (evenMask 217) (s37164,get4 s37164 0) p37164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s37164 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4995,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R (R Z5746 u38 38) u102 102),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z6813 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7457 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),Z5305,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z6108,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2260 12),Z6919,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3259 u128 128),(R Z7589 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z620 u5 5),Z5419,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1578,Z6376,Z1578,Z1578⟩,⟨(R Z2448 u107 107),(R Z7071 u80 80),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3610,(R Z7753 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),Z5571,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u102 102),Z6708,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2665,Z7215,Z2665,Z2665⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5035,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z5838,Z1126,Z1126⟩,⟨(R u121 Z2115 121),(R Z6844 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),(R Z7491 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5334 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,Z6188,Z1387,Z1387⟩,⟨Z2306,(R Z6949 u28 28),Z2306,Z2306⟩,⟨Z3376,(R (R Z7625 u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z649 u69 69),Z5441,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1597,(R Z6444 u116 116),Z1597,Z1597⟩,⟨(R (R Z2503 u80 80) u128 128),Z7092,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3656,(R Z7780 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z864,Z5610,Z864,Z864⟩,⟨Z1819,Z6741,Z1819,Z1819⟩,⟨(R u53 Z2738 53),(R Z7260 u104 104),(R u53 Z2738 53),(R u53 Z2738 53)⟩,Z3876⟩⟩,⟨⟨⟨Z87,(R (R Z5203 u26 26) u90 90),Z87,Z87⟩,⟨(R u71 Z1163 71),Z5980,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6866,Z2177,Z2177⟩,⟨Z3107,Z7521,Z3107,Z3107⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5357 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,Z6248,Z1461,Z1461⟩,⟨Z2346,(R (R Z6999 u28 28) u116 116),Z2346,Z2346⟩,⟨Z3447,(R Z7690 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z695,Z5489,Z695,Z695⟩,⟨Z1637,(R Z6544 u28 28),Z1637,Z1637⟩,⟨Z2576,(R Z7134 u28 28),Z2576,Z2576⟩,⟨Z3722,(R Z7813 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z961,(R (R Z5661 u38 38) u102 102),Z961,Z961⟩,⟨Z1835,Z6766,Z1835,Z1835⟩,⟨(R u120 Z2856 120),(R (R Z7302 u80 80) u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4936⟩⟩,⟨⟨⟨Z287,Z5242,Z287,Z287⟩,⟨(R u120 Z1224 120),Z6030,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,⟨(R u126 Z3205 126),(R Z7544 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5381 u26 26) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1535 126),(R (R Z6310 u28 28) u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u102 102),Z7046,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3521,(R Z7732 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),Z5527,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6608,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7173 u80 80),Z2632,Z2632⟩,⟨Z3776,(R Z7851 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5711 u38 38) u102 102),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1893 u5 5) u38 38),(R (R Z6791 u80 80) u116 116),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R u57 Z2941 57),(R (R Z7409 u80 80) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5001,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1098 u30 30),Z5769,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z6817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7463 u80 80) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5317 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R Z6130 u28 28),Z1370,Z1370⟩,⟨Z2280,Z6925,Z2280,Z2280⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z626,Z5424,Z626,Z626⟩,⟨Z1582,Z6392,Z1582,Z1582⟩,⟨(R Z2452 u107 107),(R Z7075 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3615,(R (R Z7759 u28 28) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5587 u38 38) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z6717,Z1765,Z1765⟩,⟨Z2674,Z7219,Z2674,Z2674⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5041,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z5852,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6849,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z7497,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5340 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z6200,Z1391,Z1391⟩,⟨(R Z2318 u61 61),Z6962,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3384,Z7631,Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R Z5454 u38 38) u102 102),Z653,Z653⟩,⟨Z1602,Z6460,Z1602,Z1602⟩,⟨Z2507,Z7098,Z2507,Z2507⟩,⟨Z3689,Z7791,Z3689,Z3689⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5633,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z6746 u116 116),Z1823,Z1823⟩,⟨(R (R u53 Z2745 53) u61 61),(R Z7270 u116 116),(R (R u53 Z2745 53) u61 61),(R (R u53 Z2745 53) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨Z180,Z5222,Z180,Z180⟩,⟨(R u71 Z1171 71),(R Z5992 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,(R Z6872 u116 116),Z2186,Z2186⟩,⟨(R Z3121 u116 116),(R (R Z7526 u28 28) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1475,Z6264,Z1475,Z1475⟩,⟨(R u62 Z2354 62),(R Z7011 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R (R Z7695 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z701 u80 80),Z5508,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6554 u28 28),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2586,Z7139,Z2586,Z2586⟩,⟨Z3737,(R Z7824 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5670,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1842,Z6772,Z1842,Z1842⟩,⟨(R u120 Z2860 120),(R (R Z7357 u28 28) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5258 u38 38) u102 102),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u57 Z1248 57),(R Z6044 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2247 43),Z6892,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3209 126),Z7561,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5395 u26 26) u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1546 126),(R Z6328 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2407 43),Z7054,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3527,(R (R Z7736 u28 28) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5535 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6644,Z1712,Z1712⟩,⟨Z2651,(R Z7189 u80 80),Z2651,Z2651⟩,Z3787⟩,⟨⟨Z1023,(R (R Z5725 u38 38) u102 102),Z1023,Z1023⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6796 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7420 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5006 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5817,Z1108,Z1108⟩,⟨(R (R Z2053 u38 38) u56 56),Z6832,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7472 u80 80) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5322 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R Z6162 u116 116),Z1375,Z1375⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6933 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3328,Z7597,Z3328,Z3328⟩⟩,⟨⟨Z632,Z5430,Z632,Z632⟩,⟨Z1586,Z6408,Z1586,Z1586⟩,⟨Z2459,Z7082,Z2459,Z2459⟩,⟨Z3620,(R (R Z7764 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),Z5597,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z6731,Z1794,Z1794⟩,⟨(R u20 Z2681 20),Z7239,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5193 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z5930,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,Z6857,Z2159,Z2159⟩,⟨(R u121 Z3057 121),(R Z7502 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5346 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6220,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R Z6980 u116 116),Z2325,Z2325⟩,⟨Z3390,(R Z7648 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z5463 u38 38) u102 102),Z663,Z663⟩,⟨Z1606,(R Z6476 u104 104),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z7111,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7799,Z3707,Z3707⟩⟩,⟨⟨(R Z915 u90 90),Z5642,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,Z6753,Z1827,Z1827⟩,⟨(R u62 Z2790 62),(R Z7288 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5228,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1182,Z6008,Z1182,Z1182⟩,⟨(R u43 Z2196 43),Z6878,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7531,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1487,Z6284,Z1487,Z1487⟩,⟨(R u62 Z2367 62),(R (R Z7029 u104 104) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,Z7701,Z3498,Z3498⟩⟩,⟨⟨Z705,Z5513,Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z6562 u28 28) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),Z7145,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3754,(R Z7830 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u20 Z974 20),Z5687,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1859,(R Z6780 u80 80),Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7375 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5263 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z6068,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6896 u104 104),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5401 u26 26) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1557,(R (R Z6342 u80 80) u116 116),Z1557,Z1557⟩,⟨Z2425,Z7059,Z2425,Z2425⟩,⟨Z3572,(R Z7740 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5541 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6664,Z1740,Z1740⟩,⟨Z2657,(R (R Z7197 u80 80) u104 104),Z2657,Z2657⟩,Z3803⟩,⟨⟨Z1051,(R (R Z5731 u38 38) u102 102),Z1051,Z1051⟩,⟨(R u7 Z1986 7),Z6803,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R (R Z7442 u80 80) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4980 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5013,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1118,Z5827,Z1118,Z1118⟩,⟨Z2083,(R Z6839 u28 28),Z2083,Z2083⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7483 u80 80),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z6176 u80 80),Z1381,Z1381⟩,⟨(R Z2294 u76 76),(R Z6939 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3341,Z7602,Z3341,Z3341⟩⟩,⟨⟨Z641,Z5435,Z641,Z641⟩,⟨Z1591,Z6424,Z1591,Z1591⟩,⟨(R Z2475 u64 64),Z7087,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3642,Z7769,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5602 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6735,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u53 Z2723 53),(R Z7253 u28 28),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),Z5968,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R Z6861 u116 116),Z2166,Z2166⟩,⟨(R Z3092 u64 64),Z7513,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6232,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,(R Z6992 u28 28),Z2336,Z2336⟩,⟨Z3441,(R Z7655 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z676 u30 30),Z5472,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6512,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7129 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,(R Z7806 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5655 u38 38) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1831,Z6760,Z1831,Z1831⟩,⟨Z2825,(R (R Z7297 u28 28) u80 80),Z2825,Z2825⟩,(R (R Z4926 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5237,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u120 Z1212 120),(R Z6022 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2210 43),Z6884,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3197 126),Z7536,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5375 u26 26) u90 90),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1497,(R Z6294 u80 80),Z1497,Z1497⟩,⟨(R u126 Z2384 126),Z7040,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3508,(R Z7710 u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z714 7),Z5519,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z6584 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7156 u116 116),Z2613,Z2613⟩,⟨Z3760,(R Z7838 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u20 Z982 20),Z5701,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6786 u80 80),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7398 u80 80),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5285,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1352,Z6092,Z1352,Z1352⟩,⟨Z2256,Z6900,Z2256,Z2256⟩,⟨Z3254,Z7581,Z3254,Z3254⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5407 u26 26) u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1571,Z6356,Z1571,Z1571⟩,⟨Z2435,Z7064,Z2435,Z2435⟩,⟨Z3591,(R (R Z7749 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z774,Z5559,Z774,Z774⟩,⟨Z1753,(R (R Z6684 u104 104) u116 116),Z1753,Z1753⟩,⟨(R Z2661 u116 116),Z7204,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3824⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z5737 u38 38) u102 102),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4996,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R Z5752 u38 38) u102 102),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7458 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5314 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R Z6112 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6922 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3260 u128 128),(R Z7590 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5420 u38 38) u102 102),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1579,Z6380,Z1579,Z1579⟩,⟨(R Z2449 u107 107),(R (R Z7072 u28 28) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3611,(R (R Z7754 u28 28) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),Z5576,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u102 102),Z6713,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,Z7216,Z2668,Z2668⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z5842,Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z6845 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7492,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5335 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,Z6192,Z1388,Z1388⟩,⟨Z2308,Z6950,Z2308,Z2308⟩,⟨Z3378,Z7627,Z3378,Z3378⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5443 u38 38) u102 102),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1598,Z6448,Z1598,Z1598⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7093 u116 116),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3661,(R Z7787 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z877 20),Z5615,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1820,(R Z6743 u104 104),Z1820,Z1820⟩,⟨(R (R u53 Z2740 53) u61 61),Z7261,(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩,Z3877⟩⟩,⟨⟨⟨Z141,(R (R Z5206 u26 26) u90 90),Z141,Z141⟩,⟨(R u71 Z1165 71),Z5984,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,(R Z6867 u116 116),Z2180,Z2180⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7522 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5358 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6252,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z7001,Z2347,Z2347⟩,⟨Z3449,(R (R Z7692 u28 28) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z696,Z5492,Z696,Z696⟩,⟨Z1643,(R Z6548 u28 28),Z1643,Z1643⟩,⟨Z2581,(R (R Z7135 u28 28) u116 116),Z2581,Z2581⟩,⟨Z3724,(R Z7815 u116 116),Z3724,Z3724⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5662 u38 38) u102 102),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1836,(R Z6769 u28 28),Z1836,Z1836⟩,⟨(R u120 Z2857 120),(R Z7303 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5246,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u120 Z1228 120),Z6032,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2243 43),Z6889,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3206 126),(R Z7547 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5390 u26 26) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1536 126),(R (R Z6312 u28 28) u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,(R Z7048 u104 104),Z2401,Z2401⟩,⟨Z3522,(R Z7733 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),Z5531,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6620,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,Z7179,Z2634,Z2634⟩,⟨Z3778,(R Z7852 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5712 u38 38) u102 102),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6793,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z2947 57),(R Z7412 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5002 u38 38) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1103,Z5772,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z6819 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7465 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5319 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z6132 u28 28),Z1372,Z1372⟩,⟨Z2282,(R Z6927 u104 104),Z2282,Z2282⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z628,Z5425,Z628,Z628⟩,⟨Z1583,(R Z6396 u116 116),Z1583,Z1583⟩,⟨(R Z2453 u107 107),(R (R Z7077 u80 80) u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3616,(R (R Z7760 u28 28) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),Z5591,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u43 Z1773 43),Z6718,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u20 Z2675 20),Z7220,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5046,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),Z5856,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6853,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),Z7498,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z6208,Z1392,Z1392⟩,⟨(R Z2319 u61 61),(R Z6969 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3385,(R Z7633 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R Z5458 u38 38) u102 102),Z654,Z654⟩,⟨Z1603,Z6464,Z1603,Z1603⟩,⟨(R u57 Z2509 57),Z7100,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,(R Z7792 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5636,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,(R Z6749 u80 80),Z1824,Z1824⟩,⟨Z2772,(R Z7281 u116 116),Z2772,Z2772⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5223,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5996,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,(R Z6874 u104 104),Z2187,Z2187⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7527 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1479,Z6268,Z1479,Z1479⟩,⟨(R u62 Z2358 62),(R Z7014 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,Z7697,Z3470,Z3470⟩⟩,⟨⟨(R Z702 u80 80),Z5509,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6556 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2596,(R Z7140 u104 104),Z2596,Z2596⟩,⟨Z3738,(R (R Z7825 u104 104) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z969 u67 67),Z5680,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1846,(R Z6774 u104 104),Z1846,Z1846⟩,⟨Z2868,(R Z7359 u28 28),Z2868,Z2868⟩,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5260 u38 38) u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 Z1274 121),Z6052,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2248 43),Z6893,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7562 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5396 u26 26) u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1547 u90 90),(R (R Z6332 u80 80) u104 104),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u43 Z2412 43),Z7055,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3531,(R Z7737 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5536 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z6648 u116 116),Z1726,Z1726⟩,⟨Z2652,(R (R Z7192 u28 28) u80 80),Z2652,Z2652⟩,Z3789⟩,⟨⟨(R u53 Z1032 53),(R (R Z5726 u38 38) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R (R Z7421 u80 80) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5007 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1112,Z5818,Z1112,Z1112⟩,⟨(R (R Z2054 u38 38) u56 56),Z6835,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3018,(R (R Z7479 u80 80) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5326 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1376,(R Z6164 u116 116),Z1376,Z1376⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6936 u28 28) u80 80),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3333,Z7598,Z3333,Z3333⟩⟩,⟨⟨Z635,Z5431,Z635,Z635⟩,⟨Z1588,(R Z6410 u28 28),Z1588,Z1588⟩,⟨Z2461,Z7083,Z2461,Z2461⟩,⟨Z3633,(R Z7765 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5598 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z6732,Z1797,Z1797⟩,⟨(R u20 Z2682 20),Z7244,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5194 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5956,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,(R Z6858 u104 104),Z2162,Z2162⟩,⟨(R u121 Z3059 121),Z7503,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5347 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6224,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,(R Z6982 u28 28),Z2330,Z2330⟩,⟨Z3434,(R (R Z7650 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z665,Z5467,Z665,Z665⟩,⟨Z1614,Z6484,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z7116 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z7800,Z3708,Z3708⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5646,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,(R Z6754 u28 28),Z1828,Z1828⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7290 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5229,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1193 20),(R Z6012 u104 104),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2198 43),(R Z6879 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 Z3188 62),Z7532,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u43 Z509 43),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1490,(R Z6286 u116 116),Z1490,Z1490⟩,⟨(R Z2370 u38 38),(R Z7032 u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3501,(R Z7703 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),Z5514,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z6564 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),(R Z7147 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,Z7831,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z976 20),Z5688,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6782 u80 80),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7381 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5266 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z6076,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z6897,Z2253,Z2253⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7576 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5402 u26 26) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1560,(R (R Z6344 u80 80) u116 116),Z1560,Z1560⟩,⟨Z2429,Z7060,Z2429,Z2429⟩,⟨Z3575,(R Z7741 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z754 u80 80),Z5544,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1741,(R Z6668 u116 116),Z1741,Z1741⟩,⟨Z2658,(R Z7198 u80 80),Z2658,Z2658⟩,Z3805⟩,⟨⟨Z1054,(R (R Z5732 u38 38) u102 102),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z6804 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R (R Z7444 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨Z35,Z5014,Z35,Z35⟩,⟨Z1123,Z5830,Z1123,Z1123⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6840 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3022 57),(R (R Z7484 u80 80) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5330 u26 26) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1384,Z6178,Z1384,Z1384⟩,⟨Z2295,(R (R Z6941 u80 80) u104 104),Z2295,Z2295⟩,⟨Z3372,(R Z7603 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z644,Z5436,Z644,Z644⟩,⟨Z1592,Z6428,Z1592,Z1592⟩,⟨(R Z2477 u64 64),Z7088,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,(R Z7771 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5603 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6737,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u53 Z2729 53),(R Z7254 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5198 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5972 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6863,Z2171,Z2171⟩,⟨(R (R Z3093 u28 28) u64 64),Z7515,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5353 u26 26) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6236 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2342,(R (R Z6996 u28 28) u104 104),Z2342,Z2342⟩,⟨Z3443,(R Z7671 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z683,Z5481,Z683,Z683⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6524,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z7130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3716,(R Z7808 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5656 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1832,(R Z6762 u116 116),Z1832,Z1832⟩,⟨(R u53 Z2836 53),(R Z7298 u80 80),(R u53 Z2836 53),(R u53 Z2836 53)⟩,Z4929⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5239,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u120 Z1217 120),(R Z6024 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2212 43),Z6885,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3198 126),(R Z7537 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5376 u26 26) u90 90),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1498,(R Z6296 u80 80),Z1498,Z1498⟩,⟨(R u126 Z2386 126),Z7042,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,(R Z7713 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5521 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6592,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R (R Z7165 u104 104) u116 116),Z2619,Z2619⟩,⟨Z3762,(R (R Z7844 u104 104) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u20 Z983 20),Z5707,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1871,(R (R Z6788 u80 80) u104 104),Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R Z7400 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4952⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5287,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z6100,Z1358,Z1358⟩,⟨(R u12 Z2257 12),Z6904,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3256,Z7584,Z3256,Z3256⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5410 u26 26) u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1572,Z6360,Z1572,Z1572⟩,⟨Z2437,(R Z7066 u116 116),Z2437,Z2437⟩,⟨Z3594,(R Z7750 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z777 12),Z5560,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1754,(R Z6688 u104 104),Z1754,Z1754⟩,⟨(R Z2662 u116 116),Z7206,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3825⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5738 u38 38) u102 102),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R (R Z7450 u28 28) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4997,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6815,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R (R Z7459 u80 80) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5315 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,Z6114,Z1368,Z1368⟩,⟨(R u12 Z2262 12),Z6923,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3261 u128 128),(R Z7591 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z623 u5 5),Z5421,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1580,(R Z6384 u104 104),Z1580,Z1580⟩,⟨(R Z2450 u107 107),(R Z7073 u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3613,(R Z7755 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),Z5580,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u102 102),Z6715,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,(R Z7217 u28 28),Z2669,Z2669⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5037,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5845,Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5338 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z6194 u28 28),Z1389,Z1389⟩,⟨Z2310,(R Z6957 u116 116),Z2310,Z2310⟩,⟨Z3380,(R Z7628 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u69 69),Z5452,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1600,Z6452,Z1600,Z1600⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7095,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3663,(R Z7788 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z897,Z5616,Z897,Z897⟩,⟨Z1821,Z6744,Z1821,Z1821⟩,⟨(R (R u53 Z2741 53) u61 61),(R Z7263 u116 116),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z5207 u26 26) u90 90),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1167 71),Z5988,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z6868,Z2183,Z2183⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7523 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5361 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6256 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2348,(R Z7007 u116 116),Z2348,Z2348⟩,⟨Z3454,(R Z7693 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z699 u80 80),Z5498,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1654 u128 128),(R (R Z6550 u28 28) u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2582,Z7137,Z2582,Z2582⟩,⟨Z3733,(R Z7821 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5666,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1837,Z6770,Z1837,Z1837⟩,⟨(R u120 Z2858 120),(R Z7322 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4938 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5247 u38 38) u102 102),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R Z1229 u84 84),Z6036,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2245 43),Z6890,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3207 126),(R Z7550 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5391 u26 26) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1541 126),(R Z6316 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2402 43),Z7049,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3524,(R Z7734 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5532 u38 38) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6632,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7186 u116 116),Z2635,Z2635⟩,Z3780⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R (R Z5715 u38 38) u102 102),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6794,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7413 u28 28) u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5004 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5778,Z1105,Z1105⟩,⟨(R Z2024 u104 104),(R Z6827 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7466 u80 80) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5320 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z6136,Z1373,Z1373⟩,⟨Z2285,Z6928,Z2285,Z2285⟩,⟨Z3321,(R (R Z7595 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z629,Z5426,Z629,Z629⟩,⟨Z1584,Z6400,Z1584,Z1584⟩,⟨Z2454,(R Z7078 u80 80),Z2454,Z2454⟩,⟨Z3618,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),Z5593,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u3 3),Z6722,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u20 Z2676 20),(R Z7222 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5050,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),Z5868,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z6854 u116 116),Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z7499 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5342 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z6212,Z1393,Z1393⟩,⟨(R Z2320 u61 61),(R Z6972 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3386,(R Z7641 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z656,(R (R Z5459 u38 38) u102 102),Z656,Z656⟩,⟨Z1604,Z6468,Z1604,Z1604⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3691,(R Z7794 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R Z913 u84 84),Z5637,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z6750,Z1825,Z1825⟩,⟨(R u62 (R u53 Z2777 53) 62),(R (R Z7285 u104 104) u116 116),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5224 u38 38) u102 102),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),Z6000,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,(R Z6875 u104 104),Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7528 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z493,(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102),Z493,Z493⟩,⟨Z1484,Z6272,Z1484,Z1484⟩,⟨(R u62 Z2360 62),(R Z7017 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z7698,Z3472,Z3472⟩⟩,⟨⟨Z703,(R (R Z5510 u38 38) u102 102),Z703,Z703⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6558 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2605,Z7141,Z2605,Z2605⟩,⟨Z3739,(R Z7826 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z971 20),Z5682,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1848,(R Z6777 u116 116),Z1848,Z1848⟩,⟨(R Z2877 u117 117),(R (R Z7360 u28 28) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5261 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z6056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6894,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3211,(R Z7564 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5397 u26 26) u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,(R Z6336 u80 80),Z1553,Z1553⟩,⟨(R u43 Z2413 43),Z7057,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3534,(R Z7738 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5537 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1734 u38 38),Z6652,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2655,(R Z7193 u80 80),Z2655,Z2655⟩,Z3793⟩,⟨⟨(R u53 Z1038 53),(R (R Z5727 u38 38) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u7 Z1981 7),(R Z6801 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R (R Z7434 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5010 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,Z5821,Z1113,Z1113⟩,⟨(R Z2055 u56 56),(R Z6837 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),(R (R Z7480 u80 80) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5327 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,Z6168,Z1378,Z1378⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6937 u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3337,(R Z7600 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z637,(R (R Z5432 u38 38) u102 102),Z637,Z637⟩,⟨Z1589,(R Z6412 u28 28),Z1589,Z1589⟩,⟨Z2463,Z7084,Z2463,Z2463⟩,⟨Z3635,(R (R Z7766 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5600 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z6733 u80 80),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u20 Z2686 20),(R Z7248 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5195 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),Z5960,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2163,Z6859,Z2163,Z2163⟩,⟨(R Z3069 u107 107),(R Z7510 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z436,(R (R Z5350 u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6226 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2332,Z6983,Z2332,Z2332⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩,⟨⟨Z667,Z5468,Z667,Z667⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6488 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z7119,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7801 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z917,Z5652,Z917,Z917⟩,⟨Z1829,Z6757,Z1829,Z1829⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7293 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4921 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z5230,Z247,Z247⟩,⟨(R Z1206 u56 56),Z6016,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2207 43),(R Z6881 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u62 Z3191 62),(R Z7534 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z531,(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102),Z531,Z531⟩,⟨Z1495,(R Z6288 u116 116),Z1495,Z1495⟩,⟨(R u126 Z2377 126),Z7037,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7705,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),Z5515,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z7150 u116 116),Z2611,Z2611⟩,⟨Z3758,(R Z7832 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z977 20),Z5691,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6783 u28 28) u80 80),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z7390 u104 104) u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5267 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),Z6080,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2254,Z6898,Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7578 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5403 u26 26) u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1566,(R Z6348 u80 80),Z1566,Z1566⟩,⟨Z2430,Z7061,Z2430,Z2430⟩,⟨Z3579,(R (R Z7743 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u12 Z770 12),Z5546,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,⟨Z2659,(R (R Z7200 u80 80) u116 116),Z2659,Z2659⟩,Z3806⟩,⟨⟨(R Z1070 u69 69),(R (R Z5733 u38 38) u102 102),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z6805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z7446 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5029,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,Z5831,Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z6841 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R (R Z7486 u80 80) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,(R (R Z5332 u26 26) u90 90),Z387,Z387⟩,⟨Z1385,Z6180,Z1385,Z1385⟩,⟨Z2297,(R Z6942 u80 80),Z2297,Z2297⟩,⟨Z3373,Z7615,Z3373,Z3373⟩⟩,⟨⟨(R Z646 u69 69),Z5437,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1594,(R Z6432 u104 104),Z1594,Z1594⟩,⟨Z2481,(R Z7090 u104 104),Z2481,Z2481⟩,⟨Z3645,(R Z7774 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5606 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6738 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u53 Z2732 53),(R (R Z7255 u28 28) u116 116),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5200 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z5974,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,(R Z6864 u104 104),Z2173,Z2173⟩,⟨(R (R Z3094 u28 28) u64 64),Z7518,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z473,(R (R Z5355 u26 26) u90 90),Z473,Z473⟩,⟨Z1447,Z6240,Z1447,Z1447⟩,⟨Z2344,(R Z6997 u28 28),Z2344,Z2344⟩,⟨Z3445,(R Z7683 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z684,Z5486,Z684,Z684⟩,⟨Z1633,(R Z6528 u116 116),Z1633,Z1633⟩,⟨Z2560,(R (R Z7132 u28 28) u104 104),Z2560,Z2560⟩,⟨Z3718,(R Z7809 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5657 u38 38) u102 102),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1833,Z6763,Z1833,Z1833⟩,⟨(R u53 Z2839 53),(R Z7299 u80 80),(R u53 Z2839 53),(R u53 Z2839 53)⟩,Z4930⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z5240,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1222,Z6028,Z1222,Z1222⟩,⟨(R u43 Z2213 43),(R Z6886 u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3199 126),Z7539,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z5377 u26 26) u90 90),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1499,(R Z6300 u80 80),Z1499,Z1499⟩,⟨(R u126 Z2390 126),(R Z7043 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z7716 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),Z5522,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z6596 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z7168 u116 116),Z2620,Z2620⟩,⟨Z3763,(R (R Z7846 u104 104) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z5709 u38 38) u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u53 Z1885 53),(R Z6789 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2935 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4953⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5291,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1359,Z6102,Z1359,Z1359⟩,⟨(R u12 Z2258 12),(R Z6915 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3257,(R Z7586 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z599,(R (R Z5411 u26 26) u90 90),Z599,Z599⟩,⟨Z1574,(R Z6362 u28 28),Z1574,Z1574⟩,⟨Z2441,(R Z7068 u80 80),Z2441,Z2441⟩,⟨Z3608,(R Z7751 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z782,Z5565,Z782,Z782⟩,⟨Z1758,(R Z6702 u116 116),Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z7211,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3830⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R (R Z5742 u38 38) u102 102),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),Z6809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4991 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5000,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,Z5768,Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z6816 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7461 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z6124,Z1369,Z1369⟩,⟨Z2279,Z6924,Z2279,Z2279⟩,⟨Z3263,(R (R Z7592 u28 28) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z625 u5 5),Z5423,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1581,Z6386,Z1581,Z1581⟩,⟨Z2451,(R Z7074 u80 80),Z2451,Z2451⟩,⟨Z3614,(R (R Z7757 u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z825 1),Z5586,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u102 102),(R Z6716 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u20 Z2670 20),Z7218,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5846,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6848,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7496 u104 104),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5339 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z6196 u28 28),Z1390,Z1390⟩,⟨(R Z2316 u61 61),(R Z6961 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3382,(R Z7630 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z652,Z5453,Z652,Z652⟩,⟨Z1601,(R Z6456 u28 28),Z1601,Z1601⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7097 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3670,(R (R Z7789 u104 104) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z909,Z5631,Z909,Z909⟩,⟨Z1822,Z6745,Z1822,Z1822⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7267 u104 104),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5211 u38 38) u102 102),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1169 71),(R Z5990 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,(R Z6869 u104 104),Z2185,Z2185⟩,⟨(R Z3120 u128 128),(R Z7524 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5362 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6260,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 Z2351 62),Z7009,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3456,(R Z7694 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z700 u80 80),Z5502,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6552 u28 28) u104 104),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2585,Z7138,Z2585,Z2585⟩,⟨Z3735,(R Z7823 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5667,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1838,Z6771,Z1838,Z1838⟩,⟨(R u120 Z2859 120),(R Z7353 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5253,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1235,Z6040,Z1235,Z1235⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6891 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u126 Z3208 126),(R (R Z7559 u104 104) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5392 u26 26) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1542 126),(R Z6324 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,(R Z7051 u116 116),Z2404,Z2404⟩,⟨Z3525,(R Z7735 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5534 u38 38) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z6636 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,(R Z7188 u80 80),Z2637,Z2637⟩,Z3782⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5716 u38 38) u102 102),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6795,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7419 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4968 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5005 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,Z5782,Z1106,Z1106⟩,⟨(R Z2052 u38 38),(R Z6829 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7469 u80 80) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5321 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,Z6144,Z1374,Z1374⟩,⟨(R Z2289 u107 107),(R Z6932 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3326,(R Z7596 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z631,Z5429,Z631,Z631⟩,⟨Z1585,Z6404,Z1585,Z1585⟩,⟨Z2458,(R (R Z7080 u80 80) u116 116),Z2458,Z2458⟩,⟨Z3619,(R Z7763 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),Z5596,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,(R Z6729 u116 116),Z1792,Z1792⟩,⟨Z2680,Z7223,Z2680,Z2680⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5056,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z5874,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,Z6856,Z2157,Z2157⟩,⟨(R u121 Z3055 121),Z7501,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5344 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R Z6216 u104 104),Z1427,Z1427⟩,⟨Z2322,Z6973,Z2322,Z2322⟩,⟨Z3388,(R Z7643 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z5462 u38 38) u102 102),Z657,Z657⟩,⟨Z1605,Z6472,Z1605,Z1605⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7107,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3696,(R Z7798 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5638,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1826,Z6751,Z1826,Z1826⟩,⟨(R u62 (R u53 Z2781 53) 62),Z7287,(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5227,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z6004,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2194 43),(R (R Z6876 u104 104) u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1485,(R Z6276 u104 104),Z1485,Z1485⟩,⟨(R u62 Z2364 62),(R Z7020 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3475,(R Z7700 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z704 u80 80),Z5511,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1659,(R Z6560 u28 28),Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R Z7143 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3742,(R Z7828 u116 116),Z3742,Z3742⟩⟩,⟨⟨(R u20 Z973 20),Z5686,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1853,(R Z6779 u80 80),Z1853,Z1853⟩,⟨(R u120 Z2908 120),(R Z7372 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5262 u38 38) u102 102),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u121 Z1277 121),(R Z6062 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6895,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3230,(R Z7566 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5398 u26 26) u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1554,(R Z6340 u80 80),Z1554,Z1554⟩,⟨(R u43 Z2418 43),(R Z7058 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3550,(R (R Z7739 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5540 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u38 38),(R Z6656 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2656,(R Z7195 u80 80),Z2656,Z2656⟩,Z3801⟩,⟨⟨(R Z1044 u5 5),(R (R Z5730 u38 38) u102 102),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u7 Z1984 7),Z6802,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z7440 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5011 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z5822,Z1114,Z1114⟩,⟨(R (R Z2056 u38 38) u56 56),Z6838,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5328 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,Z6172,Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6938 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3339,Z7601,Z3339,Z3339⟩⟩,⟨⟨Z638,Z5433,Z638,Z638⟩,⟨Z1590,Z6416,Z1590,Z1590⟩,⟨Z2472,Z7086,Z2472,Z2472⟩,⟨Z3641,(R (R Z7768 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5601 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u67 67),Z6734,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2687 u56 56),(R (R Z7252 u28 28) u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5196 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5964,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z6860,Z2164,Z2164⟩,⟨Z3071,(R Z7512 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R Z5351 u26 26) u90 90),Z440,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6228 u116 116),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R Z6990 u116 116),Z2334,Z2334⟩,⟨Z3439,Z7653,Z3439,Z3439⟩⟩,⟨⟨(R Z675 u30 30),Z5471,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,(R Z7803 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5653 u38 38) u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1830,(R Z6759 u104 104),Z1830,Z1830⟩,⟨(R u126 Z2816 126),(R Z7294 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4924⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5236 u38 38) u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1210,Z6020,Z1210,Z1210⟩,⟨(R u43 Z2209 43),(R Z6883 u116 116),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7535,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5374 u26 26) u90 90),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1496,Z6292,Z1496,Z1496⟩,⟨(R u126 Z2380 126),(R Z7038 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z7707 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),Z5516,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),(R Z7153 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3759,(R (R Z7835 u104 104) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u20 Z980 20),Z5696,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6785 u80 80),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7393 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5270,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,(R Z6084 u104 104),Z1341,Z1341⟩,⟨(R u12 Z2255 12),(R Z6899 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7579,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5406 u26 26) u90 90),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1568,Z6352,Z1568,Z1568⟩,⟨Z2431,(R Z7063 u104 104),Z2431,Z2431⟩,⟨Z3589,(R (R Z7746 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u12 Z771 12),Z5550,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1752,(R Z6680 u104 104),Z1752,Z1752⟩,⟨(R Z2660 u116 116),Z7202,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3823⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z5736 u38 38) u102 102),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),Z6806,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5034,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z5837,Z1125,Z1125⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6843 u28 28) u104 104),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7490,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5333 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,Z6184,Z1386,Z1386⟩,⟨Z2299,Z6946,Z2299,Z2299⟩,⟨Z3375,(R Z7616 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z647 u69 69),Z5438,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1595,Z6440,Z1595,Z1595⟩,⟨(R (R Z2501 u104 104) u128 128),Z7091,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3651,(R Z7777 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z859,(R (R Z5607 u38 38) u102 102),Z859,Z859⟩,⟨Z1818,Z6740,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7257,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5201 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5976,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z6865,Z2175,Z2175⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7520 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z484,(R (R Z5356 u26 26) u90 90),Z484,Z484⟩,⟨Z1458,Z6244,Z1458,Z1458⟩,⟨Z2345,(R Z6998 u28 28),Z2345,Z2345⟩,⟨Z3446,(R Z7688 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z687,Z5487,Z687,Z687⟩,⟨Z1634,(R Z6536 u28 28),Z1634,Z1634⟩,⟨Z2573,(R Z7133 u28 28),Z2573,Z2573⟩,⟨Z3719,(R (R Z7810 u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z958,(R (R Z5658 u38 38) u102 102),Z958,Z958⟩,⟨Z1834,(R Z6764 u80 80),Z1834,Z1834⟩,⟨(R Z2850 u56 56),(R Z7300 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4932⟩⟩,⟨⟨⟨Z284,Z5241,Z284,Z284⟩,⟨(R u120 Z1223 120),Z6029,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2214 43),Z6887,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3204 126),(R Z7541 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5380 u26 26) u90 90),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1530 126),(R Z6304 u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2393 126),Z7044,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R (R Z7725 u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z5525,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6600,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z7170 u116 116),Z2623,Z2623⟩,⟨Z3775,(R Z7849 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5710 u38 38) u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u53 Z1888 53),(R Z6790 u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2940 57),(R Z7407 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4955 u38 38) u102 102)⟩⟩,⟨⟨⟨Z334,Z5292,Z334,Z334⟩,⟨(R Z1363 u28 28),Z6104,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6918,Z2259,Z2259⟩,⟨(R Z3258 u128 128),(R Z7588 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z609,(R (R Z5417 u26 26) u90 90),Z609,Z609⟩,⟨Z1577,Z6368,Z1577,Z1577⟩,⟨Z2443,(R Z7069 u80 80),Z2443,Z2443⟩,⟨Z3609,(R (R Z7752 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z811,Z5567,Z811,Z811⟩,⟨(R Z1759 u102 102),(R Z6704 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2664 u116 116),(R Z7213 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3833⟩,⟨⟨Z1076,(R (R Z5745 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6811,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R (R Z7456 u80 80) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37164 ok37164)
