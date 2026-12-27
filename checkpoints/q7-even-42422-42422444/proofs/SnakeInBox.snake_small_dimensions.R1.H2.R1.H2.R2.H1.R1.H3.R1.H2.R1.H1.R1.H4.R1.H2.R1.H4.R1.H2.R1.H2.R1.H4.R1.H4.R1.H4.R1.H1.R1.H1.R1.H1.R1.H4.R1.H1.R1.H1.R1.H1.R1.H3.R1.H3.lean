import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116559775957003) (lf 90117) (lf 90117)) (node (lf 15302230181) (lf 15033794656) (lf 15302230181) (lf 15302230181)) (node (lf 1053962173398221003) (lf 8486511197877514797142) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 202317723713584) (lf 114360350015526) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112161730035853) (lf 1053952271081603083) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228243495) (lf 12214845494) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 882806691161735176) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 12416630936) (lf 126459138850916) (lf 12416630936) (lf 12416630936)) (node (lf 1558297154224275482) (lf 7674755338759085572108) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440961)) (node (node (lf 720662262378037388) (lf 1026943870812586080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 116560715825236) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 7674701303260138422298) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457393))) (node (node (node (lf 106663500726406) (lf 14630469643) (lf 106663500726406) (lf 106663500726406)) (node (lf 1035927981061849222) (lf 117660227829846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362968260804) (lf 9150593986731289870426) (lf 114362968260804) (lf 114362968260804)) (node (lf 811091) (lf 891813893100847152) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1080980466318344203) (lf 2214731789) (lf 2214731789)) (node (lf 7583703081) (lf 119860189937736) (lf 7583703081) (lf 7583703081)) (node (lf 5704933395) (lf 8781650052977196253192) (lf 5704933395) (lf 5704933395)) (node (lf 3293453) (lf 122059750096976) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 7527172385566955733016) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 918836590779400246) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034719) (lf 104463537258516) (lf 53332690034719) (lf 53332690034719)) (lf 3375437)) (node (node (lf 10805829787) (lf 14362001448) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 918844283602698312) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175112393) (lf 909828290536620064) (lf 16175112393) (lf 16175112393)) (lf 3219847))) (node (node (node (lf 1122439) (lf 102266796302390) (lf 1122439) (lf 1122439)) (node (lf 96218878664867) (lf 1117004869317623884) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 1080989263351119972) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 882809992917844030) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1053962166686400523) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 136353133035596) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 6272613637970259607564) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326231)) (node (node (lf 88520954929289) (lf 1008889887871205400) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 91269531746326) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359067)) (node (node (lf 10625756950164884619280) (lf 12483280936) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535120453641) (lf 8412679180088710447180) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 828753601907441700) (lf 131407411765419) (lf 131407411765419)) (lf 10201653272))) (node (node (node (lf 106507) (lf 117660227526742) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 125355869323364) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 828747002958528520) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130745) (lf 999907981276201030) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1080990363466727526) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 96766418878476) (lf 122609976631447) (lf 122609976631447)) (lf 3309863)) (node (node (lf 102815008792731) (lf 14631010394) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505183301) (lf 1116992771602710582) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 130851950936086) (lf 6778806339) (lf 6778806339)) (lf 3457381)) (node (node (lf 6644097059) (lf 1008923970718318632) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 8634040113371674230868) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 130852890460196) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1105960)))) (node (node (node (node (lf 155659) (lf 12214255627) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 16107536496) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388921925) (lf 8634103164865969160278) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974511) (lf 96768432144426) (lf 1974511) (lf 1974511))) (node (node (lf 1302673) (lf 109959619084299) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 14362820694) (lf 11879702695) (lf 11879702695)) (node (lf 123709085524113) (lf 12349145096) (lf 123709085524113) (lf 123709085524113)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513944) (lf 15301853284) (lf 16644513944) (lf 16644513944)) (node (lf 122610245066907) (lf 122055186694156) (lf 122610245066907) (lf 122610245066907)) (lf 3227973)) (node (node (lf 87971467526284) (lf 1080990364876013670) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026937276964839618) (lf 1117012566838542426) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 7674755346455666966554) (lf 16040911015) (lf 16040911015)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 128655344107626) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 9150666044325327929434) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 999900284157935664) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 116556688949259) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 128656283091016) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 6272568601973985820684) (lf 14698586323) (lf 14698586323)) (lf 3244303)) (node (node (lf 7896026202252887867526) (lf 8855337958876459368472) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015844192430) (lf 1008908583326974006) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 108861583835156) (lf 69825364451415) (lf 69825364451415)) (lf 3178833)) (node (node (lf 10671579287) (lf 15435874344) (lf 10671579287) (lf 10671579287)) (node (lf 127008023060679) (lf 9150593976835685220424) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355549855972) (lf 1071957877122252832) (lf 136355549855972) (lf 136355549855972)) (lf 3408255))) (node (node (node (lf 1122313) (lf 963870384875814966) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 1117010366875762774) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 9150666053121420951658) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 12752191550) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 119855223881739) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 14295908548) (lf 8781370831999322030092) (lf 14295908548) (lf 14295908548)) (lf 3244315)) (node (node (lf 101715631349909) (lf 1409180) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 8781442895090918227990) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 123705863938201) (lf 1053952271081603112) (lf 123705863938201) (lf 123705863938201)) (node (lf 1477224663142137864) (lf 9150566957436944203852) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15772237994) (lf 7305703376888051138596) (lf 15772237994) (lf 15772237994)) (lf 963853892201398296))) (node (node (node (lf 1155085) (lf 128655343566859) (lf 1155085) (lf 1155085)) (node (lf 96768634470564) (lf 131952939090032) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192777) (lf 87970057289736) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563640414) (lf 13960151120) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 128651317035019) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 125358956118106) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 936849886958714892) (lf 135804653068439) (lf 135804653068439)) (lf 3162411)) (node (node (lf 120409073885339) (lf 15704752234) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021381) (lf 1080973874214862920) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848542276) (lf 7305631313796454940698) (lf 195719848542276) (lf 195719848542276)) (lf 3457383)) (node (node (lf 11476983971) (lf 1080987063388209192) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 9150593983432754987092) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 855785095410728998) (lf 132507192090799) (lf 132507192090799)) (lf 116557292929064)))) (node (node (node (node (lf 548899) (lf 13690830855) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 900819992575541302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061920104516) (lf 8855491115348650704982) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194289) (lf 107763548586026) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 1080976069815566412) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 15436562534) (lf 12819226795) (lf 12819226795)) (node (lf 8855378520966094717072) (lf 8191210127429340741640) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211529) (lf 8191291226307494019142) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279848181766) (lf 125354526933016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 15436071014) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244826) (lf 82473304375316) (lf 122060489244826) (lf 122060489244826)) (lf 3260743)) (node (node (lf 4228128799) (lf 123156845821992) (lf 4228128799) (lf 4228128799)) (node (lf 56629748359235) (lf 123157785591904) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720617126) (lf 828752502127362080) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 15704342539) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 918844286689706056) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465223) (lf 8634112177562782056544) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7305793455477668479024) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1053959967663112203) (lf 5436219409) (lf 5436219409)) (node (lf 131953275027600) (lf 116561923440716) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134467) (lf 7010456379322219577356) (lf 14430134467) (lf 14430134467)) (lf 3195157)) (node (node (lf 18143619768341) (lf 8855355973274968883224) (lf 18143619768341) (lf 18143619768341)) (node (lf 860289795624386718) (lf 8633977046484216512566) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195679) (lf 130851816718356) (lf 123710025195679) (lf 123710025195679)) (lf 3375445)) (node (node (lf 14966579351) (lf 1032232) (lf 14966579351) (lf 14966579351)) (node (lf 7896134315035445444742) (lf 1117002667207360584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355549839560) (lf 8191210140623480274976) (lf 136355549839560) (lf 136355549839560)) (lf 83571943604235))) (node (node (node (lf 79791760533807327459983364) (lf 1035927978913873974) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 1080983768879988826) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 6272523563778688778248) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 909834889216999492) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 1053965467167572064) (lf 3422740499) (lf 3422740499)) (node (lf 11437260579116744491030) (lf 131955623329876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295793812) (lf 7010528436916257636364) (lf 14295793812) (lf 14295793812)) (lf 3244321)) (node (node (lf 720660063086346376) (lf 131952939335792) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161600707) (lf 981884782781349942) (lf 14161600707) (lf 14161600707)) (node (lf 193520556703776) (lf 999900282413105174) (lf 193520556703776) (lf 193520556703776)) (lf 3408225)) (node (node (lf 1008894837821505680) (lf 1026932871938015272) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027399367) (lf 9150611993433217990732) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574823) (lf 12349374500) (lf 69826572574823) (lf 69826572574823)) (lf 83571944439832))) (node (node (node (lf 1207006482449645572) (lf 918844280247222283) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 828753600028393480) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040049) (lf 15973417070) (lf 2040049) (lf 2040049))) (node (node (lf 86321931657363) (lf 136348502573176) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322647) (lf 136354072559706) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 7453340366678639755276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309867)) (node (node (lf 837756402579759250) (lf 1116992773615976502) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111478853827) (lf 963882482926272588) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369543845) (lf 8191120065332397817882) (lf 15369543845) (lf 15369543845)) (lf 3457387)) (node (node (lf 1351717) (lf 131949851967528) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 1053958869493825620) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317913796782) (lf 12349390886) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 126452897726504)))) (node (node (node (node (lf 1597575) (lf 14227767307) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1080963977670688822) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 1117010363788755030) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174948529) (lf 122057199960106) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695919) (lf 981901273039798283) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1523838) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 114358336749576) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765))) (node (node (lf 100615985504407) (lf 136349643374616) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816283967642) (lf 136355548954736) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 828759098391920660) (lf 1826911) (lf 1826911)) (lf 3457353)) (node (node (lf 6375596059) (lf 1523752) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1117021362931564650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 828759099197227040) (lf 16712081639) (lf 16712081639)) (lf 3473785))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 1342097980609806346) (lf 109962706534472) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6375989323) (lf 8855491120846208843872) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 111062486171696) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 117656804900950) (lf 14026940557) (lf 14026940557)) (node (lf 3691405331) (lf 125358016593996) (lf 3691405331) (lf 3691405331)) (node (lf 8043744303020015894674) (lf 7674539165976971395084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211543)) (node (node (lf 1261025489527685140) (lf 963853891597418520) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 401441) (lf 7822338321638029361206) (lf 401441) (lf 401441)) (node (lf 122610245099679) (lf 7010483406417541988374) (lf 122610245099679) (lf 122610245099679)) (lf 3490133)) (node (node (lf 6509830175) (lf 1008906378532012072) (lf 6509830175) (lf 6509830175)) (node (lf 8486466157489704943750) (lf 8855392030659290234956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098538) (lf 8781541979780278698016) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136348502523915))) (node (node (node (lf 900803498022609030) (lf 100064618856502) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1053944579064430763) (lf 1035951071141085280) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1712209) (lf 6124994647185017716744) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 1071964475802632260) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 123154363039840) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 123159664394326) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672326) (lf 93467883945996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162407)) (node (node (lf 828750302635262088) (lf 13423050824) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 55530236715075) (lf 9150620988537844842550) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101206689) (lf 108861718052886) (lf 15101206689) (lf 15101206689)) (lf 3514795)) (node (node (lf 2617548835) (lf 1008922871206674472) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1080976069211586636) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574767) (lf 108862657576996) (lf 69826572574767) (lf 69826572574767)) (lf 100066028216374))) (node (node (node (lf 112711552966797) (lf 1008916276754251848) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 828759097586614280) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 111063425695806) (lf 3162371) (lf 3162371))) (node (node (lf 85772108734610) (lf 94568200863768) (lf 85772108734610) (lf 85772108734610)) (node (lf 9076626847213796245654) (lf 128657893703776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 8781532961585907662860) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 88521223397525) (lf 1008918477186793548) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 1080976073238118476) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 891813891624452122) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 125905692565667) (lf 13691617356) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 8486484176279750525014) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 7305793449980110340134) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1409031))))) (node (node (node (node (node (lf 155653) (lf 117659288002646) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 15302230116) (lf 1368103) (lf 1368103)) (node (lf 1053962173263995074) (lf 8855446079352376918102) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1657386792661942320) (lf 122056931524646) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253969) (lf 1080973870792310856) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 13423296584) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 891813890416492552) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 12483493912) (lf 30238247673875) (lf 30238247673875)) (node (lf 16644513974) (lf 128658162139236) (lf 16644513974) (lf 16644513974)) (node (lf 1558297154224209946) (lf 8191264172823892541452) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522881)) (node (node (lf 87971467575444) (lf 1080987066341130336) (lf 87971467575444) (lf 87971467575444)) (node (lf 954875284611965122) (lf 1080981570796257366) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13208400242012120989734) (lf 104463939911706) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3482023))) (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 119859251085402) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936861435992506508) (lf 1026940570264436826) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 909828291610361904) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 123158724870216) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 81373255860236) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 130855843250256) (lf 3326221) (lf 3326221))) (node (node (lf 118209782210711) (lf 7822320290746845429784) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 954865387798429750) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 7305793440084505690132) (lf 69825498701911) (lf 69825498701911)) (lf 3391821)) (node (node (lf 10805829783) (lf 14630469672) (lf 10805829783) (lf 10805829783)) (node (lf 118210990497987) (lf 8486457146985404858440) (lf 118210990497987) (lf 118210990497987)) (node (lf 16711983305) (lf 936849888300892192) (lf 16711983305) (lf 16711983305)) (lf 3416479))) (node (node (node (lf 1237127) (lf 900819990092513334) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 112161729790028) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 9150639029324633423974) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 891817192172601406) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1080983764853276683) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 13691240524) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 828750301761896460) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490073)) (node (node (lf 101715631349911) (lf 1277992) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033746499) (lf 954863185017077814) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 828759098526138390) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391835)) (node (node (lf 88521357631641) (lf 918844280247222312) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535120437257) (lf 8634040108973627719756) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973834954) (lf 7305658340891777351716) (lf 15973834954) (lf 15973834954)) (lf 900803497418096664))) (node (node (node (lf 221195) (lf 119859250413579) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1117019162968784998) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 84671522357256) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130745) (lf 936859785516154954) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 136353804124246) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 855785093665898508) (lf 118211661586583) (lf 118211661586583)) (lf 3375401)) (node (node (lf 120407194837147) (lf 15033663584) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042054213) (lf 918844287629230152) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 6272613645666841002010) (lf 6778806307) (lf 6778806307)) (lf 3506533)) (node (node (lf 11208532131) (lf 117656200593448) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 9150548947436481200212) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361578709332299202606) (lf 828759099599880230) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100064618266664)))) (node (node (node (node (lf 548875) (lf 1523847) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 16644407416) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1026938371241181270) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194321) (lf 855785095679164458) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433745) (lf 981896874993221643) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 14631256154) (lf 12819243183) (lf 12819243183)) (node (lf 132505178546321) (lf 999900281473581064) (lf 132505178546321) (lf 132505178546321)) (node (lf 3547567) (lf 8781650085962545086532) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 128658296356966) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 130851279847436) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 1302559) (lf 1409064) (lf 1302559) (lf 1302559)) (node (lf 1026937276964864197) (lf 119859250708570) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577781959) (lf 114359544709146) (lf 16577781959) (lf 16577781959)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 15435874315) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 131953878990960) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968211596) (lf 1080983765792981082) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 1071957878195994672) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 981902375571374166) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 131954818023496) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (lf 3260687)) (node (node (lf 7896026205551489900678) (lf 7822338305145354944536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015844192414) (lf 1026922981836488758) (lf 105015844192414) (lf 105015844192414)) (node (lf 105784551419033653416149022) (lf 8781541973183208931348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244369)) (node (node (lf 12819095707) (lf 15704342568) (lf 12819095707) (lf 12819095707)) (node (lf 118211393151171) (lf 9150611991234194735176) (lf 118211393151171) (lf 118211393151171)) (node (lf 131956832239816) (lf 7305766425083811184672) (lf 131956832239816) (lf 131956832239816)) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 1008906381149601846) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167038635) (lf 117659287928918) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 1080992561886003306) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 999903583229689918) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 1026943869403299936) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 125358553464916) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295908500) (lf 90169349013516) (lf 14295908500) (lf 14295908500)) (lf 3277083)) (node (node (lf 101715094446217) (lf 12483657884) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 9150548930943806783542) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818512) (lf 855785094336987158) (lf 193520556818512) (lf 193520556818512)) (lf 3277151)) (node (node (lf 123705863938193) (lf 1117002666804314152) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912455614661) (lf 8634085144969901506636) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999)) (lf 1035911486239457304))) (node (node (node (lf 1206973497100812292) (lf 131953878499339) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 96768634470540) (lf 12483739702) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750363153) (lf 828752500516749320) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563640382) (lf 999913478834339920) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 126458467762266) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 12349177868) (lf 135804116066455) (lf 135804116066455)) (lf 3195179)) (node (node (lf 102815008776339) (lf 16107405424) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926090784102505085681668) (lf 1117002671233892424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542244) (lf 828755800259641370) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 12013854883) (lf 1080990361923141672) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8634103163766457532500) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994831) (lf 882806693175001126) (lf 131407411994831) (lf 131407411994831)) (lf 117656804573224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691314252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 918834391085056054) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 9150639020528540401750) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1974481) (lf 108863060230186) (lf 1974481) (lf 1974481))) (node (node (lf 1695879) (lf 1080976068271767563) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 15704997994) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 107761266884616) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227913) (lf 8781587036667273412678) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 126454038577176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 131957099724906) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060489179290) (lf 828750302298767380) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 6375612447) (lf 126455380754472) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 125356808847460) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128805) (lf 90170691190816) (lf 16175128805) (lf 16175128805)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 16107233392) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508168) (lf 954873083708735560) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6376005711) (lf 8855473106447699329120) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7674728336952530599984) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1080981567373705302) (lf 9731940489) (lf 9731940489)) (node (lf 131953275011216) (lf 117661435084876) (lf 131953275011216) (lf 131953275011216)) (node (lf 14430134419) (lf 7231817308207136849932) (lf 14430134419) (lf 14430134419)) (lf 3227925)) (node (node (lf 13745439023113) (lf 8412670144302153367576) (lf 13745439023113) (lf 13745439023113)) (node (lf 516145) (lf 8855337975369133785142) (lf 516145) (lf 516145)) (node (lf 123710025162959) (lf 5903651740395191353366) (lf 123710025162959) (lf 123710025162959)) (lf 3391829)) (node (node (lf 14966841503) (lf 102266795638824) (lf 14966841503) (lf 14966841503)) (node (lf 8486430125394151096454) (lf 8043735291414593568844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 107762877497376) (lf 1925227) (lf 1925227)) (lf 117656804573195))) (node (node (node (lf 79791760605864921497911300) (lf 1053942375476805643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 1117012565899018330) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 7453115184498247565320) (lf 16040714439) (lf 16040714439)) (node (lf 1117028512710705334) (lf 936856486981271620) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5570224147) (lf 1053965465221333003) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 136353669906516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 7305676342096147333132) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 828750302635278484) (lf 136350985846904) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 7305766419586253045782) (lf 15101321425) (lf 15101321425)) (lf 3440993)) (node (node (lf 1008894837821472912) (lf 1053954470104891432) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512009) (lf 1026932873683042380) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897103) (lf 999900283352629284) (lf 62129856897103) (lf 62129856897103)) (lf 1277959))) (node (node (node (lf 95118293082253) (lf 954873081225707592) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (node (lf 114912858317001) (lf 7305658325498614562824) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040033) (lf 7674728344649111994430) (lf 2040033) (lf 2040033))) (node (node (lf 117108257235091) (lf 10470227992) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 14630764634) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 104463000387596) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211569)) (node (node (lf 981871590655615122) (lf 125356809093220) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907571876035) (lf 981896881435787340) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369535652) (lf 828759098794573850) (lf 15369535652) (lf 15369535652)) (lf 3506539)) (node (node (lf 55528088969251) (lf 12215222326) (lf 55528088969251) (lf 55528088969251)) (node (lf 129207314784459) (lf 1117009264277127252) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 999900283486847014) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 131950455947304)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 109963646435400) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 8412724223781565628506) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 130853293113386) (lf 974947) (lf 974947))) (node (node (lf 927837191354318982) (lf 1008922873824018516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 8191291192222633558024) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 8191291228506517274698) (lf 3195149) (lf 3195149))) (node (node (lf 118208171548823) (lf 10201579544) (lf 118208171548823) (lf 118208171548823)) (node (lf 855786745484361882) (lf 16107159664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 96766955749396) (lf 53332690034775) (lf 53332690034775)) (lf 3490121)) (node (node (lf 4228112407) (lf 13422362664) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 136351925125240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128777) (lf 7305703374689027883040) (lf 16175128777) (lf 16175128777)) (lf 3506553))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 981896880496263244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 9150639026026098540640) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 114361021104176) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 117656200593419) (lf 10805715081) (lf 10805715081)) (node (lf 1378131176212152338) (lf 126457528238156) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1744981) (lf 8191048000041778364428) (lf 1744981) (lf 1744981)) (lf 3227927)) (node (node (lf 88520954929301) (lf 8265123213309972791320) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926021586976) (lf 8043699250522946633782) (lf 175926021586976) (lf 175926021586976)) (node (lf 1008928926708973774) (lf 87970996813846) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359063)) (node (node (lf 53328528744465) (lf 1116992771199516712) (lf 53328528744465) (lf 53328528744465)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 114359947362336) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060728843))) (node (node (node (lf 109960827576454) (lf 109963646132296) (lf 109960827576454) (lf 109960827576454)) (node (lf 1053944578930204834) (lf 1080987067414872160) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843434573) (lf 6272568599774962565128) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924214) (lf 909835988728627270) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013707411) (lf 123153758814219) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 125358687682646) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 8191120057635816423436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211559)) (node (node (lf 1269787) (lf 13691486284) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 1035927978309894198) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709957996704) (lf 8191246163922941165590) (lf 123709957996704) (lf 123709957996704)) (lf 3375461)) (node (node (lf 2885984291) (lf 1026937269984591912) (lf 2885984291) (lf 2885984291)) (node (lf 14027399305) (lf 1117004866230616140) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324327) (lf 114360215797796) (lf 69826438324327) (lf 69826438324327)) (lf 116558702215179))) (node (node (node (lf 94568470151309) (lf 1008916274136809483) (lf 94568470151309) (lf 94568470151309)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 7305703361494888349704) (lf 132505178595529) (lf 132505178595529)) (node (lf 3187075) (lf 114361960628286) (lf 3187075) (lf 3187075))) (node (node (lf 116558434312338) (lf 10200875032) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905995) (lf 108861046964236) (lf 52232909905995) (lf 52232909905995)) (lf 3522871)) (node (node (lf 88521223397517) (lf 1053954473460580428) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747322053) (lf 1117004870257147980) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427854647335) (lf 936849887898239002) (lf 65427854647335) (lf 65427854647335)) (lf 3375473)) (node (node (lf 11544076450) (lf 14228488276) (lf 11544076450) (lf 11544076450)) (node (lf 129207314768067) (lf 8855419057754612645974) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 7674728331454972461094) (lf 1974385) (lf 1974385)) (lf 1409159))))) (node (node (node (node (node (lf 286725) (lf 11543830654) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 15436447846) (lf 56627600613411) (lf 56627600613411)) (node (lf 1053962173398212802) (lf 9150593984532266614870) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792661942320) (lf 130853024677926) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81605370723245044590002182) (lf 1117002667811340360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 13691732044) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 909828288926007304) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 114362363281476) (lf 3350935) (lf 3350935))) (node (node (lf 47830433718291) (lf 109961363914776) (lf 47830433718291) (lf 47830433718291)) (node (lf 136351858475160) (lf 131956697071716) (lf 136351858475160) (lf 136351858475160)) (node (lf 1558295504352788506) (lf 8781559983183671934988) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3547567)) (node (node (lf 87971467575436) (lf 1117015863360159840) (lf 87971467575436) (lf 87971467575436)) (node (lf 1026932878649893058) (lf 1117010367815286870) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 108861986488346) (lf 16577847527) (lf 16577847527)) (lf 3506545))) (node (node (node (lf 1409359877) (lf 15301927012) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 123157785968736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 9150621008329054142554) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 936849889374634032) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 116556688949255) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 125357748158536) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586579) (lf 5682272791614206427148) (lf 6107586579) (lf 6107586579)) (node (lf 3162383) (lf 8781650092559614853200) (lf 3162383) (lf 3162383))) (node (node (lf 6715326495144419672198) (lf 8265042148516679974936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911309487) (lf 963872587053187126) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 107762072190996) (lf 69825498701903) (lf 69825498701903)) (lf 3457357)) (node (node (lf 12819112095) (lf 15033172008) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 9150539933640156676168) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712081609) (lf 12349341728) (lf 16712081609) (lf 16712081609)) (lf 3359103))) (node (node (node (lf 1368199) (lf 918834384642424839) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 981902378054402134) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 9150666050922397696102) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 909831590682116158) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1117012563415990362) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (node (lf 186922681532436) (lf 7453205258689818394636) (lf 186922681532436) (lf 186922681532436)) (lf 3162395)) (node (node (lf 101715094462601) (lf 123155772080168) (lf 101715094462601) (lf 101715094462601)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 1004422578034032798) (lf 7305703369191469744150) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440987)) (node (node (lf 123705863954589) (lf 954873077803057192) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477224663142154308) (lf 8855401037858544992332) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15973834922) (lf 91270471270436) (lf 15973834922) (lf 15973834922)) (lf 918817895927611416))) (node (node (node (lf 352267) (lf 123157785665632) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 126455380951142) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 6272613635771236352008) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039993) (lf 13557497930) (lf 2039993) (lf 2039993))) (node (node (lf 12013756563) (lf 126452897923174) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 14362329174) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 882806691430170636) (lf 135804653068487) (lf 135804653068487)) (lf 3457321)) (node (node (lf 102814874558611) (lf 15302099044) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 963880283903017032) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 828750302701420570) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 11476967587) (lf 1008926169741606952) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8265123246295321624660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090855) (lf 7305703377987562766374) (lf 132507192090855) (lf 132507192090855)) (lf 109960223064104)))) (node (node (node (node (lf 286739) (lf 1523723) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1409150) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 9150621006130030886998) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 12349423658) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695889) (lf 1008918473160097803) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 15033909344) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966728) (lf 1071957875511640072) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3383707) (lf 8781560015069509140550) (lf 3383707) (lf 3383707))) (node (node (lf 84023517438318590189256710) (lf 119856968712216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 131956831289446) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 8781650055176219508748) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 2214846491) (lf 117659287601192) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1035951072080609376) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 122056126218266) (lf 16577781927) (lf 16577781927)) (lf 3424627))) (node (node (node (lf 2483134469) (lf 15704342535) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 136351925502072) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1117012562812010586) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305766433879904206896) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1008923970718318603) (lf 3288604689) (lf 3288604689)) (node (lf 131953275027628) (lf 136352864600136) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916691) (lf 82472767504396) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 7896026205551422750854) (lf 8265060162915189489688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015844126878) (lf 1035930181091246134) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025195735) (lf 114359142055956) (lf 123710025195735) (lf 123710025195735)) (lf 3293521)) (node (node (lf 14966579355) (lf 16107044904) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 9150666034429723279432) (lf 127008023044291) (lf 127008023044291)) (node (lf 136354878750920) (lf 7674701306558673305632) (lf 136354878750920) (lf 136354878750920)) (lf 3473791))) (node (node (node (lf 40134926082057) (lf 1008906378532012043) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649251) (lf 1026940573351444570) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 1117021358905032810) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 1071961177267748926) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 126458065109076) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 91268860657676) (lf 117112082825364) (lf 117112082825364)) (lf 3293467)) (node (node (lf 101715631349897) (lf 109962706780232) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161584323) (lf 8855419040162426601526) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818464) (lf 936849887629803542) (lf 193520556818464) (lf 193520556818464)) (lf 3318163)) (node (node (lf 725166411895472272) (lf 954875276826345512) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13490512069) (lf 8855446073854818779212) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 855785095276511268) (lf 62129856929895) (lf 62129856929895)) (lf 1080947482513244184))) (node (node (node (lf 9887797105876965343236) (lf 12483354750) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119165653132) (lf 109963377180726) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553901283135817486237712) (lf 7305649318299359805448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884563509310) (lf 1071971072872398928) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1243006692703223812) (lf 131950456062064) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 999900281742016524) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244331)) (node (node (lf 120409073901723) (lf 16644276344) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681079912863791333380) (lf 109963646058568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 7305676349792728727578) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391851)) (node (node (lf 12013887651) (lf 1080992560946429992) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 9150611997831264501844) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994799) (lf 891813892429758502) (lf 131407411994799) (lf 131407411994799)) (lf 123154362794024)))) (node (node (node (node (lf 1204359) (lf 13690830859) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1008906383632629814) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495237412451287052) (lf 1053959969005453398) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974449) (lf 8191264189316566958122) (lf 1974449) (lf 1974449))) (node (node (lf 1433759) (lf 112158642372619) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 16107651184) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 108860778528776) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260681) (lf 122059079008326) (lf 3260681) (lf 3260681))) (node (node (lf 100615582834835) (lf 128653061865496) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454618) (lf 136355146301546) (lf 104466155454618) (lf 104466155454618)) (node (lf 120410617757850) (lf 7305631310497920057364) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 2080595991) (lf 11543756840) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 1117019163908309094) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999717) (lf 828753601639006240) (lf 16711999717) (lf 16711999717)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 16107044875) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732491784) (lf 981894681473007688) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 9150621011627589025888) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 107763951239216) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1080981565829988363) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (lf 3277077)) (node (node (lf 18143619768329) (lf 8043744270026546003992) (lf 18143619768329) (lf 18143619768329)) (node (lf 516129) (lf 9150485880549023481910) (lf 516129) (lf 516129)) (node (lf 123710025162911) (lf 7010456384819777716246) (lf 123710025162911) (lf 123710025162911)) (lf 3424597)) (node (node (lf 8191210140627843104918) (lf 963870381587218472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466154191170060422) (lf 8412670172889455689804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076604459) (lf 108862389141536) (lf 61030076604459) (lf 61030076604459)) (lf 123154362793995))) (node (node (node (lf 110511187435657) (lf 1080963975187660854) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199746654370) (lf 119858311184474) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 13154844740) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 1080987063388209163) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 14228111444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 47834326425623) (lf 7453250294686092181516) (lf 47834326425623) (lf 47834326425623)) (lf 3195173)) (node (node (lf 828746454143238280) (lf 12215091254) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 945866985711370435) (lf 9150593966940080570422) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123710025113761) (lf 104463671476246) (lf 123710025113761) (lf 123710025113761)) (lf 3473761)) (node (node (lf 1008894837687255184) (lf 1080976068271767592) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027399365) (lf 1035940072937799756) (lf 14027399365) (lf 14027399365)) (node (lf 62129856897071) (lf 104464611000356) (lf 62129856897071) (lf 62129856897071)) (lf 1278087))) (node (node (node (lf 112710479126669) (lf 963880280480464968) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 91268592222216) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974497) (lf 107764890763326) (lf 1974497) (lf 1974497))) (node (node (lf 117108525670547) (lf 1026906487148806168) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 125359358771296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 7674728317161321299980) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309875)) (node (node (lf 981886983952629915) (lf 136351925371000) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117111747289283) (lf 1008918479200059468) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 96767358402586) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 1315073083908046852) (lf 1523884) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120410416439491) (lf 8265123247394833252438) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317913600174) (lf 7231979452087373643814) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 136348502523944)))) (node (node (node (node (lf 1597587) (lf 14362001419) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 112162669690956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 8486511200076538052698) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 855785096081817648) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1026937269984591883) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 122054918258696) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 122059347443786) (lf 3244301) (lf 3244301))) (node (node (lf 118209782161559) (lf 837769596450029592) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 16644030584) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 855785094202769428) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 6375596055) (lf 13690830888) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 8265060189303468556360) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711999689) (lf 96767761055776) (lf 16711999689) (lf 16711999689)) (lf 3539321))) (node (node (node (lf 319495) (lf 1106046) (lf 319495) (lf 319495)) (node (lf 1342130965958639626) (lf 1008918478260535372) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6375989319) (lf 1080987064327864416) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 122057602613296) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 1008926169741606923) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 128656551526476) (lf 12550856883) (lf 12550856883)) (node (lf 186922681647172) (lf 8781343810401557757964) (lf 186922681647172) (lf 186922681647172)) (lf 3277079)) (node (node (lf 84122774184073) (lf 981868290106933272) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 8486421108292781178934) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 90170020102166) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424599)) (node (node (lf 6509830169) (lf 116560715481128) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453701) (lf 954875279644983372) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 122056528871456) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85772108619800))) (node (node (node (lf 109961364447366) (lf 112162668904459) (lf 109961364447366) (lf 109961364447366)) (node (lf 1053944579064422562) (lf 1117015864433901664) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412361) (lf 82472499068936) (lf 53331750412361) (lf 53331750412361)) (node (lf 3080313) (lf 936857586492899398) (lf 3080313) (lf 3080313))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 126458199326806) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419007622332438) (lf 8781415867995595816972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943)) (node (node (lf 1270031589404983306) (lf 14228357204) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 55531042021443) (lf 9150666024534118629430) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 114359276273686) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 2886000675) (lf 1053958868151468072) (lf 2886000675) (lf 2886000675)) (node (lf 936859236700815496) (lf 8043744303011894837332) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324303) (lf 8191291207615796346916) (lf 69826438324303) (lf 69826438324303)) (lf 117658214260822))) (node (node (node (lf 112160656195725) (lf 1035937874518523976) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228243499) (lf 131953610063926) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 96766150443016) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 122058542137406) (lf 3195139) (lf 3195139))) (node (node (lf 116558702747794) (lf 11543969816) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 8191246158425383026700) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 86322065875085) (lf 1080976071224852556) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840344261) (lf 112162669314124) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012121219142) (lf 12349292570) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408241)) (node (node (lf 125355869642914) (lf 14362706006) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300482) (lf 9150566962934502342742) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 107763280150566) (lf 62129856716849) (lf 62129856716849)) (lf 1409035))))) (node (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 15704883306) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1008923972731666518) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 7305703380186586021930) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187975) (lf 109960223506504) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 14228602964) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 936849886690279432) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 122058944790596) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 112160387203096) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475160) (lf 136354743648356) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066955) (lf 114358605185036) (lf 122610245066955) (lf 122610245066955)) (lf 3195205)) (node (node (lf 86321998758028) (lf 125354795581540) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276696404162) (lf 117660227453014) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 8781541976481743814682) (lf 16040911047) (lf 16040911047)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 15301640203) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 126456320852070) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968260748) (lf 1035947769519194202) (lf 114362968260748) (lf 114362968260748)) (node (lf 1666396739890462770) (lf 12349472816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 116557293273172) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 126457259802696) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 6124994649384040972300) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 130856782774366) (lf 3211535) (lf 3211535))) (node (node (lf 7895918115861830975622) (lf 8412616101106624823320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911309471) (lf 981886985562701878) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701855) (lf 8781532965983954173972) (lf 69825498701855) (lf 69825498701855)) (lf 3490125)) (node (node (lf 14966595743) (lf 15301640232) (lf 14966595743) (lf 14966595743)) (node (lf 118211393167559) (lf 9150566955237920948296) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664420122824) (lf 999900283084193824) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3383707))) (node (node (node (lf 1630343) (lf 918834384642424843) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1080981569856733270) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 1117019159881777254) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 936853188446388286) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 119855828156506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 837769598262853778) (lf 119860995244116) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 87970325725196) (lf 117112149942421) (lf 117112149942421)) (lf 3195163)) (node (node (lf 88520954912905) (lf 136349911810088) (lf 88520954912905) (lf 88520954912905)) (node (lf 6644359235) (lf 8412679167994082541622) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 96767089967126) (lf 1843297) (lf 1843297)) (lf 3473755)) (node (node (lf 88521223381137) (lf 1026930672914726952) (lf 88521223381137) (lf 88521223381137)) (node (lf 1477220814650114056) (lf 9150548943038434689100) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130857655943338) (lf 828759099465662500) (lf 130857655943338) (lf 130857655943338)) (lf 954846692946640920))) (node (node (node (lf 614411) (lf 125356808634379) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 1117021361992040554) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418129) (lf 828750301493461000) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438225983) (lf 999910180299456586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 1080992560946429963) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 123159932829786) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 909828289194442764) (lf 122609976533143) (lf 122609976533143)) (lf 3522857)) (node (node (lf 120407060603027) (lf 15436316774) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505150469) (lf 981894682412531784) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 7010483408616565243930) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 12013838499) (lf 1117012562409111592) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150566961834990714964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 96768163708966) (lf 132507192090831) (lf 132507192090831)) (lf 112159246352424)))) (node (node (node (node (lf 548883) (lf 13422878792) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 102266796605494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1035945570495938646) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194321) (lf 999900283755282474) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302663) (lf 1053954470104891403) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 15302344804) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 104462731952136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 114362497499206) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546404981246148614) (lf 123155503644696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 136354877866086) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244874) (lf 828744804740546580) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 2214846487) (lf 119858310889512) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 1053965470590124128) (lf 47833655337027) (lf 47833655337027)) (node (lf 15503777959) (lf 130852219371546) (lf 15503777959) (lf 15503777959)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 15704580202) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508196) (lf 12483657854) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436465227) (lf 1026943868799320160) (lf 5436465227) (lf 5436465227)) (node (lf 16510501042) (lf 104465416306736) (lf 16510501042) (lf 16510501042))) (node (node (lf 5436088337) (lf 1035945571099918422) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328720) (lf 13422805064) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 6272586616372495335436) (lf 14698602707) (lf 14698602707)) (lf 3326223)) (node (node (lf 1253401) (lf 8412634115505134338072) (lf 1253401) (lf 1253401)) (node (lf 105015575691422) (lf 1116994974384062518) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195727) (lf 122055723565076) (lf 123710025195727) (lf 123710025195727)) (lf 3342673)) (node (node (lf 12819095703) (lf 16643981352) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 1080973870188331080) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549855944) (lf 104464342564896) (lf 136355549855944) (lf 136355549855944)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 1026920777309929483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361715875) (lf 1053962171115716698) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 1117024657439916144) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 891820490707484740) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 128657088397396) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112082825364) (lf 8191102043237306908684) (lf 117112082825364) (lf 117112082825364)) (lf 3178785)) (node (node (lf 6789122479188201341064) (lf 116559776546900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 12349259798) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375457)) (node (node (lf 1008894837821505688) (lf 1008918473160097832) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 110514274869385) (lf 9150593979034708475980) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574827) (lf 936849888569327652) (lf 69826572574827) (lf 69826572574827)) (lf 1116976279532273688))) (node (node (node (lf 1207006482650996746) (lf 918844284206678088) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 96768634421388) (lf 112162400469046) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901350691461298487312) (lf 90169080578056) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1720444884026638398) (lf 14899675230) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10182981044251920580612) (lf 131949851967499) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322663) (lf 131956025983066) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 1071957875780075532) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260715)) (node (node (lf 120409073868947) (lf 1278078) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 954875283671515212) (lf 112713432342723) (lf 112713432342723)) (node (lf 195719848296484) (lf 7674611231267590848538) (lf 195719848296484) (lf 195719848296484)) (lf 3441003)) (node (node (lf 801734203301724323) (lf 128651317035048) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 120410282221763) (lf 8634112170965712289876) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317913796814) (lf 936849888703545382) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 125353386082344)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 1053942379906416694) (lf 127005338427555) (lf 127005338427555)) (node (lf 1495239061920055308) (lf 1080981566769725526) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16174948529) (lf 114360618450986) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695903) (lf 963886874261880843) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 16644522104) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609772716176) (lf 111059801817096) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293449) (lf 130855172161606) (lf 3293449) (lf 3293449))) (node (node (lf 118207768879251) (lf 131951596797976) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155389082) (lf 15704506474) (lf 104466155389082) (lf 104466155389082)) (node (lf 999919527894007962) (lf 87970862596116) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424585)) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 126456320475238) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504023753) (lf 91270202834976) (lf 15504023753) (lf 15504023753)) (lf 3449251))) (node (node (node (lf 1105927) (lf 16643981319) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008916279237279816) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1035951068054077536) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 108863462883376) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1117010364392734806) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 123158993305676) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (lf 3162391)) (node (node (lf 18143619751945) (lf 8265105198911463276568) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228259873) (lf 900819989488533558) (lf 4228259873) (lf 4228259873)) (node (lf 122610245099727) (lf 828750302432985110) (lf 122610245099727) (lf 122610245099727)) (lf 3473749)) (node (node (lf 1318945) (lf 981884780365135912) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093574) (lf 8634031101774372962380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098570) (lf 8191246169420499304480) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 131950455947275))) (node (node (node (lf 83572548509830) (lf 1080963973643681803) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053937981860438178) (lf 1026943871886327904) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8781650092566125297862) (lf 81372987424776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25233924214) (lf 999906881764573252) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 119861129461846) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232641372183) (lf 7674611223571009454092) (lf 52232641372183) (lf 52232641372183)) (lf 3227941)) (node (node (lf 828750302635278472) (lf 1523868) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1613893) (lf 1026920779055136822) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 107762206408726) (lf 15101321377) (lf 15101321377)) (lf 3490145)) (node (node (lf 1335331) (lf 1117004865827602472) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 1053954471447314508) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574799) (lf 7674728330355460833316) (lf 69826572574799) (lf 69826572574799)) (lf 1277963))) (node (node (node (lf 112711552868493) (lf 981894678989979720) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 93467615510536) (lf 132505178595533) (lf 132505178595533)) (node (lf 16644964576) (lf 108864402407486) (lf 16644964576) (lf 16644964576))) (node (node (lf 117108525703317) (lf 1116978479696379928) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 107761535320076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359031)) (node (node (lf 981886983952621714) (lf 1008916278163537992) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125907840311491) (lf 1035940076964331596) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 855785094605422618) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 10773348921001831055364) (lf 13423181896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509461699) (lf 8412697199984778100822) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317645164718) (lf 104464745218086) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9060728872)))) (node (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 116560716202068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 882806693846089776) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1080980467862077524) (lf 1140957193) (lf 1140957193)) (node (lf 7583703087) (lf 117661166649416) (lf 7583703087) (lf 7583703087)) (node (lf 5704933443) (lf 130851011411976) (lf 5704933443) (lf 5704933443)) (node (lf 3260685) (lf 130855440597066) (lf 3260685) (lf 3260685))) (node (node (lf 118208171532435) (lf 102264782962712) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 900822192269885494) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 12349243412) (lf 69825498701915) (lf 69825498701915)) (lf 3244363)) (node (node (lf 6375858207) (lf 14227767336) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 9150503904843137646664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081637) (lf 855785095008075808) (lf 16712081637) (lf 16712081637)) (lf 3187075))) (node (node (node (lf 581639) (lf 1032203) (lf 581639) (lf 581639)) (node (lf 10994736874783047434250) (lf 1080976072298594380) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731143) (lf 1117015861346893920) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 130853695766576) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 1026940568519524363) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 131955086458956) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647124) (lf 6125039685380314759180) (lf 186922681647124) (lf 186922681647124)) (lf 3293463)) (node (node (lf 101715094462613) (lf 8855446045267516456984) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973726) (lf 7305658333195195957270) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490135)) (node (node (lf 6509830161) (lf 119859250413608) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 8043744298613848326220) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 130852622024736) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 83571943735320))) (node (node (node (lf 900803498022609030) (lf 116560715481099) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292645) (lf 123156846067808) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 8191029983444245594120) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040055) (lf 13289062470) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 125352782102539) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 128657222615126) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 828759097855049740) (lf 122609976631495) (lf 122609976631495)) (lf 3260711)) (node (node (lf 10404368998033136959498) (lf 14362574934) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734412161093) (lf 1080963974583681078) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 122055857782806) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 3422871587) (lf 981902372551442472) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 122056797306916) (lf 69826438291503) (lf 69826438291503)) (lf 10470088830))) (node (node (node (lf 112161729937549) (lf 1053952273028038728) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449468971) (lf 136351656640566) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579145) (lf 855785093397463048) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227907) (lf 130854635290686) (lf 3227907) (lf 3227907))) (node (node (lf 116558702772373) (lf 1080958478770372632) (lf 116558702772373) (lf 116558702772373)) (node (lf 136901614297241) (lf 15033417824) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558297154224275530) (lf 8781541968785162420236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408193)) (node (node (lf 88521223348365) (lf 112160656048204) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377215173) (lf 1117009268303659092) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 999900282681540634) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441009)) (node (node (lf 15302172834) (lf 14631141466) (lf 15302172834) (lf 15302172834)) (node (lf 1053955576194228418) (lf 8412724221582542372950) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 202317723713616) (lf 108862791794726) (lf 202317723713616) (lf 202317723713616)) (lf 109962706608200))))))
set_option maxRecDepth 524288 in
private def p35714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40260cd800ca00f148c522500588fe1082362c79f0d89400e065813102153fee0d68ffaa003078c0ff4fff875213ca02dc04100b53ff622885908d57166c02d40858d5602127fdc0c51ff3111c04d4bbf89ae2efa02bc13d00ad3fde07686b58eea1ad27fac5fd08d93fce385868e9f333e640bb4fe98072019c3428fe88d8f1b1c3864f919dfe16427b2c27b1ec91c7638687a10e3927c6143809a8e1f0aa404d46a9810a3e4408646a5810a1a94354879f0f1e1a3c3878051000e0e624f6c0b71fe127ae4f589ed0bb627c27f8c0450512026a7f6c19700c63fb27f7c2cd00193fb606782cd1f513fae04682b09fd310bc01c834307820e6a7f3c72908d91b6636c806a9edf3dbc04246af8d5e02127cac039026a0432767c5491d9d3da635280848f173da410746e18f461e2c31346a18d421b827bac61705611afe01c8229004e013a34bc135014e08ac13a800d80721a5c3a686e1041a00340028f748d2f00e434b86bf1f291aee35d86c89eef004c0428f770cf91c263c787089fcb07fc7f1c1e504d53f863068ed08dd7035c37547158dfa1c5236cc6d901093f7e1318fdd83ca07ea353c6a701093b3e04284711d9e1a927c2c1e31f093f6e0a483089fb300e404f806b00a23f5e349869c9fab033c0854fd38946146c2804fd18a3630ba7adc0451eb53f3e145832c9f9b127425e423980ca08e27e5c22f1f931b943cc4fc78e5e1bf435146f18de21a863a686a09f8b18cc28f8f548d071a0c39746e58f061b927e1c089011e015a7a8c49d1ea11a2634487389eb70a247ad4fc1892e15327dfc7a90e871e8c3a14fbd8a9a3eee24b865a8f2b1e5c3ca46ad8d5a02127dcc73f0eb21eba399c7a30e653ede31e85230cd93ed60d583309f1302d47c447a58f4e1e947a34fb38176050402b4fb18892026a7d7c4550a813eb6059807a8dd7010c0d782e1024908ee11d80851eee1baa374c79f0dd11b763c786dc9f571b44349c78f0d253e9601e822b1f493ea601d80851f22044a7d3c34b08551bce04b8330854b1bac37982a49f4b0094027469b8f421a6a7d1ceb90eb53e8636d87a10dd53e36042806d0db31a943cf86988d0b1c54341c0850d0a1aba33dc6d90dc219ec341868f0e263e327cfc6a901093e367c680529f3b02141cd86a91f371e3c3874f99803609727cbc0cf1f1d3e56027800302151bce3d086f29f27110c04d4f8f9f1e021235dc78f0d753e4635d878f0d513e3e3558ef502153e36003839a9f17078c0fd4f8982fe01ea35bc79f0d6d3e1e01d8027014e04d47b0c04f010a3d843474f85852a011416f821c8d971dd43654f719ee21b627c1c19502153e0614a82f89eff165c0ff4f7d8f3e1b627bdc04100ad1b1e3d086c68e171e7c3854f79810a1b1c7bbc7a10d4d1b3e36781c09edf3dbc35646df81ae049235ec6bd0eea1b7a7bac10b009e3dce35b8f718f3e1a3a358c7a10d613dbe1068f6d8d061b827b5c7a90edb1e8c3b64f698dc2021434186ac9ecf0a4412c4f6583ba08327b1c0df02ed3d863cf86a49ebf022404583309ebb011414a8f5b83c6087202ec04100b93d66022829503c6087a3c0c7ad0c021a1e34387809d7b007c0fd432b8c663af2194c32b012a0ca27abc09706593d562348f0e8df70dec264468b8d161bea0f5c1eb0c5d3d4e1038d409ea312fc7a7c7390cb61a26344879a8d1b1a343d24f4d823a0be27a5c07508553d2631a86569e8f18cc336468d8d1a1e4432d4f458c820e5c26c4f438132150a7a0c6330cb53cfe77680209e7b153424d87531e771cd425f41fd83ca07f279cc63f0cd91bde3d386f69e6f152c39987a30ea13cce0e38f329e6b06dc799c0f703053cc625185009e5f129c796c0f709953cae24e84be9d2717441cb8e929e530e5c74b4f2782120b523c6c78d0c4d1cd63cb87348d871a2436147318e621d063d387409e4b1d043d387909e47189c3a287970f191cee3d3873a9e430c5418b82c304ad3c7e03a81cb03093c763228f1b8212136a78cc28f04ad3c5e1c084209e2b0fcc2104f138cd217fc788c7a50f4e1dea787c6571e1b152c24bc7950f2e1d4a246c48d011a125a785c63f063e0b4a784c49b09793c1e00e83829e0b079c0f283189e070c5418c81e51e030a4412b44f5869e13d277fc44b069e101277ec01b03fd3bee33986750b613be6044808d0a81016602080bb028e016277bc7111deb1dd435e4ef3808e112c778c3b30b17162c3174eef81260082776c1e70c5d3bae023844b07613ba622684049dcf192429d4ee588aa026a771c0dd09713b8600e80fc83ab02ec020814d00ad073e0ea8089039d3b7e02083db00b53b7622384949db70ac476cc09503a13b5e2d885ab0c8e18ba76ac041017a016a769c04107b2016a768c0c105613b3e3cf87289d9b0a342fb44f588960ff2277c4f50c5213ba765c447092a02242a0453f86963b2a1e5c445008e0f2c1a483b28a7714fc04b853a87af010405f83d700b53b2e20c844307f93b2614982589d8f07a412a4ec58cb215ac761c7930ebb1e8c3ae4ec187c21412244c0dd01ce060a23cc4790912026a75fc6330b22172c75ec6590cd63aee3c88eb98f4e1e9275bc6370cb53ad607381729d6718e432d4eb1895612b4010422583d20a3c1124eaf8a363ab625184fe9d5311847544eab840e08ba754c3970789) (ReplayFast.packedGroup 6 0x3bfa8a4c2950439451e0728176a28b19f434846a980761aa28a1c57103fd4506327862ea27f023402d513d8352037c096513b88a20eda87fc44b21fd44e62dc9137863a44d611b8312a2671d243d787470ed2173c2db861b0cd10ace196830d20890ab6159808b055944c615e8312a25f01e40c4512d80fa09aa198c28b066144ae3258329153229ac894c31f0cc23922893ceb90cd144962328f12a247081c6f451218aba15aa88fc49b097d445e24d9116a23b148c7db911b8a9a44663ab87aea22f3edc25f87350f5544563198f50a22712bc288511181b205c2887c5cf0cd544361bd84d0a21712a437d510985220cba883c52f07fd441625484c8a20711542fb51018172124a87fc34f076543f62b487590edd43168628414a1f702e403f50f9883a0d2c1c150f78a3e153287ac4a9099543ce1f9906ca1e31ccc3ae85690c4212f2877c365082943b624d90eb8e6612f2874c4a9099d42b603c90aca1cf01e4872c169030d438e08e90e18ca213da86fc65105ed437686290c8a1b7148c2a650d986fe134286bc5190cd143563b485bca1a7129c26550d18a323d1a867c3810ae54336328811d05ed432e1258318a193173c2dd50c787e6143a862c74d0e41430e399852321831d442a550bf86ae132285ec651023a13c285dc1690a2142e628f85029e77127479d8744a16f0df421550b585220cb2859c7930cb542c63a887530e661e5425f861d0cb542be25f84bd01d60d5c856c189085606dc22c8550a15712a4287470f854e1c3a854c1cb038a026a853c24b0b8942961258312a1471c943a350a180ce0184209509f80ce019484a509d8f2a1dba209c4650825426e7e990998e8a425e3ca865aa12b157c2de5093893a14127dac291061e3ed2848c0b501353e9e2008fa70809423e34d870ca11b0e6c7f9cff300a53fe60d380c31ff1422e015803b014201ac3ba90898d6e1a62843c0a3081a4216017879ea10700a41df839b21033fcc028507f9c6e41f61df8e34a0f714dc83cc4af0a1d41de0d480df02e141d62848eb4a0e702f47695071827e0492837c19b059a042a836c4af0a5a143a835c0d9034205e40b85069814a00bc81a417582e205d4073850e9edf018c01e8281032e3dba833c1a303a541961a8862ea0c73e541c15061888a0eca82fc4a7099141763b3874509fd416e24e84fea0b33c140ff505783b21afc7b8820ca0ab03147ba5053879a0eca828c28b0555413e01183c3081e41360288fd700d9412e06b813f01f141260d881248d9f1adc36750478cea0ac2822c32d20870cbc15e83189dcb06cc7724f6983b608fc7b481f6a083129c37d503f867e0e622f3c5e7013540f606b812ca0773e541c3503988aa4082772c2991dc940de22884e7076d3eae7d581c08de3008c04f86f0a06b103c03650338e821d3c2a55031803e07fa817c445076140b62c383b8a0573bb40ff46bd8d7a084a814cef500251e8630980b50f41409e28a8544a04b0b241815023803e0e127f3c7051fcd408614c85f6a03f3c140fd501d82963dea80dc6b5002540663498052a02f114c80ac3490765404e19f839aa00706bc7f6c0d702490a9613982a5047d3e361648f8c9fd315c41c346c5819e063434c86c502b93f6605c841f00fd1bc603586f1047d3e561a6862e9ee7013c7b98f829f1b19941814f8785320cba7b4c6d70dd93bce05d81471ef53bc63ab854a9db7030c24747a7893a0d7c25e47a3826a3e0a3d0c55909290bee32882f485e70bcc31582fa8f3f01847c6478b807a1e2a3cbc0471de11e3e21b8fe88cf700fc33d478d831e3e1a3c4c34f1de51e0e1408fec8ef301847ec477781823b6a3bac18f20051aae02086aa8ee3063c7ca4697831e1a5a029c03900a5013e01c804e80a300e4028415d80c60572106c03d041901c60308070847b019411e415f80c6057a1cdc03f073501ae030806a873300fc1cc439f807e0e7a1cec03f0739084601e8210842700f4109420f807a083a089c03b0225043601d810c821f00ec087411180760442085c03b02150f9603383e480db0184036406f80c201ba3b5c465082108fe032823e87cf019c1f340578086015a3b3c7970f191d7e3cb87668e7b1e5c39e47178f2e1c5a37cc7970df11d663cb875e8e471e8c391467f8f1e19fa36bc78f0dad1ace3c786b28e0b1e7c7b446798f3e19e2381c7050e051b9e38286e68eaf1d643ab47498eb21d2239fc7590e7d1ce63ac87388e4f1d64393471b8eb21c6a3b4c7830ee11d963c187688e4b1e0c39247198f061c623b0c7830ec1189e3d386268e9b1e9c3b5474b8f4e1d9237ec6fd0ef11cbe37e872e85771d3415d47078e9a1dda37ac7750e951b4e3ba86d28cfb1e8433e46d58f421c1a340c7a10da9189e3c4862685771bd415d40138d02004a33fc67f002519f633e80128cf319e40094f65807a3d927c1c0cf00763e0a808c0b31ef53ece0208fb2843b011410e4221808a088210fc045043d088e02282228767011c1d9412580860492095c043025504b6021812c80bf010402f4129808604a2093c043024d0ed602383b4876f011c1db43b1808e0ec2375c13f0dd53bae1a78eea9dbf02fc76f4225808a0892807c0430346050c09246df8346010c09d86de9f4b02a47d24fd5832e00f41668fd48773011c1dc500d8a82150c805c4af0a29)) (q (ReplayFast.packedGroup 6 0x1972846ce5d1fd30efc7294f7780323fa2727cdc7241934462b892089943143c0b94c5f8cba212e3448f088fe305240e943e587ca024c047854310950f963e683e5025e1fc462cc08f010e074a475c1351a212246319866888d70fcc2e143e58f9a0f0c1f2846b07761efc02380191d0223ac1c38891070923ae02380451bfe159c2b88dd90452009c35f81d9113f1a4434081f6912348941c0864d0b591f361f286858082011c64a445d80f210aa1f2c45d08d611a43df83c1077a0f94475865d0f261e443cd87331d721d5c448889f1e12131425e854d0c3a128424f86850262317c3e646858f6e01140218041006e3164476866d0cd2064414085790d0a0e7a62fc12f0776063c08686c10e2a0e7c2ba85ae9123118423483e511221efc1de83c10776010464983810b610f961e08093011e01041f2871d8a8632721f2c46108ba0f043048e4f1eee0f94022804118e90f9625784d309f2010438e850b193e0f9464b471d8122023c02380430082328427b85790ca219341978c5f10a10f961a1917b0e3a0f927bbc46b08ba0f040208c9d011e024c2a184d301220114021804118ba31d46898c630ca21e0c1978c8e9c9f024c04780410a82327269bc2fd0c5a13da008c7c319050016008800521191fbe18f8e4a8fd306dc0a747e7805201441b686d50d21041e2ae85688207041c0818f768f870f041e18e4e8f7f1efc3f4830124311efe3f48d372416488c3df87c1011e021c0e98091002e489c114822b245207fc2d1859f0f860ac46ce47bf8c96023c04381d3008e010c00a87bf242634ec6da81330fde1f9a69bc0411a6e3272905d2231a6e212e0238041193a0f0474a47f1808e010c1e08d59026a36d23f7cd17244a03ea3f4d20b1a6e488c02380450086010400b8c9d1abe380c74a83c10fce08a47378ddf05fe212c0ff47e788b2011c02087ed0fd61f9426a83dd0b4a168c2ce83570fe61fbc3f884650aba1f9c2b4837b0ec646643f4520b9a6e187a425c5950b3e482c425846910aa081c4705083867e420a6f2c047008a01046398dc39b8608b46f252338c924892905c5950b46482a918c2a110a948be113822918f948b60238041193e15e464a522b811e011c0218d5d1d1e0b342bc8e7b1f0e3a8a911cd372445344e049808f008e010c2a18d130a8148a602180411a7a31bc09a8d92a44f0114021804118ea350409a8d96a44b011c02184a709e5212e4258207119d488e0218d5f1d42487c0478087244a074c6de8135008a380c04892230f7d48960228e030086357c750921f2432024404782ff24461f8c166832f1cf9488e1159221a0aa38f290fc04119394876277881aa437168c0ff52199a6e39ba90bc093010e12547504d378126023c02380430a8615043248d13895e13ca687cd13026a04dc6874d139a2604cc69b5215810e024c648c6130929317e021804118be0b346485213837a1fb2778c66d1de21eba908c16903051f0e43c81bd0f85483e39984c4a41b01140208c711bc608b46e04dc7845608a46e3520b9086081c43e5209802e07fa860d1c121811a560498087233d001e34a871107820e6400380508f1709d43c5467b8cf6083a903c62d03dd481607280db0305480e12e9201857a0c528ffc1d90506083a8fec4c901f5406680c872a8e3f02cc02f47098032007c266ceb109990dae217840907ca0dac384871ea3f73bbc1d951f988a60eca8fbc58f230147d620e91f386960ff2284c50902ed47c60f5821ca3df06540678112a3db00ec0ce86aca3d7036c07c51e9810e479e1a58020a3cb04ec09351e38a1613d2109c27b0425478607184e30259477e1f5907aa3bb02cc02d51db830a062406c8176a3b31da43a351d78f261d742b451d5894e474e328862ea3a313448e7c4ab070947361b191cb8abe15a28e4c3610ad1471e0d2914ca387147c8e186210c3a47162db8f6b0cd1470e28f9133235d47061b190f0a37f0fcc21451bd8e4e1d8a8ddc2450b8946e632884eca36f0fb421351b58b9e46ce2af90fd0b6d46c607a8188a35f147c27f51ad8b9a15942db51ab80f209aa8d4c3730041469e14e8600a34b07c42b551a38eb21dfa6a1cd431bc60b3470e4d518a3635428d0c4630bfd35460848d50a33f182c24a519d858e18ba8cdceb90cd5466639c84bca32f03ec0c3519587c23aba8c9c5cb0cd542c6858854c9fff19347ff51918abe15aa8c7c3e109fd3c9e3228f26a31b0f842de468b8952145216ac63905aa196c345879ca317147c280504d804641328c4c7670f55276e14781e9043d27361449180938b276c4e683611389461e0f6862ea30b0b0c31751839d5e146c3a187510a9946060f1821e87cf10dc1a1839f0e3a0f9a8bfc34d094e0e242cb8382a2fb00f40ec8678a0a70d24829517b88760d0c2bc839ea2f302dc130807ea2ef18ec3355175818245ce0d2809aa2e3069c04d516f9caa0f0c734516d88a60eda8b5c28704be079412a516981763dea3d2c7a50f21459e2af8ec4a2cb127428051638ade45867618658a2bf12c4272862e8c3f010c30f515d895e42ea8adc55f0ad9456630091578d0e1e628aac7350edd420684083989fe73efc280461f808e13ba16bc43107823fcc1ce42d185a2187c16b5153832a033c0ae515185160cba7ebcfd700d5453e0a48186a29b0a4404d514b8b8a) (q (ReplayFast.packedGroup 6 0xe3c1c98209841219f2349c19d09ae0432104c2090e091a1607783bf1ca903be0238e5f008e1eec71b80ef001a1a1402380a9119604cc8bd822b04ea34446ec8f8d20ad14fe00c84190a7e43d41c143e581261e82077c0ef0d0a011c1f283bb0126021c2ac8c9087cb3a041e18e8e81df03bc0238db481df011c02188030f7603bc0c78d5881df011c7478685001a04dc05380250776011c022804307860f940e086d10d261acc02788d71a8a3e9469f80ef1bf1351602380431c623514077cf77019612ec07743e58a8e0f92401c803031e010c02381931ab6154c35348038776024c04388031921235e46b80471bca226e1148dc890071a1400688030da2226c3498047008a37fc09b804101d60eec049808700863e940a887bd1bfa3db633a84909bfb02440438047225e120c20f82af20fd226e342800d026e03ac0218041031205443de48038a8e1a140068137014e07021f2c54907c91fd603281dd0cf91fc6050806c8fd7194417e46c98c3e22da356c6b30d910f1e32b86ad078d1ed68ab85fe8f1b0b3434b478b826a3eac02746d98f321972341c68308dd15ee306857a872317442be42cf8d121972106c5d1063e45da0f0c62d0c5613da025c689097900360f085190c3e01140218041002e1eec00687f500961a1421e8c7d1932317463a80b104ea0ef426b8c930f66450c8f68c6f1eda0764113820d01a30b241669209191d012e467804b008e45ec28c8043002e3a3c71b8d59078602ac219822b04ea067474091431bb2009c06887f11b6a15243da878c81a3023c0438047006e156c0a481cd02fe33ec03086d88097233c28c861f008a010c00b843d077e0f047428e011aba38ec8a1819d09ae02a411591271bb61ecc097804b03b21e2c1c8866501a100363dd81e10776024c0438043006e005c16786a7001a0efc6fe87eb1a8e355c054822b2286184c2ac8d3d092234ec0138407083e064c44d8cac8fd7078400683bb0f760b3c1df8dfd09ae0eec28c861f0126021c309849110061fac83e4dfd8a32187c0498087008a010c6a08dfd09ae3fba006c047008a37fc02380431ab21eec023800d1c6d3fbe30988030921003616786a7008e003409a85591b69003613a82cf045602a40f0819d001a3fbc16480471cee4826048808f065d449e21e8037033a135c3d98d29815208ac13a87050d521a3c001804e8fd708ac3f542cf8082322435387bb03c214640238043008231f464a8c5d087a067426b861f0082184c45987b3008a31d40218c5d008e325401b85590cca31a445b88b905460cdc167832a9007005c8a1841f04de200a3fac0470fea34a41e08d2c919f011c4678e5f1eeb0f0473447bb8c2a15ea3dbc091010e3dd20f0c1e10f761eda812c22920ad235e14e822b1bc91eee33a87bb11ae011c2bd8e3691af19d404883c111a2154c2bd8e3a91a3488475047bb8cea0eec0498087008a010c01b801701521eec1e083bf11a208ac46b8e871d42357c8a185590922377c6de8407083e009c0c7889b1a11235e048808f0086155c2a98dbb1aba1a5c16482cd065e39ea468ce030aa638023ddc0471cbe45ec4658673008e1eec81286969197011c0218d588f773a542ab8db48f6f0784023804111963254020921f002e32641de84311926450c6378045008231d40ec804318ba024404780370cea19cc2ab857b18d231f40c780af04ea089c19b8c8f065e0b2410686dd1f3e1ee43dd87b70bfa0caa3d2c7a51e81233e0208c88919707842a9921e913709d40ec879f00da0e5434e86dd041d1fb6113878a8af7024404382b08aef0c741a3c16924010d167d586be83c348242bb83bb0126023c0f0857b07820d141a388cf2416150c0228017241a485a1a3c3bb0126021c02283471c02123c20c869511b2170c70285db11a115ee0f092090aee024c04780450082327463a8347119e482c2a143478f7e235c2bd85790cae1e4489388d883c348242bb83bb0126021c02280411136078463a834719260ef41b18c990fda232a1a3c5770f7e235c44d8357068e19723f6c4950d2a164c91688ce83c315dc90483bb07820d140498087008a3ddc3f684951c0207846ed47ed808a1fb21a2c3bf07820eec0498087008a3a146fe84950c2e0d1483e52098aee0eec0498087008e01140209209192a37fc74083c31d1e125430b83451c6d48262bb92088fe3023c04387f0a41b450c3f6d2130fd948268bd80470082005c64a914303c237628bdc047008a37fa1a3d20f0f250d1611587ec83c308a43f641df83c2077c31342cf8af20a0c7cf8f9b073e003c1a383451f520b3c16588e38cae189c3c847f58082315a38dc7111f363bd47cf8009021915de2a387f50d4e15da356c71b0f351a9e1dd92148aef0f940208c98820718242fb40d38ae616c2068c275006e1a9c356878b0cfa3db42bd857701a2034c106862702061e4432b87ce8feb0f948bd9209077e0f941dd87bf0126021c022801711c612547008e852286376c11487f491c748241df83e507761efc02280172446238c906922522864862912ce850d2a3a22911c045002e164c0ff92198fea484e9098229045a380430b8de6a42737146ed822b0c2e372a906c0450af2184c700520987ca0eec3df8093010e011c0228e8f1bfe125430b92091c6d482e3269224a41308ac3fa917b9e1a) (ReplayFast.packedGroup 6 0x423686485cf0ed21eb4335478b8abe1e2c759507f8f2a3d0283ac087004141c62e89176a0af068404d504f8c66176c2b288cb0b7d411e3c98f40901f00344075035848e05bc010502fa13a3d227d5cfab12ad3fbe14382b09fc315c41374fd7a1661ccc3b684bd0c4216f2439c00d10e53eae123816f1f530fbc3ea80209f4b06f44794f8d83d20a3c12e4f7d81b203f2169c63b040e0b4a749cb1716262aa45858adf08d23a4a5c6cb8d0bb62e427bbc5db1e513db668b8d2d0a9234ba78ccb0d0bb62c6a763c2930be9393e7598a808f1742742de46a1814e1e2a1c8c0a70d410dae31d8390800f02ac003434186820daa718c4af21790b5e05582d68f1f02ac3c747dd8c6e1f72036c02d00d938062e791c29bfb029481a4df9851645d23f8c0a5209d1de601187788d3b06b434e453f835a14fa015c02b0fe114260d685089bd7068c8f24de5863e3ce26edc1b31f0d1aae05986aa8eeb00ec3ba47b1835a1ec26e4c1ad20e9370e1478ec6992f325c03f4d5b88020ffc254834b099d356620083ff003e0d4c85d825a9aaf095c04c83fe9a9b15942de4d458af2001269fc6210a0934460b485129a1f05a466fc5110c5a0c6264bc08b011a095c00f83fe99231154149809a98c711942a548b180ce22c475788c08d131a2475b4c5582d21e824e1c1e30439235e15e82f48e4f1c9c3c246a58512088a000c6a50002002c84048d183c60882467c3fd0b91232e84e865a9167181c8ab865c913718b417c4803825640f40ac467b889e0a4c2e085f2800b001433d47f588aa06cc2a0421383ba084a3f6c36522b51f7624d84dc8f9b343c64447cb8c8218dc31e8c468f8f0314060855a8f8b02f415847bd86ca0d8c4e146bf80461afa3dbc56f234618023d8c0e70a111e8e059807c8f4312a4288471d835a444233ec6330cf91b5e1a4902e8da3161c8fc46cf83d23c6235fc09f1fae013a358c0e70a1a05da353cdc30456226a350c195026a1b3c3d1469d889a142c2a0469b87e2170a34ac0c1208e074a348c0d705ba41c22f8c1af065d17be2f780990be1188e125826885a7174433587ab0df21d7c16986230afd0e3e144821e84131aec0af40ef87b2017a038c6350aba475c32c400d8126021c02280430776003407780710d2200941df83c11a82355c6ae838f0f6e32b46a3809f045608242478695080e35842bc8d111a7a01b435091fe841301c4077800d0776010c34883bf1aae01041e08d5d071e03ac34d81511a7604dc104469b8d22010c1e085591ab91a46021804118b907de34e86d703ed1a163a885508cfb1a34334457b83b21fb22aac4f90a7914fe2858172872b063c05686a8872707ec2b9410f8cba043624e804a81a312e43174071801a03bc0228071077e0f0409980d11c023a143dd8e3b01523e9411582750d1e3df46888ddb20ae0764164922b041d0346068800d019601c409980ef008203ac021810f02a20e4c2a983bb01de0efc00680eb1d0e14fc1c7810c8727146426b861f0f91043e2ac80d0821b03bc1e0800d004a02440228e031a123a74468806106863e94347917d1a22377a068c0ef00e2003409983c1004a032c02286a71c021eec71d8fa50d0a1a42038c00d019603bc07583bb0086010433e807118d205440c780d108620e541c9843719321f2c3e4810d192e482c35c853f0f8e1a6c649835f00661f143f8841b18a9034633e8041001a03ac021807102a231a40228c7501de0344087420983121ef2087c7b1031e01040228c7501960eec0488087006e1dd435c810f1f1e02bc05080ad1932315463e838f19260cfc01987f518ee185c13082ae821f01140208c7504ea0a0c63e857b193d01c60388209011e010400680cb0cfa03bc0388c9908621ac464780910d7e03bc038804119320034065867d08621554047808703a2043c36880371f1e06743e688228da301140208c75012209d41418c7d1fc2327a2aac0410aa91ac6020808f010e0744087804518ea00dc14082cd03363e3c2aac0b107cb1eec63e410f80c2018c62a817b18c501c61dd8093010e0034077867d0aaa123c203804101960f9462a802b0d62134c08786b90d3601c2087c041008a31d4048808f20de043c64786bf85920cba358c04101de023c33e855501260f9462a871d001a00ac06580ef0d261ae4342c6b101d90f961dd83e48aab01042aa861f193a135c3e481c90fb919f6020800d026231a4097808f010e074c020800d025e04c4634867d041303bc0208c990862011463a800d019608243dd86650aae19d463e861f193a09d4058819d09ae22cc3d988b7117217f47d482cd065519f62ac8c588413003402082090cfa04cc644467d8086353a104c041041232221c7c093010e107c7b6848e8413082405380a9013e03bc1e083bb0f76389466f83e51b31082607783c1008e0114104838f211a37bc35f8d111b9d0e3e006820901de0efc0488045071e37ac7d290551c3d0e3e00680250412013c3db8d111c9d082646786850412010c6a7804101de003407583bb0086055490a85550c3e39bc26b87c884131a3c35b8691001a009407780eb077601140218041006e053c3d8838f1b4a353c6f8853f0eea063c0658e65086e0d0c104438f808200340758043029e1ec434786b70d2203bc1e08025008a00dc6d18d4d1bde1dd40c780cb021a)))) (q (q (ReplayFast.packedGroup 6 0x2bb44178acf162e1cc458a849d253a117488a8443090a4a4a2ddd29907be1654339925f24c6494483a85bb0b7a0fa42b28b10a4a319cc94c807907be207c5778af315ce4a5c86485cf08ba1db422c92510efa0a8430148cb848608dc1ef88cb24b64aac957876d20ea1df45658ad125522b52957c5bd0abe2c248648b04a55b1d343bd5075893a01e41ef876f0ee61cd43a4909302b6061c07584c306ae117422184050032007483a52ab95d22bbc57990c90eda1df4954c5cf236a17fc1ab845908b94a9e31f831f0cd5496e03c83df16062bb45678b1724b62c5490cc633222a056c90c525b95da2b3c24e8b1716260f7c3398af9235e1d143a387590d0e496a857c3110c5d41d60c3818501f6030c79dc1c30135232e1238243046e0f7c3388f3b11962b2c5638ad515a6157c2de87730ed21d243d690750cea2b2283ac51f21723d1c6f2815b063a480c53848cb8cea19c403c83df1196127483a90af215a2bd42af85bd0ee61d24849815b222b061c0759114a15f2c2457f855f0b7a1dbc3b98735215d41d65838b1d20ea2bf2465c67107be2ba45788af30abe18cc46585bc9e772bb479d8acea54b071c07d52a3893a01e458d86332543196c3c987330e8612fc84980eb02b6061a94fc61b0cad4a761ab917d09794a6603c867525320ddc94b929b8126101294cc07924451cc65768731159d4a5e1bb84050042023404b8165030e061407881d2a52b1e4c3cd8733215f1d5c85750ad893a491c3a287430e6a1d448574f3b87be19d4398cb1715f21cc49238f3b06ae1d0c075875121594a4e0b0809a836b06d44ab529188b217fa947c64d09d9238e2b2863511c54a3639c8762a517113c149928984ba007c202525f958e497c5675287a132491a942d0c90c66232a83fd26120fe1eaa941c11d09dd4a062e8832aa4ff06a406f8172a4fb0c7c53d527b962e18cc5768b1324c62be428f92798b2e3d54554526d818612520dad26d036a08dc1ef896912d625bc86485cf0ed21db43d6877d12da18cc33583330c01497e92f8ad4a4ef2bc47008b1ca0eb41d492352758ede49ce3ca865ca4e31e4c32e5155a2aa12fa936c1b51f5249b2937c31d02b60c52936c67307be49344b44f3b9e76491a935c76d24d31df42ff526587d249948648e010eda2a843be926788d217fa932caef0b7e2c3274cc5291d31498e57c8b13162e2b3c5768b0b0a3e491c7df92618c761744334525f95a2380456445bfa48e47642df525da2421804113857ea4b7496c14e826f03e244842b78b0b06c61674554525b8c0e180423485d1155249662ce8b0aa4af19242765255818a0ac2926c963249a25ba929c32705ed3a661cb8e98a4a326b470089a2a49f38946cc85491c5149364b08e0112d5492e7bd83dc9867173c2ed8c3297bb147c2918bdc87d3173c2ed8b0c836b3ea41f481b4a4931d24923c49d235d48ae24e922b235d491625e84d9077a152a921c021058a48de259862e87d30fa40499236a4772bb458a8b1724762b7a920ceb91f6d1cc65768af9162e12748d78731097948de338824707be19d491b8020980314a4600523fa47e2bf45738aff24762b6291fc96f247e2ab45718f77161d48fe319865706561e4c2ed874315ba3abc5754fa786063e9a870c4b30242438291ec5db065548e68788792a46f0b1491b8315063a48e291dc5290f4948e64b1896112da48a44b74fa59f4a258a91bc15b12ba48d64b7896112da424c915c633213148960ff826e836b3ea40da9225080906d67d48405069606d42b990d584c6488a0dac24703fe0f7c7d48eff080a00641a990d50ce209bc1218077013619d40da4f259d72379216ac49d1d663c948d741b584de01dc0da81b7238e068c18a862b09ee258c4b0918312bd06d616a81b5063a0c2c915522d81623f9a915c237245618bc31889650abe16f43b7909712d948ae5768af9162a2c5c914c51f0f490b561238243020206bc18a9203056a25bc4b68955063e0b52912c2610696488a86acfa9080a0d2c86a92238c2610aa8b7d16f191148863a0874e9f4f053c3e688f28907120c7d350d59f5210140ad834b07be098c2b990d4a4334264849520f8e82424a86ac23712d225744b08965212641d62af90d50e8d3ea67d483ef07d601e4907921902c6059c83a9221242a01e413787c713e148660c381850a2212dc9119215018227c40e180faa0eb41d490783eb07de059c286816300f24864911d22104dd486690c8676a44307948bd5219a42a0a1c4f8825d018202f48c3912f01f6198432586491007200c0ab52178606055a90ac01701220972907c07907de090c0b4824721ce45740c2851101ba37ac314862d062a06940108045241203ea906c2f9065d41d61f583ef241a41d403c8187030a144406e920ea42702540e9520fa2f603ec0e1920aa41b0fbc1f5907500f2059c0b1920b22f5125e2a884970cb9482e00b81e50e1e09ba83ac079048605a412390e722ba061428880dd1bd618a43169075062a19d48e381a503a60114904c32f02920be28ffc3970af93ea67d58fa88b7f15942ed85bea3db07942b951e59e82195c31b8ae49f533ea44ab51d78b2216741d851c38af202c42bd517d8e721e6c7a0517b84ba024401051759d7241c2893c37d0ae53ea628884b7048e3ea2888c5cf06551a36319868d1f6d) (ReplayFast.packedGroup 6 0x209633a88251f4e3e643388a669f3320947d383df1f3225240b4915d1a1e19c428882370c5a425418a8769063a1eb457e8ae31f6e2c721cac0cb072920967d38a0709860fac7d383df104a19d4506894913e646f4500915d063e1e4492089fc904b209415e87fb141a25240b4915d1a1e0c544fe823705220c74193909501361da478f87ad1f6e2802412c2bd259a259441281691a1e0c54148832725bb026c952c075030a4a940c352d7963a176c58752098c9a0ea427651bd9d6627ca6acc415237a15b2261cfa70986343c4a44d5786a618ba64bc5650bb616da3accd57192e1b3c6ac816922ba061404c809707ea3bbc28881871e4207b431480fb1bd64822261c4c31f4e355c96b8c97046e4b1c1ef8ab1159e25745658d5902d206142af909507ea110c0c3876f071203ec0a3875923920f7454e44c39f4e355c96b8c97046e0f7c5038a0313f225241b2909502d2061c3b7851101d61cd424c84c2a5b705a42c886290a21355e00d801d1aad4b5e96b92d9803e0d2c1c952d787fe3bbc0f292d58ae616841c152cf808613da827c00d10853e9e3388fa69faf4b441974fa79fae3e9c827520b88c2394a7ebcfd71f4e482c33a89629faf3e9c90589691fae3e9c90592d5258e4b3a968c08b054e44b2967c96d12de18cc32d87911d724b444aa92a70bb64b3a968c2bd06320c4c286831d1f6e19ac4af85db25a2259a96acfa7241625a47d3920b12da3e9c905896512de256c2af92d386ca3b0e2b48ec31e814b4632784eca08f43c48234fd78ce23f5a827d20b12b93f5e7d38fd7241625a27ebcfd71f4e482c11b83df12de25b482792cf8b26259a966c4b702de14427ebc6711fad4b2e1b28f089faf0f7c7d3920b046e25744b6896912de18cc4ad896506ca3f5a964c2bd228149f693e8b16a58f0d3c22583fea57718b418a523f935226c44d585db22ed482e0b4851119be12dc1a982471dde0ffa7d3c1b51a1e0b5616a81b5257619c4905923f0112025c7919235035e101400e80fd0b42016c7d3523fa4160b5433a81b50ce24aec77f923f063218b431582bd058a0cbc07e808b054e074413585a123ba13b40968fa6a47f482c16a867125763bfc0b9801d080a0264227832f21c248fc4b452bd8c2a09aa91fc67507be0c742c985a1247d482e16a8675036a4af433892bb24a20c4c18b82c3057a0b140b9920b1efa06a4010834b085616848ee8fa6a08705cc82142d58cea0b544ae52358342069418b4b5196a23acc6164f23857a0c9c18942d5a57648d433881b507be3c8c193896312de25b44b082d512a93c8e33883df06260ad415e896912c64b1c2af896d12c225bc319849d1e46491a963cae9160e2c2416a8a78a46b06d491a831706320b0c15e832f054e4b160ff8268a46b19c495d815b12ba0f7c91a52c386324b0618981ab02e521e60068878a57f1c3c01081f904d14af620d861904d54aee33a81b507de0fac66f896902da05bc28686710faa25bc387802104d2079c189831d1dda258c4b68f4106561e442ed8eb912ce3edc326895ea573106422184c9095612a420252b7a516117295ac7930e863aba945c443092949363238590a2f70234202512b8c9a164243fc87f25424a2c7c68eff256a45ec89586290b2219cc2d4517ba56a21fc95083df249a2a4a895d2b510fe4a8494486fb09920d2c8bd85b12256461a95ac87f254208dc1ef92b5093219d45498a8d12ca4254545896f0ee61d248d752b590fe4a8494484c9069610748bd81e52567185413752a190fe494412392a125633ac426484cb069603d401052a1848e21fc9288eb125424abe1c084c8a557176c74c52a98a5213fa950c24710fe494475892a0a5471014221842aa54308dc4b483df09920d5c4b28fa921294a7604b832ea41706840e88173011a40d600e840497ef148c5fb487f89520fbc1f5851110fe4854442807902ce058c8bd81e50482461c905826f01361f1c7d5c65f0ced3ea63b78759239522162548fab0a2121fe1f781690faa40d2398c00d110d16ee00688848907003443f41b59f523bfc0da80790b76120c93b928902ee061c0c281b701f6072409d84ef0e620f7c5648ac723062b1294dc6550ced4a5e143825ca513006c00e825d24f702642025277812a025c944519783560cb283ac0bf00b51cc611b83df0e6249dc5498a8b20ea2a6486492a2a0eb01e41ef877320ea1d2404a80992126476c202815b039200748cb52778e6219cc54b525b803a03ea88ac67316291cc611b83df0e62445493d925b151a499624e924980f24a5432e4731846e0f7c88a873124ee16542d1921924ca2a3290ccb1b15fe2c4455785cd235a4ab49335115846e0f7c39892af0ee61d2454c92ab248e2a32241c5bb150e3ea40da85bb00f20f7c2418a8b24322a622dfcf491621120e33a8483046e0f7c5458a99222a3e64338859315fa16fc5875115a12a1dcc9248a8c9f3319c4583448380f20f7c5768b170ce21cc458a8483222a026404b8f988b7706d47d485baa5270df422e52638902026a928c0192535232e24e851f235e1d143a187350ea2153425f81b701d644ba2ddc247048608dc1ef88cb253216ec928926325262b4456a928515a54a4e03c83df093a41d42de861b25422c648648b1ca4ef2c6493b8afca4c72bc492dcaef250a2bca928c07907be)) (q (ReplayFast.packedGroup 6 0x2bfc57d83e1262d4d5e0488256a6ab2b847db8b1aa6a744445065351a66e0c540d28182a69f0a1c157c0b7055d4c869908676a69b18b425590cf1e0605f4951534b8b9e19f2990c5a10a764c842c984c9093218b425585731e060ed4304815b26962c545788b1d15c64b5c5568e99161d4d2e2df934b0f2516fe7a085bea6971d0c50389f91d8227fa955c53b15ce2b6457b8af915fe4aac5515321a1fa4c829a4d34106294d1e9a08021268b059478053439b5e39ec2a48e7ca6830b0c1628020a67f071c0c480b302a14cf66de933b866e38f299ccdaf1cfa37dc647819306894cde0c18187016a074a99ac46507c24c9a951d2a308512d762218404937726ec1508b5ca66710a4998c0b909294cbe1c0932d86960ffa995c5cf11213b9e29d905f06f214ec25385191dce1efc26580f5260d4ca61f08e00a64f146c8198eae9f2f00ec7cb53258aca176c89c9176a6470f8496953218c263c5a98fc15b1d814c762948890a63745647a05319812a06cc7905317894614a489984fea62b14a433453139dda07ea282c15b0a094aa625192a8a5ff192c15e8313062a1b3c0b0816525fd4c46075930f836e060a986c64722ba343c1f783eb0d9e3b1c8eb530b8cce180a984cd0f25be1d62983d18500414c063a2873d1e394a861a58402a4af129c92b52518ce22c5287ed0fd2602100c00f92510f1606d49588968a1fb1e2c0da8a07254225a43c590fd140d4c1607b84d0a60711744b45301836a31544b4878b8ce21e2a5fbc51f17ed4bfe17e88d705fe049a97ec31f1f6d4be65a7831f18594bde28f8de4a57f14a428f8c04a4f72c247b58b009e1b18cc57b8aeb1226147c0de8fbc8f1706d43c58f0d080649be1a5835309913c363c5926f0036007c2028099012e3c34123904321fb18548d54f0d8f1649bc00f8405089e11dc04b8099058606d477f83df129249ec5068f0d06ae4be487e8a049e1b0b0c506801f080a113c04b80991dfe10ac97b92bf0c523c3450252fb8d9e0c4a95fc4cf02fa3c848c2832f0c9e281293dd27b140543f695f855f046e43f484a52f98abe43f464b4f0d8b224b443678f0ca5ef0f7c7b5831d09a205f479052d18c524b4293dc01f080a11dc161838124f610ac18c92f582fa1342937c1b50f16494495881b50f16494497a8eb125424bdc2b3926f09914bde4b292511d624aba97ac1b50f16494495889489e030c647808314a5e711842a552f19bde08ac643527ba5b249ec8f652ed857a475295fd2bf062618a419792d18432164295fc2c30c5e0c4c327832e97ff14a45ff526f86961074202826d0132025c77e9042910b12a4264887f86960e123c5c78b10fe06d462a8949036a12a462a85110df60fac1f7816d259a221440792be90ff1e2c0da84a918aa19d44b192c707be164c4b3896f25a63dac291831f12be46e44aa48258c9a18ba3c5c78b036a31544a4478b8f1606d462a896c8f171e2c0da84a90a2205b462a887f10493f5e15e8325062520961f587d512ca25bc387855f0c664bb4134478b836a31544b681b518aa25bc254851124de4b1c0b683df12ca157c817895512ce1e2c9688fd7062618ac16188250fd91e2e1ef82370f1549be0da8c5512de0af40da84a918aa0f7c817914112cd3d1e28f87450f5642e439fd26f1e8d06d639f81b5159d3dae2ed8c971ed645da0dac67103694bbe15e864b0c5d47b68f68256a5d72b1c56a8ac9159a147c9694f0d865e0c4a261cf0d1e810c6e15e831a85ab45848e541b58cea130c39f8ac715922b5428f81b507be164c9698acc836b1cfc56484c3158e2b5428f8ad30c660f7c565855f25a62b3497589fb05aa06d403c826d25db07c476252eb89861cfc5638ad50a3e10042018099012e0d4c9648ad514e20cbc18f83031c954b4e64b8f6b1d151d8e3b191caa3330d8c8e68763a3321d8a95ac49b17f94a661a984eca15b4ad432b47ed843a164239fc6710cea130c39f83df162e2bb458a922b15f11cfe338867509861fb439f8593141a0f7c8565287863a44c2856c9ff1402491c28f922b0e922c3c3d78e8b8bb618ec334473fa50e1fb426183df215a1004201844f0696164c2d0873f15e22bf456092d7155a147c1af8e8a8e7f1cfc57b902fa05e325a39fd22b1e822bac39f8792a50f4a1c3f650ada15a0b52943c4c312de2bcc58e849d215a2b0c2c985a116222abc1af804b1e9142b62619299036a01e40fc826c91970d9487847ed8fda130c1ef8a0d13fe28049158a0a8fdb4bac26183df0fda0b548568af111962bf2856c63309860f7c16a81b500f209b40f89287215a459c57a5287a2ce2ba23f6c3df250e2c1c56087ed15e14a1e9438af5156e1fb457352878c664bb42af928725a62ad2976c633250e2ba23f6c49d0fd94bae26183df12de2c245798b1d15fe12743f6924915851fb61b284bd0e6e1d8439287690fda105484a81f100d208dc13652e98c9218ba973c2b50631410e0b99043062d4b9611b9094a5c7148c3345245872e491432d52e18aca2bda922c7990eca15f28ffc55d0c6a3b127d3c5650bb647fa412c5cb0b6e3dac953473f8eda325a39cc7570e7e1ce431e849b0a464912261cfa7098620944a492dfa59a0fac0b48d0f0a2218b478183150ae60a4420e8257030a4a9400b91c6a483193c17c51bd895e46e27ccc50d0c5d) (q (ReplayFast.packedGroup 6 0x50c0c153ad86f64c12906d20d1e014eae00d80faa753113c6ab8404a4c711cc93153a7a3b216da211c405229a01d42408422a74b012c501468b82d21a2a980c4a326014e7e780831900364e7a980c51b26023f4a9d1c7410eb54e8683283b8a73f007c25c9186a6ef006c9bb539d88c610429cdc0fb03054e66572891b15024d3478e5397a1f63fe40c2404b8096281a9cac08d0a85012e02586710cca16542f78a0d07d239c284dc63721354e4e04b848e91670a84459539181c604a29b9d3730a954e3e0268c98a71b025c24943a389620e8c1aa538b8ce22bba9c4c6010efa4de43bd53878ce228229c2c44d08014e0e258862ea703110c200537f8b9e4c6a9bec3df21254dee1ef835708414de63b68eb92649430e8618f08a6ef03ec9a34f3786be118479b8fcca6eb148c93053738eae1e12923c169248d263e150898ea6e3128c28d8f1ca6df173c953536d9bca2ce29b5c2df06254da61f091aca2130c648848314a41b006c90652478c5a12dc906474b8e961dea8f6c5cd186d44e6150899090271df43bd876d1d7219a4337861b2271012e4099247009647b433b535f8b9e18fc3345309865e3c828f6c1690b424c248f6862d0a2a4b649acc44d07fd47b618c8315052247b2987c35f1e114c260b493090a254b9e28c915ca48f491c4ff527382b64c3a80dc2b9056e406c07652478096491c5008a070b42282411cca0d265227e20edc1db0cfe1bb411c525f846e4b9a39bc49d06be11841f084bd08221c9439b4f4f8c723d3c7e652478096497c500927315822c745568af1162a0f841af8461248e428c208527393fe49cc3a28a0d140e27e4975c3e1248d497e4098ab1158e2b3c1f0925f0b264baa9a3c183030e02d403f47eb823a1faa991c49d1d814b3e23292338b9e17fa8f6d1ed04ae486600f8382a31713843174c3b8a323a2a61ac49d231513061618312854b0b3c260404b986a19dc61d8377054a4b3c1ab881324320c0c3289233093227ec025865d14154b7e3178d1326814b3e18a831705864c8a90cc6770b260a9461a8c3b243218ac328831905220cbc2f880970366414c27752198cee30d461d82a506fa0ddc4099219246718bc1859341011e024482252198c5a12cc18c92a50d9e0a4402d920d1e9a0cbc2f881a502ad483607d93509e8b18d458842a5986a19dc61d837d06ee15c430986090c2a0a9434e842702fa05ec8ee920d02c205a42a0809326821144216808d24323d14317935f244313a491d521989a613846a787cd1b4a32247348e271ce2397c01d818f015a0f0413c8000854b19dc3098c3518760df440981b5084e05f40bd91dd054a483618183091eef04740a842a58cee30d461d837d102606d42b883770c26109c8ee817b00ea18542c9860902c20a947a2935f1eee18ac1899323049a115c275c4eb24753dde0b2918523f64b3c9a34f4582c20c343178651065e024404c8295049a4d1a152c613084e05ec03a86150c120584314862d054a4d7c18988d72646093422b91e124750a9630a86090bf60c3c7a28045268e075c6448dd11c4e39947388e0d015208b42da82a49e8b0c3c316862902c2481c9a380430122483261dcc3b0c26108496c923326b20c6261dc81302d2058490c85410d3a111c2104c35a442204c96f81692632150c9b383eb0a2a18b418c862908a21154367859106fa126404c8f21063a146450591e50f4a1e445888aaf15ca1cec7a24c05975230fc61d8c051eee30d29b3c44707d6108296fd2df1a214d962268542a6c7115c04d53618082010c0ab52ab8f9a2412910c81324420df41bb85710cee14ec0da85930c26182430a83b5084e4aac8ee934d1c7a327474a8ea11bbe0f04116899aa6bf01143679357a6820c4a126c01703de093404d5323a6ae4d1a98bc0c31e9540266a78df11912389c68f8e4905020b3409980a9201148ee6a78df11912389c6d2878d1c912d6e31986390c6a2d6a910c53b244219da919d1ed012209349a34393803e0e4a910c813243306d4773c6130841204e773881306f2486425392330c9246149a352199dce0e041bf88130ce21234910853b262e48649a68f0d1d41204e7738813244312a462a81690a2a11349974813902619da786c46508d22a6a409cee706fe0e0491088131e5e164c50089f713f211847868b15163a2bc4587851f26453c3691d854b0ea61e547278f491e1948ee506851f13fd40ce58b851f15d9204e77383790702100c29d8a0120664d349a08e9d103e20bc1f088129e6703dc799807f030d488615e92ed20673b9c1bf83810a7628049a6903302b60c5418e85930c1248ec91e92d71d4d40ce9a689f913ee11848198ad715be0f84910503393fe3f4c28d9032a6bb15942e685b8a64318e431b8a72a443152c91085029aa32b8457789171aa229f2773d1051dcd48662ca92189dcf4c842d18ee709914d369ad8af3266b146c572521995c22afc5778b1316362c3428d93229dcf4c849a6867120be3b9c255848d262e16542f783b51d263a6499a84691d4a2bcc56183e124313a962e78ea526b7148c28f8ad6a66b2a6c54f933515413a665708aef16362aac58683e91d314d36268934d09914c8682f93208f6b118c3da523d8b7e1e4c3b68a05140e28342b285db22722814503923d14194d661618392a62f2b9c56c8ab715f2) (ReplayFast.packedGroup 6 0x4c500404b9d724bda009c013200e012c1b482bd13fe28344f9831f24510da63ac83688027012c15e9007142e004c36c89fe8027285c803804b057a004a50bc04b0c5a4f023accf2f057a0b14161862d18aa05a428a853926120244045802103a60fbc03f81848e7f0dec802473d82d20c52370c52901a9012e0258a008d9b0dd426746cb9f72136a15dc49d01ab1e4c3c887431d721cfc280404b940e012c80380d505763cbc47e81bd141a18cc28f8fbc8577012c8038a0d0c66147c4fd87a5063a0c540ad8f6a81ab012c80386cb0592157c27c934d141a18cc4fe875909462fec7db815b0f521eac78086e10e7a075c06a84db05761b348a946cb8096401c36c86ca8eb30c7418a872b82b6426a36cc9fd13e6146c2518eb321361e443cd815b0e761d5c78e854d1e6a23f2365c04b09f2401c009ca0d13f61b2c009467f8db215aa025c04b0cfe475433f804b13fe285c0b484af22ba0c5478085150a7214dc1928017003e4b741ff467f8cfe28344ff8169062a0c744fe89fb223a4c4496f404b809627fc35ac1690d6a4572025c67f13fe012c0b491092632144c0da86768cff19fc4ff46b58a72442233fc4a9278114861f08f468a3b080c2c8436982d218b431582bd058a4f0485d85150a724c24048808b10264efc9638759268d0ae62589140856f147c61a8fbf1e71004e4ff8a070ffa1fe44f9849d0abe18e475987930f361e743ae87330dc21d5c38191cd1f9a12fc15b82b906ca0d741b4867f00261cac35a80ed037a0cec2a685510a421474058846d053e3e7a803c04b14151b663b086d89ed742648b24f219f521cd2781d2730a993a960de8c69026634ea74cd3a322b52e761b2836317391bd68cd877a8a57021437a852a98670af497d88d697f718f425185291fe619b250bc01b2689204e0e9939a8cf730cc8f68c3c8097012c5004473894a0ae43704423a23619b2025c04b270d08e67db83350a99012e025867b0472281a025c04b14064e1c5038a0d0cf6147c3df84230c92157c2e78813093a11cc50b87430eda30d42dc815b046e3a6418c89f3056a18fc3704a178efa1ea430083330cdd11ce2e7855f0a3e2fec47e89f3037a0af42a684730ea2056c50b48138b9e27ec820905f102627da74cc649057a0bfc7a686cf063119ee33d89fe9bd70a84300481386ea499c9a0881297f7127425d851f0c7e4d7c3d487430dc230d415a815b2419285e3a1916488e711cc18c862f01d608dc24c91550e69108e211815b0ce219ec5068a091aa227fc4fe863d1fa61d243d78de51f6e19a418e85cf25fe285a3b1c51f0a462fea211d3a5084619ec3b18a0c9aa3147c80347638ce24d343b182bd0c964bfc9cf831d260a281c1ab91cb0eb63ae49aa85cf0cdd1d8e9a686710ec6281a49ac63d0c7e29ca3b1c55f13fe27cc50489fd0c7e37942e784a30f521db4370925f0e69177628f85231269108e5068423057a1774365c31f13e5177633d8423269a283423982c5057a04a4316853b0ce2281c6a887631abe39f46c693090076454c0ca829900c6022c04c82710d963a9c0e984950bba36f475080af0109354637d80fa8ec7281c29d80950112025c24a85f513ee28242348ea488e7060c99b8095034a3c82211cf010ce2108c9779109003e18bc3238097077219ec29d920d0df61d8a211c42308e51d8e2f7934d140e3a9c7498e9888e70c643678f030cf614ec02e84728e6b157c2dc4473a69a32746ef8e030452262a211d3510cf63c0400f801b0972131c39a842308e61082211d3510cf63c0400f801b097218a433884c709320c5418e83190d9e08dc00b804b08463b1c19381af23ae4e843b184591406281c338853b0abe0c046f585b91aa23a4e1f485cd162137ae3b6877d0ed21eb43b7873d26aa48cc9cc47639f860f7239ac01f1dfe101495c808d249519ee0b4867b0e6a19248ae84af0a7214dc28a862f258e0ffc15e82c506964c249a3905f011603ec3acc07f030a04ec279473582d24f04314862d095212dc18c93bd0d9e4d1c3ac93190a86442404682ff00fe0be46f581848cf705a4923876302d2012c9dd84a9096a0e1c33d931926ce150a33dc169277618b478084a9096e4a9418a831d063208dc00b84990ec6012c28983df036a4c341f5867b092a471c0c18e9324f605a428980eb07be42543b78735097e3daa749ceeb1d251d8e0b48763272e19248ae84af0a6e145496383ff09e600741a5934723fa04f409d83dd21f606129cbc16900964f04314862d095212d47808319062a4ef400b86cf05224d1c1c4875926324e5c884854305fe114417c813d07b91d660b487590a254f060b490bb0a2a4c649b253bd82d24832923c64922ba12bc689851507de4d0431747638096280c0b49247275a4ef415e864b1e020c6418a8017003646141488327254a1264931809b07d610841ab8a070ec627ea9dec169277a19248ae84af0a72344c28a9109277f0fbc9a053bda48e19c49d68169277618a431684b506320c5488486cf05220c7404b81c3263217d40c1851323ae03ac1ef8f6b25bf283488b89fc9ed72b545678f6b1599491e0b492470a2a42ec9dd83ef0c924b7a923c4a9248d4eee0b4851521760fac98c8542a7730d8c7e653b7a346181a860c46921814ed68e09268a767159432185cd2763081c2bf53af827e))))) (q (q (q (ReplayFast.packedGroup 6 0x50e2e585710b2a16242cb85850b0e050c49ac80f0041050e214801906aa050c25a8509891a1244044938682870d5425a84b10a1212ac316801908ba3eac49a8143063a0cb40d581a50112060402d80fb025e4c6475f9125257e3a1c74a8d091d4232741de877882870bf417a83090232050c09f8177030114262848545034e06127d5c3290606397c6f88e551cca39247378e2719d600fc21b8281033e421a49ad0a90ab5219608182630e8a45ac2e08249048a172c2fb821f012e11247778453216a025c2b8835508ba18a431684ab096a12c40bb88651f56168c7df893523b70bfc17a4fbf812e023407d81d3030124d698c92f7126a4d149a68f0d1e253eae54b8a95203a4792432c17723b6061c0e480fa90c319f428c8e3110ca148c4304f0b840e3c2a081c10304d2183498841039f7e040c2ca84938b2619da081c5c9089e124c0814f6b9ed63eac33e8aad15a62b0479b8af09f572abc5798ac31e6e2b527b5cafd0cfa2bfa249c1f91f7e172422785cb0122022c04a85e9051a0a5c14c849307f6008433b8167096e168c32f85110da218bc2a189e581c213ca249d1ab092617243a283fd0a8200741a992dd1f5527664ec89e51ed627829ccc3971d214b762e491ab09ea15c433b85a325b92d362308b4ca68b2bbc57d8aab15a22afc28f8f36a6332bfc5578ac313622c6c56a8f0d05420d7c71952dd8cca46e426482f325ba04049849319268a4d6c7868e6aa68b2b2456c8f6b893a14a47b5531995f62aac5688abf0ec63cda984caff155e2b0c56a934d1e6d3eae0fc82c71f5618ba7dfc5c9089e19d4988874526324c240fc85cb1f7e17dc2cb858726894e5e021808f065a0bca9a2c64f0cea4d129c3d0a9013601cc8ed535f85421f929a2c673152e203c54a865d22b20a74135807301364d141fd81630a6200849aac4b70a214d161fe8353268947968ac91e4a68b0a7413580730136407429ac535024613da80ec2a11342268c9a289b09f7f17242278675262215c43a29319261207e433985cb0122022c04a85ed052e0a642d7901d1f7e2a5a9a8c6591e8218dc948c635181d3efe2df91571f7d40761fd802102ce12dc288852d0aae154c1dc818307ba03c47bd4fbf8cea2a5427a83fd003a0d4c0bb84c91f7e0bcc18481c90306407494883dc9f7f4d4408e8fbf23714d462a2812703924a442ad53458a5219f298cc07923560fcc14682b10112072c8ed531184da09a4039930d851a0ac2984c7450ce617240fc8675089e4c241fd930d096e0084048800d0bee165c42d530d87f6113c98685ed0b0a18bc1639205002a42a2986c675089e17dc048802102ce144429685570ca6481431753098ae20c0c33a844f0b9613d41fe801d06a60b1c31786310b0a23442fb8ecd0b5e022c9848de3152226641038a6aa61319d498484591c9e19643cc86870bfe2a52984c3dd1ef607242ad85191c9e337e33e8a988e8b092c2e2874502d2337c18b8299036641123a2c24b0b8a18243a252ff957e118455552f7934a2bdc5518ac914ee2adc57d820706be118c6fd52dd95ce2ad45778aa1158e3c345a6c35f1d091f1e18f82b68e8b1d1412585c50b92113c5a683fd06a60d2c97b857309ea4c2433b862b0b2a168c33288d10bee3b34810808b012a09ac18b805b0a8205ec276913d24751d1612585c50b92113c5a683fd06a60d2c97b857300321d141ef85cb0ce6182496e8265051a0ac4854818502b62bc43e38519163a140c3a487af0cd218fc53f52dd969a092c2e485c5089e0ff41a992f70ce64bfa727cb19054226ba614d2f9184a279c5a78c2905a630b25a6c24b0b92171403c91ab07e209b4146861103f20ac404380c1004205940c24745849617142e4844f07be172c1fe801906960d4c2b992f725ba19d49868265051a0ac4854818502b60a743e385190cfa2d3428187450f2a393a986c24b0b8a172422783fd06a64bdc96e865525ff0c0c00c826b00e64bfa984c319062605847c352ff8cea4c2497f8e26a6130a6477290212152156c2cb8490a5ff0c5c724817b25f70cdc6d252f78032092c15e8f2322820c4c19290210136183496fc07304d54b7612585c50c124a6a5a6caf31e820cac3cc86870c020c7c5a652a5a57e19a2892cc2117fa2f246168c290a4618f4892527ba176344425a83fea00f173c7894f1f802619d478f5005a00e443a78fca071e3e4014504527386660caa934c31f0655491e8859246a09313cc82484eca4cf157c8e4525f8c6618dc60b524786f611f437d84d1095610ac210817f1dd2156a3ffc00d0ffd483611b920ca20f05a428a4ec1802612a40b48f01003e441a002c3c100093a6674c8ec0a20f3154883851480030f04000520d87be16f28f6c30905e5466e0458089065d456e1a483b4a2ab157c2db4bc787c22f1a78dc5291e352d6e5ad8656a23704246a750998cea004a803d1370e69401650691111fe70ccc9bf4f1b89463c6a50bc365142d3efe2ab939a9f7314b48ae4d298eba49a2690ce2f1aaa323c6fb8d21007606740998d289e3f3c7c5054f6b8c7a1b2c3344f358c7a18fc5a54be3864a0c9c5f14f1f8ce6004a78ec63d0a52128c7f9866897f702342a24be3802605a47808f1f002e026c1f5852f1a21285e1b18b9e8eb312742518be28db3121423a809a86d30c7c5fd4013a74a) (ReplayFast.packedGroup 6 0x2e6c32e879b0eae2b0c2a58461155d198e2a0866321c63efa002c0a90009198e331879316b62d446268bb117e62f6c39b8c3e91b318242e185c5049223626f7c6671bde018c6bb4def8cce37347218e471c3a470c6f44de38af215ea6e9c22d044e31c246cd0f9101e4ac2463c8d9118e146c45c4dcf8ca212cc160862e9ae735cc33449b9936e147c4dc4da3901e36567588df3004114265608afd15a62bc455685091e6d36460c48187038605da0a1c60902850d167138d1f1be236947378dd1191239a409b80ad0a920d125bfc309060604640a84b7b96f62dfa6bfcafd15e2147c7b54d73a54e2ca428f8b2696f72dec1af8b6a9a832a1c542835f150534f65d8835f17e534663288f4c98532b0c56a835f155d043632e8af3021a2b525c4cfab1c912d9e03c842696cb04741794b4199121afc6754b258c5a0bd24eccb670a522d924ddc31f164924ee0e4855a90b7216c49d87a916fe1ccc7e68b8892774a9c597485ba6123d02331c73317163f345c0450995e214a45714391921a14a448542d99c924bec71341438206170412482450b961d140a1857310b614242ca85a30bee087c046809708aa114c15890b504de42dc77782d9069a143a16cc5a323ba025c3398eef069a0b640bf86650cbe13b41c8903d24750e4604b8177059235ca16cc09705b20e443718125060248ea1c8c7ef0cc61924096815485b30de41a6809702ee10b42d1864b1f2a364437182c9091a0b641c8893b13b226ec63f8d1d026e367a4eccd191b3204dc63c493b891a24b4614892508c624fa1c8cb411afd0b66164848d05ba46e47df82d90bba24ec4ec8391268a2f9615089a497bf2f7c2948be4872335d463e83911b3927666a08c5d1a7a08a44ec493b9d4a3db22eec5dd127614a449b42d9a67a0b6249ec93d1273146c49c4d9185920bfc6b9c42d091a4bda6b2cde31b8e31e2614cdcf1c8e37bc7128c8704ee02a48124b41a49e26ec72385491b3d26ee19b8d911b46365463392dd1ac9142608185c10a123dbc2848103048a09245a085c10286216c2b98745254a165c2c289bb095246724ddc3830fdf0b1c7ca45099682040c12285c10286216c2b98509216e165c1e685f708aa1fbc06b90e109de194a3f7c103048a050c2b985c110b6142485b85970bee02341588455085a0f641e683d504922d0410e85cb0e8a40741948303224a374c31786310ca613bc06f91e5163a30a43f78d7313760c7c8048e449ae7388c27e8d728fdf1fbc6bf51e586060ca432c87911d72479495392f6a3cb19644e093a522b22a526e9c0e701c6374a892c0e101ca374a804c4fd1aed374e18183291ba6350c6f88c890456402280ec5970ae6407408b80e101c6194c31750b79e0e12b46f9c0f509952d0608185c11be62d047b7c167096e14525a0cdf3020609142e0814310b615cc12485cb0e8a4a945a085890b2e3dbc07d837906124e5c0104f6f8cee41b41ab80f707060d342878519152e19f485b4df3820609142e0814310b615cc12487450a1244942cb85f7043e023404b842d056242d46f980f101ae47b26f9c3d907aa0b248f2830905e6037c6e9c30925ed35fe6458e4b1be635fc7148dd30152371c7b752f79c4e39247348df1191235f46e892dd845602ac7b7c1d91edd479608a901ca24b0b0400a85af1e0e3ac48a0501d87b205440e4867690b701e41379055084d14260a185731682040c1228249254a16142cb85870bd60d5c2e5874510b600841bb834d06f2142413782b101124e1c2a092f701f6438c80e91e5224a4afc7b5501da16e2c72284c7450206091412481430ae64a942f585970b0e161442d8b4100420ddc1a685cb04c205fc28492f69f570c7c59745098cee216c2848fab25ba156c28c867d203a2b0458c8aad08c638ea96ed1e5163942de32e87930e6642da5a0c7450206050c12282490ae64a942f58b4100e6165c2e0885b013600841a692dd02c6145296ec7450206050c12282490ae64a942f5859710b64b749cf867685b339bc16c8e7c975f2ebc2308bd8a73f42a40c152dd8e8a040c0a18245049215cc95285eb1682165c33b807900e612440bd92dd02ed42de5c38f0917012d06122826f0562021c85b4b35969e2cfc5a08b351e6e2d52984d2690f261ccc5918fcd164d4bde1638f950042216e006885aa54b17dc2d780932351438606d80dd0c5d3cd63198f34a16f062485486768dc7023404b81d28287040c371814304c64e7c32f92f68dc7050c08182630e8a170412482450b964c241818309058204549d180970bd6112422a8453216a087c87082fd0c5218c428785af03e242dc2b886e3135e479680e91e48dc71b8c1ee51e5a3ca2a52371c04903aa156c80e82350dc61b9c75c879d26a22c749529124a03b393c80e8a94a74703c416080150bee45040738f3b03014c260a1810304c61d1412482452612025c2f5844908aa114c85a821f0b5e02349d193bb05e6035c06f8186a77715c432984ef022e492a9d2c2a115294e8e9cf92f6a613040c12285f70b0a4c229d0c05b038e0172984c1030286098c984939f81ce4c6606e8186a623069c2a153098206098c0a192f78c5e036c07281869e77071c79d4865834a0cb20a1c10304c61d148b585c10492091443285eb02854b760d6855aa10f069c0c14fbfa6122bca7d5c535270d)) (q (ReplayFast.packedGroup 6 0x142b982630206099400e801f0b2618b41638675072a184c30482cfa1fe01e416791b90f9a2c545878aad15c64b5c7944a2d955e2d3456147cda372197421d87930e661f345468523158a2acc5a68a9e8f9b30a451642cf87be146421d82cf162a4b4c58742cf95fe2b0c69e82ce88772dfc57f8c29059d0e5633a862d003201cc03c91dd06aa182416b85150a1e05ec0be8163206e44ec22881510136134c18482711ce2347c7328e271b4a353c3e6806708760e5216bc10d05ae216c5bf8b8d2066147c2ed8aea85af2a346bf867d0a3e2a2a086cc29021a2e6a002c2d706f20e0400286751b1e004c03f8087011202349a08da307fa374a6d1c1690952144488491d50a85363e00282d706f215c430a8269048e368a43ac875213621da16bc59305ad35962f285c298d7353c6448e271be21a5c6d242d7800a19d416b801321f2374a16bc0050e8a15c430986090c2a01e41c1834d0692006400f807321f219d48ee82690486276c8838c6b1f2a35945ad8de309a637c472f8e711cd232246e88579004e0b5a6b2c30906060b8c3f592030a7605849b14c6b93b60af4188830b0f1f0c0c3c740058b260012602c64f145218ba5c7c6330cb619f43c885191d7241e46b949b3863e26ca5adcd6518d6371c6e04a6785f22996071862e94bb022c044832c949319443f58309171d28b656a8f0915c9001630a800485cf194491b4005800a0b9c87f90f90696107403f808d265e47d4254807f0116022405a808d145a0c0c1118ea50a2219d419691dd0a8618242e282552442461a516c07f011202340438fd906ae28a48ea86750a8628b45068a671492148c52e4a2d94ca28b4533cf410f321c6450d8a27144a28847548a1c94c7198c33e4a29857e40221a2c04501224e5a173c67505cd0c86287817685cf182400287ff068a374c2b891dd0bf6159c1908407083e0ddc5ad8a6714520ed4531817b02fa05440ac80df227a0b9c16e82e50042481c3174a63945e144c5318a419cbe39bc6be8e0d1912389c7348e71007e10fc6a88063033209fc0548682945347747b58a29060629045064a29825e0b2408e8a29145d299e8ee8a6702f605f43d88f6b02a2056489e82e705ba18ba5adc3091c1a32247138dd11cca39c413f8027045a16d47b44a67a3ba28bc520830914c70c0c9d7812f059228a2520c6631ce128a63318de11c7e327c6c78d61004e02a41168f728cc7289c2ed8a288003387463f8e43016200e400043218c1200143ff8dd30ae201fc0458089011a02d4196905306420de479b8d95003605dc7998c04864301fc0458089065a02d487d835723ba0e0c783801f069a087c520850f02ee4e6c3c78a0d0cc60c0c6ea8b5b06424d0a520c5190cc728343318b7f14ce176c53146638cfa29047a6866314b92d4608a815094bf022c04685f8868b374c2b8800504b2022c03f90cf0cea096404c90530ae20964045807f083e0a4414982710132025412d86cf23ba421c2a18b5114be144c0bd817d145e37541a290b7833e39226eac309060604bc16490b70cce37546478e2f268602a499c50b79bc238fc64f8e051d4602c48124a5f94be3544500508780fe107c00d91dd210e41e40bb881309de4ebc3c75087a3ba150480684af02f6461c32884e9203b0c0c91d4dd38c12170a529ca5d0a3e294a52fca5f14aa146c5254a6594be28e45258a4314ca11849cc4d659ba63592002c5710009040e08185c4a0130b040104f77888e123a7b7c297043d3db69a68aa29ed705ec0be815102b204741814f4d8cd218ec5ca46638f5e1d5c33142cf95862e6c56a82cf11b2187425e48d98cb61e6c557875725e5001603c88d9000a43e41a5932f08061134254851102fa132a002c67500093cde25485151d4b05f487a40058c2a00126f7c6330cb61e443cd8eb90eae379448e8b2116522c7c0de8e2289d7421c99b400591b209a490a8def06f2001430484eb04823652275c61304d248544ed80731d4a09740f689db23ba47542538329060e461c869817d02fe13ac3c74ea5876a3cdc0be84c70a2a3a9279bd21521ea3a961848de38a76115c04d818b1bc52e3e17c8b8f05e9378e7138e691cca37c46e88e5f1ce239bc21980b100ce378a711c4610aa137be00288d90c2a19d403c8383003e09a412e8095052237ba6f9c30924752f7e2918bfc97bb2f745ef4def80e6074c602c30905b12fd66f88dd1045232223c7ce691cca37c47248e5f191239c46be82830af2065c3c74005800a2fce30a8268800b236403c8609000a026412e801f070619d407b8f2f0c260ed422b90f50a75198e2a584611505001646c921500e6477400280f70cc6132a5c7c291035e0cb25bfcf410cfa1e6c3ab8b8d17321532331c0f71d62090404d81c316fe0562002c9db04c2236403c860900e60d5c8ee83831e0e007c1a4834d04ba025413882910cea123c33180050a2a143c0bd817d0a862e3c7ca91dd1eee0b1a5c7c4e902a12e365c68b8e97330cd43d2485b9732176c5ca400582ee15040028b508a4f39b43338e46800b149c5ad885b0606199c2208dcd1c86391c70e8de9000a31fa5add0e3180a2f7c7a087930e6612f47e6849b17e9149e2938525269a438c42d83031bdd2d467538ddf1c7a3a7474a8e03193a3a8421d80058af2089c002466380f2198c28785191722) (q (ReplayFast.packedGroup 6 0x39d25cfce411cae199c72c4b958a821a745c7c1b30629283e18f8a0e90e721cc5b54b8d94522d325c4d00b0a262e16223854297033a7c3338e78939306140c38fdb0a1126e60c28fdb030d21ce0008b8110e6170c305842690e7164c5c086150002182430985c5085628341f990ff07e221cc1ef89c890e719743c9873306ae21cc7ee89db04a600840b28185030e4e847ed89b913272d6c6f88e5f0af2264a439c873001a3f3443b4b8197024b646e94b818c1217147ee92d496eb3a1c3338e8896d7004c4fa4b558c32109a5a7c16726a92d3625791d2966b0a1c14685c494c73f742e249b98cfa49a4195831d062a0af41818b5b1371297e044939293cf2e9c61289e717ce2f245a7835f040e37d2421c7310b760034195831f1085294e6448df11c4e08ac4d84a4199d639a472a916f081e2e7a516cceb1cd239548b7840f174128860d480df0249287e00d81fa93b3342464e8e870fe23a824e5cbfd178e304a49ac741217123ae3198fba91b3100c1a58572826304c468b88eb18ad21e669e8bda826304c462e81371a7504c6098813318d121d65f48bcf06be2ea2216c29104b90ffe3998b8117162db43d38b7c800b0d4c1fe4001800a10b4000867507fe15cc7ef81f9099218b425384a91d620c6400685bb02b621d443c481385f20bd40d78126885b19d400080050ae610b43c7c62d09911e0e7a288d8885b0014000842d03f213244078eb08bf33ac4264442d8002001497a8005000207ec8828593003e18247ef91dd085a0ca452e807f23aa28343e68a5d076a101c2fd84d101ee184c8288309148110b68828609141a417c29d84d101ee17e2159d2f9063e2d5428f8b3480030004216800507fe184c0bd867523ba1e0c72a8c891cd245bc01480ab0ae605fc68f817b1afa0334031803903f2098c18c8317246a383416282bd05664cdc7ae8091025e37c4010805103ba0cf48a2478386060af418c82630ae510b630980050ae6000400283ff0e8a164c21646638bb621f2216c26323ba198c2168c891b4a45bc0ac8d1f026e2412331c26504c647740be86630632197415e830311a232248b78e271be208ac4e546638f223ae4132826302fa0c6418b82bd063a0c0c468923f0a4f3224713822b1be110b6184830302a20af4170831287ff19d449a8012800319d4000439381122fea14dc11d1a32437c086c295043d00669b285148003287c00c8393000200142c98a2d021a01d4773841b07d618540fd81e303ce3f7c3ff91dd07fe10b4314850d141a1ffc14d831d0cc60cac505429b8a4e182414d809b038617e618485088a4f0b641848303275e0bf2216c1e323ba3bb4288817b02c6026c304829b1b460b8c17882c918d50ffe87f85190a0e142c77683ff0a8602542fc8a0d14c62e1442d8b951e522daa1ffc1e309a6194427483290606353c7348e491cbe35f46448e271be210c40548782821b07ec8ee90fb00fe022404680b5016e29741ff843b085a12bc2a1810c885b078c776850f0a2a150c7b584e91be50aae22883b2821b043451285231441006600c8a2d143e0e4c00080050b2628340fd81e303ce006c03a91dd0c2610841ef90ff080a3ba404c8097085a113c155832d02ee204c09785270f1e39ec7178df71cea39fc73b8b75191d1e3e3c7866713b23a8c64f83c31d111e3e531885b1d4d149e3f583031392294c7374019945a287c1c98001000a164c8ee90fb00fe022c044808d016a02dc52e8a5f076615048c081fb0036079c0bb934726ee2834201878f09720b640868019060604fc33382c90a4d1e3e3f5878e945b00142b947cd8366150404c832c8033282c5bf8019065646e45ee87cd1b660cdc71a4a1f800a24d649a857293932894511922b143d24d67ef87598c1217121c9c001000a0e4a34bc3ef0841149e6fb8e2f191e36bc34b8d54859f0fec2e1410d9b7a4cec73e40198c663d0475d8d72800319d4002857304c6040c0fc801900f2164c00082cf021a0ecc83091f9076a47ec04c809708a20cb41738303087614267248e6f0cce39c2167c61308760b3c2dd802109d712dc0b3875905af4d6428a42cf96fe14643ac84b712690436132826300f20b3c03c810d0a1201e45c6810c859f100c08682cf096624d2167c60905ae16ec01082e7059d0b5e8ee8b7f0c5e184c3288329060623445c785270cce31fc7058e1d1c8a37a43e185b504562722000c0050ae6098c081826503f2006403980790b26000496383b3076a114483c82d6800318ac31691dd00021d6468980211452036c07280e10606055427547598a1e14441ff81671ddd10ee57f8a2d15a90e56315862d09d9000615a810d000210ec1ca8759256a2f9a1cacb7f17ba4d3424d8ad880030434315862d23ba134c1ca85bb004228a407084ed06520c0c7d58d4b1eee31fc7058e1d1c8e036c0728d771a3a06540998d7f04e610d400043958c5618b45bf851909d9006633a8395000a15cc131810300f2164c00c834f06a218bc16b850f09ca44ea167c32906062e2200cc0050b2615cc131826502060e5400c8073169a12d4309862f06aa18241fa82cf1b470ca446886530536363e04d85398a7230a60b18510971b2dfc9a68a8c96eb02c42bc9082969b01e416b47cd93b20d7c5b8852316e910ee08685090cba10ec3198791269a189c9708af8872b) (ReplayFast.packedGroup 6 0x10d40df8fe68d9318c44118091011e14643ec86c90c9619241978a49225222e23ecc7d90c62208c2698b408fb3208c291864b0c8e216429188e5008a010c5ba8b7a8e573c2446385508c6318c441e85191046011c0218523243918c64118093011e18c426985430c5618a441e87d50f4a0c7440590bb062a1cac40f4631915e023c40d86310cb61e4475c862b0126011c02187df0fb213bc2a086b510811f7e049808f008e010c6f287df10da13bc35a854097931e9441e48af8126023c3288bc90a8622ba424c31f10912f2632888b8915f011c0228e031d2a2e04457864f10921e945d8c0450086380c1668d5e973f126c26c4b818af219f2463c35708b20f72455c823118e148c28f88aa96ff1f4429187c896f73d4c3fb4b75808e011429184d711ca1fdc1038dfe968323c429188b69493212429188589483147c15d4a2da2ae19624f3cc710af2320a4ecc2bd214927263ae876d224226e639a81f1046e09a2425c84b1e811dc62ae87a90f561eb43ae875f0d0e4972051c079085101b6051806c8e3700ec7c7400780761c6a001c135000e0f0477a8771001e000c84048799a3e32240998d4e90ef147c79c4875811602342fa486f812a025c2fa48618b8a370c2c8485b824213cc15584f08fff048417c42e794520b9a351c2e30c5d198e9a0802101e205942598c128b771944279453783660cb2237c50f0a2a41ec0d6809a836b12a425681768003203c3ff8d170ae607e42fc800082870c3c0c240018b261ffc0008143256615c4911414382861ffc00081b5256607e421d86750c2a09ac237825d0907022c909446f8ffe00040a181b50c2a09ac4ed80010ffe4acc184826b101e017433a843b0dc63b6c0fc86090ae2170c23782cf00422d3c0b38519034e061c85a854301b629245208def145911be21d83fd003a03ec0c383ff834205da0dac1430ffe00043a292b303f2017430a826b13b606d40b4818701f6007427541b5836a0ffa21dc189030a036407d43ff8ae20c247328ceb0a4e3954206899c8757059c0788186828711bc1ff812f0ffe000430a826b04de276c0f283ab0cea050c29b84830ae210ea241cb9b00021ffc33a85bb048a465c30485710b8621845bd8b74828700043ff83ab0c2a09bc13581e513b60ffc0a1825d01160a4c02d8b9b025e216c33142b3858205da0a1c0010ffe1854137826b03ca0ffc2dd82450286182435141438ffe000430a826b048a0eac33a826f03ca276c1ff85bb1792050c87f84830c2615c4430886f05662f6c61f8bb110f2482a437d1b90c5a0a6a159c32905652186226869d1e760612159c30305662e7c4f38e4b0a3e21d2421d2bf17be30823f8c1a503011f366f4822918fd0ffe23783fe8d7f11dc8db4537830e06144dc80590a4e2d02237c0010ffe184c30a8fe108b90ffe33a80010ffe0eac95985710a6e07e409783ff257a10ee4ed916b04ba022c04a809905220a4c309805b0a8610ec35f866287ff14dc00087ff07564acc2b881f9025e040c122861313b645ac30483ff19d637c42378e2687ff170c09783031372465c34e83ff059e059c01080410e621afc43043ffa6a21e4c1ff8d4116e91e0e328872f823a13ca29bc7ff00020eac95981f90ae2185429b867504d6097414982910132025404589db091e1e0c3e685190e5d1f362848a988f070c0c4dc87eb058205dc718851916fe2b0c3c18b908e5f2dfc21d45378ffe00041d592b30c2a09ac4ed857103f2091433a86090b86203c29b86a38b860b3c1fc84af00423cec0b380f1022e48140744537a1fe120c29b8d190ca22d9408e862d0f9a13da29bc65d0f260ffc194880f0a6e06144e4844d1e7514de34e8d41173d120e18189b90ca204748cb869d1a6d0eae09787ff00024acc1d58ceb0c2a09ac71389db1be211be01e8275014617ec30985710c1239a472a8e71086a00bc20787f11bfa1e7c64486a327421cbc6d281b908dd0eae00087ff137204bc3a283ab0cea4acc0fc8169036a14ec2b8861504d60c3c4ed824306060af430986090906315c29b83b7011a016c3318fbf0d7f27645ba866719e639ec3f88c8e8cc738fc64f8e051a1608ac35f453786aa115c3148f3b05fa04fc0c4448380821cc4006848313b22e0443b83e110dd0eae3ff86750002317430a826b0486276c5fe83ab02d2457435a81850a6e18ac6898f3a87571ffc3a281b51086317400081f91a2e1854135824313b62ff468e86630e620eaa331c9db17fa347433183aa9a3b3ed419781a503090eae62b84b106aa0eac79d82d89a2f15c44214c5d8ffe000418182bd1372185413589db061e1faa421c7ff00024aca331c00d1086198c24141b5a70a06d262bc02102ca4d22612c4b106a9304e08b80e897f741cc5fd4bfd857a34625fdcc891ba22d041148df097d319449c147cb8f964a425f3cac91f9a2b9a5eec26d04de0a9c12e4bc98286170a5e3c1a522112ea6296911294c7016c0a847ff8cea1ffa512c0f721e9264e1c0842a8fff1ffc506470986f21c223ffc5930ffd21ce2f285c48fff2dac505887300021ffc1c092228fff000443987ff0ae6182453147ff9e8215c41bc87ff1ba6182430a90ff0b8a276c5d48a2501ee0c2402e89931ce128963cd8757031206dc50e8a1b1c4628925d4c2531b292e9e326923690e721cc5054b7596ea)))) (q (q (ReplayFast.packedGroup 6 0x444e0d98542a203092c2e450e385c60cba85ec3f30b9142d603d808b01723c5412b50b3884210a405c807aa1130a648b9491f8082365248ec91d063e247a5dfc4fd177d1fc60d587f0a10f17bc2fb844f0b9142061f685c2a0df0544180505584be0ab2804c08b04393eae0f19008914f0d241d8402980520f0c4534f5b8832124244fcbdf1eb609b2306c60d2619084611481d9004e227c7d540538422009c02941eb83d6087a809c431077a404a2d3c58720a615cc2d346d186921b42146c28d20a93ec60628fb09def14442024343862a0972089c1131dee0d0a833c2bf25a245027d8c28d1f61001e0038398a0c30ef481f504da30e0972823cef702210e7626b839ca06f15d44ed503388a60ee2814c1e3228540962fe922c9ee30bb40968a6581c22992029cf7100a53b3e2198ece8e5b1cb42f0501987a6163c89f83b2a0133e540104fab8156014a396c7070e591aee8f786bb22a532662c2862e8da30f343684c9380e60622596cb2d19260f047424b2d877a0efc64c4b2b863e2caa517c31f1659283e5078a2e97373eac5cd4b579d662d5a7faca2921bd3f9e08d81549f1f128c7c748a781564064453446d88da01aa7e3c09f2099229e20488a688db3f1c2364fe18612437a354c6a9000e003c1cc4fdb863206ac1894b29863e2ca24a2c1bd12893f560728170963f0c7c58f4fbf8b82109a7ddc01f070d3e6625388249f2711942a84f8f87c24e9c27f4f77830225227b9cd9f026a352a7b5c26b03f53da6136826f242a27c27aec63705a9320e00e84b50a2a320c2874f5384c20a2c18c81ab01353d36215842706ae0f7c8da4f458df60dec25592a29e6f3ccc12393569e6700840b793489e53007412582c5214e172418c844f02de0ff2773c24b0c463b6e13680b700f93aee0fc90ce9d530e0422e92b901453a961b291ca9d3f113c8104e899d122b4a342d1c10d093a261b28ac08423076411482109cb340c41c3420f84ea083a723c07704dd24f620f807c8bbb177449e89409c8b193c17e4e31a2560ea42d84e0b8c864ec2702c07304dd1d8614e87609c0743840104dff85ea0be40d78a6723aa049a6fec5150e3a143a6fbd0f1216537ce317859103d637ca6fac247063137ce14a82e9043937be231860685cf0b9c0104deda76e15ba6f1c3f31a21377e1af90469bab115422685c2971f06b45c74dd3895e00126e3c4a70f05370628f88909b5f18dc28d8f0e8d9718f4365866c9b47129c85e4d7fa2c247326bbc4a3231d35ce17f811d02a91b6e7cc83188d031b6c0fac68103e935162e8863b1e252c963148b249a83078c17691489a7b10fc6a246af832202bc3574a2d85260972312c445076d137631284dc83ef28b4303406d805a07dc0364051804e014269bc2990be934d664481351a9d348687080f89a3b17b412785c49a2f06ac187817499e713e40b94c9f832234d2071c0e30259320e0d6817098e301940318cae98bb00741c247ef803e00743f742cd9bda0b347214c59921e242c291891a984302ec8334c13817e0f6c24a91dd091a110c2144bdf83d20a3c10e49c39386022c7bd46bd8d7a088c071809502492ec605e8b8185120ac25bdd33716eb068c0c14b418176074a524c12b0112017a225c44b069e0ee24dcc5d120e223c6150878091cb0a347f58ecc918f27342b948c586964d6245cc441086a152a45bc0d7025122be14b82229157146c2a648a7885e11b225fc49b22fa12fa334c6350bb619a2451d1890cd9221e316862b09e121b62318361109317fc8d185689083173c16a9155081217fa40fc7650f591f7e1fd850e8fa312cc27947cfa0e23e8c89047618abe1d843b489b90ad51f2693585b68f73106c88047b384a2090c009478d8342030c7c9472b81623fd235ec1eb04410d0e21b83430731160e2e182588a4b00ac844877489ab1704763428188d24ed20efc2070b0505266f882cd1c9104ce0de854c806f024c04785431046052401b80430082055443c8b7f1cdd00de0a48093011e150c4118047008a010c39580370c663d043c88eb91036148c7db921f1d2a380c6af8d2f17620a0426a8b810196066c099810b03be1af201bc72b0292024c04785431046010c0208037116e1efc292878d0f923164098478d8ce21ecc048808f010e0114021804105fe0ac419788491a4100de4118047008a010c02080370a4618f43df921f1d2a380c6af8d2f0f72009426a813301961f3c0a881b70f1a228c87a88c50a9a1d443a787431d72077c7578fd31f6e0d0c8148fd48f1b135431e85230a9a1d443a787331d72077c7848fb7067e40a4837472b8292024404380470086010445c878d02a206dc39588f10f7e19c415887f711da0a846a384d71c6d1cae00688871172208c02380411d6e1e4c3cd87330eae153445590f50e56229a3c6c08f010e010c02087d103a604c20a4c14910791b260b492ba829303ac049808f0a86208c0228043002a005c36480fb025e206c291921f0f7e380c6af8e6f029200346de80a70fbe2ec4140878d204a38f46ef81fb04ca1de468447df8a461e9488b88a28d93206c36488ab0126023c2a1921f0c7a1efc41180431072357c3ea80f70f8204d47de46c98126023c2a184a90a221b2490f87d50086357c79681790f8204d46de46c99046148c40d46318c621b243df88388fb3) (q (ReplayFast.packedGroup 6 0x3ac87340858a0607d4269853b162e021458981911552180c58a86af8a062be475b879b0eae152c2818af91d6e1e4439d867d0bb217442eb868d105a20c42328abd22162b3c24d884b1f7a136435787178e2a404a301c19115520214589850303ea134c29d8af911721ea43d787330eae1c5c2328603157922e658b850315f220be9ba92588c07140c57c8603159e447c2a680eb036e25a48978a068e2f140c2a58af883230214589850303ea134c29d8af9162e11a47aa8b1503221ebc39c8acf0c0728944b441919626134c58b850315f24dd47db8a9316160c7493e864705fe235c8be821b0a8626ac046844705420ac47124085825e140c0fa84d30a762be458b882d106219c458a868d1d6e19f43c987910f360a144b487330e761d5c5128acf0936212c7de911f0a9622e426d8191019600cc0578ff701091786549914324f907d60fa8671162a180c48a81f50bf6178456f46fd863a433415e8a928bc3140c57c8b17105a20c47a0867d0f4a1e6c142831d24fa1d5c549854d0a9622e415e86af0fd61bf418990370bc1180e0fa86710a062be40de8fbd162915fe4ed831283eb2c5c2818af9162607d4581857f162a41fc93c8b0a8aff2c4c58b854f8a062be42d1859513562aa458582a108d249842e8860283eb2b7c58981f5161626ac2bf8acf0a9e2aa42818af908d2129c4178915009a152c3a98717217e0f22417cf2f12d1153e2818af9162e410455e8465105e1d443be87a90a9e181c19b866c905f0ea432684a709e606c4417875d12d23cbc26484cb06ae0dc47f6856f1b2a28a40f891870feb08640f7457f8a062be45898b1721822aa42bf8465157a11642ce8b151e82281c3c9870da1e20d5c981457f8a062be42a587550d0e0a8430341f58a062be458b92610ba2329c2ae8d450fea1ea43d5845f0eba1d7c89085690afe00d483081d903ea1c320efc645072e077a653c5d10ee24982071c0e3207a132a281c503222932561b884c8988b49fc18a45038a062c5a380d1590cb1140e54985030a321e9418e8f4124fa25a415e85030a320c540b48aed0dc2035456f849d1889140e33a8b13188e140c58b8673162a18cc64a833b212e1c0264ac1b70ce62c5433a8b130ab61164626450392d22c5c549831d24fa0af418a815b0cea2c4c2818abd0ce62c540b48aed1e821e4c3cc86e10e661d0c3438adf25da2b3c24e8fcd21260354204930a8a0719d458989ab054219cc58b8b150c6619645498ca714f60af43cc86870c0e11643c987432636325418e8667062a056c503896916ce05a41ef850315d9325633a8b1313560a843398b15162e18cc32c87990d0e181c22c879d0e063252653c675162626ac1508673162a2c5c31986590f321a1c30384590f3a1c0c18f8c95867631960db855a98b719ac301cf110c05313e3438c470c0d313645989aa989315747054c47854226aa622d2ed159d310e64a8e8e8cdf2aac5538a6d0cde266a35bc6b7188a176c62446b78b9e1744621420b988e313c2e68c4c82233dcc63f404f87de0ddc214400f813e008c027868f0d6e1c2c0308039033a10f434984d71ec2003c088820b073d1a0611381d9005a1a02628c64d09e527462b285db0afd207e0c981910f4911be23783f91b1d20162d080008feb1574930881f06d51e062e78d2923951cbe2e485c3052617da37ac6f50bfd1bbe2e888488477019411d46ed8182074a375c4f301ae412236ecbdf04461b4e14a83128d3f094c0f74691a2ea1d6a09fc55d22d5049625390d309920e1400e834909da13cc0d8813f024a1a448ea469986ae417a337c31f137108f630d8213a32617120e0cfe5040101be3c0866e80070a640d9832d030a05a43fa8003010e0c3c18e85cb0ce618341358a0b06562012001c2990366061419681690fea000c33a9038800715d4772809d053206cc0c2832d02d21fd42a38ddb08aa151432884d303120c3c0b282bd059227442d985e523aa1724397840707e21b6421591e703ae086485a80fb0dd604bc0a580c70c5e0ab426f8745070e0eec0378003047a1bb437786dd0da6084c65f81c1194d000e6608cd319ae31446548431000501be3bc806f0d321a7c37486d3047a319462d81c1831e070285acbfd01f51cbe328800523c60ff4397925a93a30a640d98185065a05a43fa84550cea34da4e2d0bd0ae646fc0f28263216922be2c488ae8f7b1ef44e289d0a0cb41941d846a1831e1a828f2caa5138f2a6c1b28a9c938b27143de835f138d1ef63de89c4a3a7173c39a45338a66156c22284eea387092c79487452585469e06c8172a34703640d08172a33b02d403e5197a0ca0ed270fc91b15022bfc572930115e530fe2e4826d089e47d2614c843187d14c62988c2898f331e471283c31c3d41e62739078a31f092c136518988ca17fa7e5c65905423f2a8bec119057a494a8b9c5e5214d45c632c8fc90461179e2f485e6a2d70d942b446c38c662bca09cc65d02721b0c3cd5161803a03e28abc44d22e130ae23e842a983b146c60b4bf997f2148c60e4c1f983e1d8c61542b3857a0aca17bc6290c5a0bda8a9cf6f0b89325659683c3192944ce1f091330a0521262ae88489f5701147d551499a6a36928a2c4a7255d450e15e91248dc3128c370513f86ae0f7c05151298b8a09a42e591a6a24b42ec8838b8f26c9) (ReplayFast.packedGroup 6 0x4a9c3d487430ce6258c7578e808a7f25844ab82c50c5618b40ad853f24fe25bc78e8e8189e2257a6b3cd33214e092c1898d399fb63e1a699d10104964bbc32582bd1e461b6c75a90ca993f077413d823e832b09242e2418d831a06540c7819b1acd063664f818d032e34e264fcc9f1a65380e125826a987319ec61c4df787a640642c7801f00b6022c10f4da3a11e41a26c7c09f1a79357604480970929356e57f852915b12ffe5ff8c2e9a5310242db4cd79e9242749ae4cd3a1fa42aa660d00900b532fe0208e02995312bc2784ca1886a4092641c32926824422351ca290d4531c61b786968d6f031424a420b8d6e082a38ec7b10e3a132a627c07b084d313603c92a2988f45846ad4c438aba4722616d0650b21308625680f8982709240f74b9986fa16ba5cac63b0a3e19b25c9cb3524a92be625384c91b8e2e4c6d1429b88ca181a06dc11d02a62be400d84b301b63ffc14d4b9386920aaa5b6c4a721a6371c44d834909912c7e58f8b6c96c3112424a43d787ae304a596c0bb00b52cae51491d4962b374471382271be12c4e18181529617113c1fe4b03848a171a56fc12101d12af63288ade802b00540208abc95f3047407e815295db17b42e14adf89e62b3e17b82950989299e5148a66957b03f40aa4aa980c613f421c852a952731a40a28d3a94cf19447c08ff493a33ae48bb49ab8c5613ca49ecb2b1725245674e8ea11a1232742058fc689b3128c29484d891d73cd43228b6091af1e9419a8fbc9173210c616489b81e60082425c63b13a10e7621e839c906318f4971482f87de320a395c4350e5513ae00d84ea905b09849a741fd84c607f20a0c14118411ee622187b889ab113c26a46218caa18823e5c17923451e2e0308c708f0b06a47b14755817224f23a9c0411e7d0936161824c8e9f11345ca470d8582299a37ec34f25311b5e31b92448d67191c8eb46af83d21302342c63d1e35188631987ca8a6b194429a4603857e45022ebc5b30f15175677586d7084d174e2538f2f19410886110821f059209c438d457d8b5649342d8441d869610741c2454f88863d6a281c50b1dd11316314889a89432cb46218e808023004472e449787b60f6422e445f99120e6676f8e6882bf0a54111410586ca37da042d2f30ea21d4c3ae8795253e4722012c085162a140c57c8b17020a057c58b80250a062be42a6808511d62c52012c4971552117c5678399160625a40128b13010a2c540dc835706ca2af423f8602893f0704137449788be2b3c1cc8b03010a062c58a445f810a2c542818af9037a24544b48f2f15be2c5c2918b98879303dc86c8000873325a40128b13010a20120dfc339092d04ce0428b150a062be4099845908ca2af432e8793140e2c0c2eb870d159d00960428b15004a3132099c085189a2c52012c50315f225a40128b0b010a2c542eb8acf08ca11a455e8aa90b2e2c0c09981b9a4721972012c50315f20f241cc81b908be06fc012445f810a2c547a487990d0e17521ccc50315f2021458a85d7159e0f241cc8abd12d23d243cd87570f321d9431a845f0ba6152c503843d00f215f431092948793021458a850315f2175c5678f490f361d5c3c985511f2611a455e8aa90d5e0d5c1be90f11605009641688311f3e1acc7cd802506ae021458a850315f23d243cc86870d5e25a41cc8abd140e0ce42a7845c87333d243cc868708ca1a12012c085162a140c57c85d7159e3d243cc87650f261ccc2628f09097a1884250849f004a0e641b58b16804b1e6c3ab87990e3211a41e48551004a06f407646af8a062be40428b151e921e6c3ab8f93157a154422c9303140d175614f85d50c011a1619c86068c0b0a742a7c4590c0d06c62ae92cb251a45aa042c1b116162a4c4b4850315f22c5c31d854f15be19c458985ef0ba2021428c851f22ba2bb2042c0851d4d153e0d88b0b162e18ec2818af90a4602143388b130bde174475341b1836219c458941b1952625a42818af9162e175c567859d155211a43028aed02d2153c55e835f21862b7c8ae84af0a32021497781b08a9f140c57c846912d2281c03c854f030a2c0c0db86848c0b140c57c851f2182153c58145d792d2140c5038af90bae11942348abd155201e42f0d10b1e89175e58b85e10a062be42eb854a8bc32a4c4b4850315f2146428f8c5515d9175e62787548a9f2c5c3388b130a062be42348595161619942eb8adf0a46153a2ebc67116262c5c2e885d7188e18122ebcb170a062be43bd87851d721d5c8bb855124fa06f437e891483eb148c7784139821204e20ddc5191f7906c631f8a7a83233f0475b418ba38249c20afc5230a3e2b7c576896922ba2a4a099c45906ae180a082c519162e18cc042c50303ea134c29d81331552021458992510a062be42698b171d6e1a343cd8739159e25a425485e0810b04cc0fa80851552140c57c84690bf62454269853b09f22c5c41688310322150c044818b034e06c40d6886f1dba36ec6ae8d8b1d4606ec082815f0bae17647bc41919552140c57c8469122a111c4d5805d271d04ce042850303ea134c29d8b1715f204cc58986af162a0644567910b157a11946a29258826707d4042891524a2140c57c8eb70f361d5c099460388ba281a0c8c50315f224540c8854b0e9e3ae441741918a062be42328abd140e25a40de8a931e7a))) (q (ReplayFast.packedGroup 6 0x16c0459181008201740f18cc10c9e04bc164809d165a018401d8d151b72032c21a871b033606746d580cf1b6d00ee064800b015a00ec00391dd03c6330402e805b2052020c09782c9013a063c0858d2b1a4610d420790848217063c03080cb0a4a1c6c21a842e8193002c003805b017e3a3a005c0ad000e47740f18cc100ba016c81482c9017e2cb400580c91b76341c8458d2c819f0ba478582e707250326024814b08bd002e0568083000e016c045918100ba078c6608575025e0b2404e8ed5165a477406780c902260ef4809800b0e221c4c77a87070216052c675410b8aea04bc16481ff194616542c980cb0eea042c664819b0bfa0db43d28bac8227032400391dd19ed03260f1800719820174596805b013a022c8c08575010602b403080c9086204bc1648db3031e1c6c0658d2502963952067ce3f1b3a338471a818f00c20ef478d40ad800e3b540568d47015a001c596805d0092033c0a58d4e819f054c7c28336815b001c76a8b2d1a8234ea041c0071daa020c71b82791d2d020e7c58007165a02b40418dbf000e477402e805b017e078c6608ea3011646042ba80cf029639c2067c2c903fe15c4067908b0eea33e438b86c0819f328c69380c99b46404a041c279015a0104003805b011646040f18cc10106193c16480bf011a022476a8b2d23ba02bc1748df31e160b9c7538cbf0bc60d341108425061e151421f40af84f20a1471740ad800e3b54056828504f202bc6a08e2e815f001c76a8d46815b001c76a80ad1a92270c71540ad84ee35846a08e7e8107001c76a808304fe09e470440839c7e09cc70d400783c6001c1388f7f2301001e0f180071efe0432005c19d09ae411c1ce400783c6001c7bf89da800f078c7bf8e8d1bee0754041819d07b608c40a5812f1de60f641dd81e300820e3c468821f1ede0b2404a800b015a10cc05784d7000e02c431040af815e02c410440af8866067401d867b1b0e35d46b48d6d0bfa019476740ad825e39b47128e5d0882067426b8007015a36ea041cdf707b608c4746814b03aa0f640f180cf080e0c6c740838f11a2276c10f810d010639a2005c6d502fa3daa003c6a90016001a041c14b02022af45678099012a172c77980af0106063c0cd818d022636c406c850b056502be0a58ef3019202c40578d98819310d40a58101157a026404a82c9025e0eec33d80c903f609ac0be8d7c819304bc21a82c90cf600ec02087a30daa1e2c6ba87050e3617f439480c908e2151c6c6853d220a03f236ac0d9056600848828ee08d7301840338cb68cf7018c7cb45e38c5e0d4c65f45078a0e1134002442f9d06103c67f40cf819e0c6e1188e8d0296078c7408f6f1ce10ace159831302ed044e08082c9025e01041aa842f0042032406c818d1a661c6c2a181128443170c78840cf83c63dfc0674209815e366a067c1e3019e16840ff411380ca018c6b840cf83c6486c1188e8d029623440ea81011bee078c10f8abd159e026404a82c9021a276c1c783db025e3bcc1ec83bb03e2080c089831b0ab6151427c850b031a08846c580cf04123e0a110c10d020206344ed803b086a178c6ba8063019e0884310c0af1b39178e650806500c635aa18dc5cb0b8a082c310803b0092150c2f19343033639ac71e8ca100ca383a089c1011de60b242e583bb00820d5401080c901b20c6c0c68d330a8636145c1867b1d22044c74d467b8bfa38f22f1c20b187219ec4f78c30887f38dc71a8e3d1c7238ec6ba8409177d0db621a82790bfa178a19fc651067d08c60f18e8111a207540808041046219446fb833f89e618b4173423183c63a047b789db11a2087c0458f7b03fe17142b3812f05920e3c0ea83d9077607c4101804907b637dc2d185a106da082c19f862104623f2432b436d9ede04344ed8ea31c7e39fc6988e1b1d2e10c4058819b01960194110433f821a276c4f58f3d087e066c19f8d2d1c76385c06580650546088219fc43f13b617f47048d1b1c6a01940658033067e088408584670d721b541b64f3d9cf617f471749eb9d1e17f471b4231846227aa78dc33f1e350b9e5f482e69d4f33846ce908b1a35361601d8d8509ae3a846c68ea71e7a38f26c2ce8f1b0a3a5c71b8f3d80c63282549ce7d09ae39da19bc337152527be8b885d10b9a27ba78dc03f087e3e720eac1e31d0204341c781d51f6634ee4e182d883ab3a040f1810d071e075419b8d4683ab353c0ea8d3a9e233e341354f0b8c5e3bc625b84b500413a7673885fd1c4d3a367bd808b23023a060f18f7e866f0cdc6aa442f886210d42178e8c9a67409c2ad49c3828a0b944e146b7a4aa026435b46f9898e3b8a29fc94912ae092c4b78d3312aa0c7c31f90a70b9619ac3d586f91d023f6c15a853f22e6259c78589429d03255c4a490a71d0234cc880824b0faa0cbc1898317058a0b0c0b983fb1e653a062f4853e9acf440422790a69a67255c4a4824b057a0c4c18e896f214e34cc2e58d668a7f255c4a4853f2201359e195896c8a7f25244ab824b12d6429c2e58943054218043bd853f1d7225bc9538955057a3c8c32790cb22821b6c75a453f92d625244ab89430542429c22785cb0faa259c6b383fb0a7e25b431a87009acf429c125902126ad14fe4a489571ace18ac3168d33214e172c880824b0a7e0c5c6ed829912c225541ef896f0be2) (q (ReplayFast.packedGroup 6 0x2eb6193809a975716ec26584c906ea201a5d2c53b0a8606b428a4b8d8b7618ba5c1c80709952dfe81d842096f718cc28f8f0e96f30f7c8554b6d888a41925b4c1b301352d8e090833e966f14b48de4b3386de1082598cc4505f92cae40d8510959f0dc4403470d8e1a204a549c4b1104928d628f8c551469284674e8e6882672abc50881331505299e3c88eb90f261db40b48de50a3242ec6878d11046e0f7c84a800d004904ce5558f410f223ae495385cb063e18e488789f7214e04ca508cb3315062cdc3198a1114ce49cc3804a678b96173c8538b3094cb14b46544a2980f20612441c88300f2226a50bc5cb1c6127c68798024887f173c21f49ef8bd617b404d46a1839206240c191dd0f0a0542013c0270d41141628285c29387311c9ac49aba30e096a476c5bb099523860458ed8913743d426584ad06351036206840b9136102c2048ce4913739442078ce6881b33a4731840d1ca50c6e18d818691074744265487d910a1a2a42cc3f30d151816302845c90ab01e46c8485184d209b441ec0b7056120e65108b7a844318b4616400d801a0882266c00d099920ce0068c909053003482b433f801a0cfa411c00d1e15206e0068ef085cf003417340c9801a032240bc00d16d9203e0068b2a9017003479f4807801a226a351c00d0d451fee0068a668fef0034641446f801a11ba3f9c00d22ad179e00685e68fcb00347d847e3801a42223f0c00d1ea51f7e0068f368fab003460247c1801a3cca3dfc00d248517e600685f88f7700349ab47b5801a315a331c00d0cc51e8e0068f3a8f1b00348f34761801a2e323a5c00d1b291b6600686d88e7b00345144731801a4e1a394c00d277d1c6e00692628e2f00349a04713801a4d22387c00d260d1c1e00692b08dab00348d446c9801a471a35dc00d13e11ab6006914c8d5300346fc4689801a1c3a33dc00d212118c600690a88c4300347fc461f801a3b922f1c00d1ff5026e006809a88f3003423c4021801a00822ddc00d1d6114f61b289208323146c0c845258d124b2a282ceeb0b2105d60ba85128977003403c912f08ba028c3c6818688e308dc14e91aa88bf01e4051818707be1412220c07904d910fe34387610c0110ce1f091b2885f232c93843ff89520ffa212c6c9220d0ffe0068169220e0fec9a443e58c5a441a157cb35055d0e7622a900c871f2e9450b8baa86db003477887df00410d161238079068a0d341a98428868b003462b8021061e4c6219bc00d1a1e42ec1238ef086370ffc0c442cd85be2f7a159c00d01fa008475882a386ea132214fc00d00f209b404382a7055244bc0c3905708ee2d9c1f6844d07d60a1487e8bdc850b006c12383fe84f303047f741cd8f6a195a048c0c51fe1023e06b8126808b299409340438506363a020ce5f1be215e473840378c5a26aa00bc40909fd00566338c8b0a92321a006c00d0fc2010400a8c6f00860f9200ac0150fc208ac3dd81cc802b00dc3f080150122023c02292271b8a1a540218de6801b005c40781ff002a00342d18308839b1f840228dcb0452379a0cdc2fd0c5a13ca01bc037001a005418488230f7e146430f8b7e806f19cc01b4093863a1cf201bc0150612003200ac015006d010e0228041045a089c63a40158cea00340498043002a0bfc2d441498c6a0522023c5cd0049010e0498043001a0bfc41c4043802a024c4148f490f261e443b68eb90ff61f544058745057a0094992883c802b003404982ff10720054049864f008e011475f883c802b1f84407859b002a0a844194015808a024c327804700860c7472285910b96203c31680150b36003417f88391066206c31b8700829317343804093801a0c0c3398036810f01e413740378c62011c02180371a2613ba00ac047008616ea006c0930f820054043800d102d021e0478087008601040cd815701ee074200ac0410086055c0e487d4801b003441c80930f82052441184bb00290526049814901261f042a38037008e010c277819b0a3203ac8584149836e4d843e040158086010400a81568127003441c804300824524048808f008a010c04982c9065e05246a74093900e023c043812f039a010c020887902f20114179831d008e010c72f8d4f1afa1aec26b8bc8802b072400a400d808a010c00684c525de0d12006c091011e024c1978279050a1664006831f0e610036006804510fa448c3f2428584f2024c142800d11060a7c95387ad0d0e4d7c300429f808e01142e585d1249a21f2142c0930e6109e682780938122169404382b10b3a023c0228043065e0a7c142859d0b4a0244047832f053e024c2fb8087056209e442887e30ba248c471542798b3a1694048808f065e0a7c04985f7010e0ac41dd831f04f10a7e022885511da23843f9831f22450a1642c87f70542350a13cc047008a010470e8e4d1c8631fc6f482a1053e0a8c69e4277859a354a139c22d18e908c65498d54844318b4778820984a60c620eac24b21960c5c15e81b31f0e429a0cec4a91d69066e020804302a906360c68b6308ca2da20c6c46108d22de2089d3b30e961802085c5cd019f34a42ff40c9a30a490a056c6ad02b9020e9a68d5b15cd00ee8ee800704dd002e77585c2800f37dc003805b0016022c2c491808017001c02e800b0076052c72f403b8016001c8ee8cfb0192002c0568083000e) (ReplayFast.packedGroup 6 0x6ec53c865d0f261db43ae855f0cfe472c53881f106ae232c66b41bb821219743cd87570cea29dc54081bd0c6643dc5358a750376334a084c40b1b4604241688d6912350f1e2b8845c85a3042420589168213042470d81091ad2363431c86570f321a1c3b289b105424ecc45986010b96116431c865713620a843c88eb90f321b946b082d10c9a165c557804d08c608cc561820308ba16441ab838d078d0b4632a830715ca165c5244109881628246f98da11b1a102c31c86570f221cec37b8eb90f261d0c3998d4915a22c6c6f292690a32172c0848ae10b2e2aac1688aef1f722a52168c49d1ea23f34075835706be117c55f4109863e042434284dd152a0b44577838d04064b6a54ecac908d22a72740d12f1cff021c13c84409b4336842058e249b4318e432b840b1b1a39fc6d088b308b21e643b293b31ad21e4475c8d610b2e2abc2318e810d8d368673f8655060e363420586390cae1e4475c8d490b2e2aac0268da09d030e0422e4e3b809a32226f9c40b253536366c6840b1b4536362058d9b0c72195c3c9840b0eda36346df8d691b56382431c840b15aa04143634dbf8cae1e4c3b68a091c762b426c6c6390cae1e4c3ae91cb06ae19541838dbf1b1a37ca6dfc6390cae1e4c3b68e091b55363631c86570caa0c1c3c9875d23960d5c82f8d8d1b7d39fe20589ad1ad226c2736c26d252e09ba72ec6390cae1e4c3b68ad1160a38ee0828e09157d102e2058e3a9c7f3ba487e4da180ba32222c0c565040e0e5c2c0440b881619544024c6788ba1e345b3440b8816259420586390cae1e4475c8da10cea2c2457a8de518ce2a3a6d0c40b0c72195c3c88eb915b619d441ccb0925fa2bd2205ce3b1b5638fc41c8655060e19d431c86570f261db47048e5d1b42102c7214e5d921204144834e439592041455b440b8c72195c3c9875d0eda38248e5879b0eae06f47de85510a32102a6d0ca87020a2a12205d15d21fa102c55a90f71585102e1ab8409081642546d08073046e48d40e94e3f907218e432b87930eba1a648e54839907238ee32a83070cea073c533cfa51b49238e4718ac4907319d431c86570f223ae432a83071072299c88d890f25fa246a533c7911d722b645448ae51bca299c9ad46058c0a021a51ec469147938e623184169c4b282470dcd69141935266a492a71635385e2f78e708597126c31c82ca9c1f2b2c6db8a9c9c13459c2af82d51bf307c41ab898096eb01cc04d48e38eda459c2af82d5119607c41ab8ab313023c7c544412b825644f445b8b748597159447183970b020b2c3ee4a499bf2292488d4df9a23604ac45b81a3026d37ce26491050956100c732890707c224326dfc4c9220a12ac2018e6515660f8456b4dbb8b76091c9034cd7930229ba238ccd708e205225b5cb6b129123ae31b88ea89b318f426c4ca78c76329a651c4c719451be61a686f889d7007427546b980c61ae2366c4ab0d9930fe61f85c48b4f114c2d34db9835e3dc2237c4af08dd014e11480529a7b0a0c69e46fd8c921bf26dbc55f239646449338d7f06ae07c44c08ab0907322dc41c4db19e3e2a0a6d5cf1f13e92606220920d01450d661ac85610ad123d647a81bd1301368e4b58d6912dd366e5848a791ad22c12363cabf14de35a4561461d9afe18748cc415d8d8e0572612c3ad184936567a0843f0f3124ae1b18361125536463178f95098e0e0a6c7ceb52211349600e83ad1a49137608484dd1e4d2c4e0e48b128d771aec1894d8d9a86446a6c5c35708bd153690881b70a9a146419b4d87957246545744d858c722b2c7a78f0f25ce2ba2515c013145535b60098a8e9ad7173c4184d698b9e49a26b0c02526de2c42589cb13227a060a6adc5db24d13556473909f11b9354e0b38ba89a933c640124d43825222dc25684ca93cb27943174d41848e07ba69dc4af0a5a4822699c15901ae055a698c4490be934b60d58f86992b0dec2154bff899632544034bf797ee2ffa695c1e304d105b60b68d2b0a2618b45c74d2b82da14520b5c01d0f761c4c121816b0135300687e8512972f0ca416c4a2f945e2e5a5a4c63516912fe65fc851f180134a67978d278c9a0ea425386eb21a5349625890489a4706cc0d784ee87133e541c44b498c6e18e45a44d1fa656432428c8b788a5f14bc07c90f4929b004c4a647558eaa132268ac4a70546341e40390d28a5f05bc29749c38caa341a297c4a90f42145429789c28cd718cc3354d139f9a2bba683c001129133fe1bc874a96c3276c5b04cf997d2008242dc4b310b533de1bc848a99d30af49924b838b762e0a664c3790fa9277e7e68f0913bd328e06e80fa96c3328c10f487590ea2d8265fc9db22a532de1bf93049953020c7374ca3851209a2650c21f1ede46ea648c0f116a1216e328885a99074d6487e4c75811644b209bcc891a3e04dc6d2448782aa2cb40a94477890e11dc04d4acf811a025c0e840818102031a3f4d0f5159e4412365c34b100d108e24d85230d96445c21180eb02021fa2633c5190a3e457457447eb86e21d2a2bfc2bd0afe1faa62bc9db230209a2623c2f703d52ffe5ff8c1a8a7312bc29c45838b06171a622d07502ad30e604493949863004c18d4c2d895218ba602c15105c205625eed30512ad122e2dd87d488f711ec245809a979343b43d44bad864a2eb25dfc3270629)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc540852311ad00ce0128033019a3892019c1bf006601e4084810101da4514066815d0a72477c257835d009e09fc6a9852d0a9a24ec326848510163da213fc639152a2a342388a911d22165c2348a8282bb18e432c87930f223ae4399815d039244bc075827f07924dbc7958af287933cac577415d8c7219643c987430e6605741e48ae70e5312747958fcd0d8f03ac6c543c98c72196436387990eca4994394859707911ca69328e9108d22a82363cafb24ca2bba0aecad108e22b342cb815c81db03b40dfc0cd1b4503b601980cd0c72196407687911d722c149b78b08819b195406688050b26259c6ad896e819b06fc084810100661b1c066895d0d8e18e44b28d7f12b225bc6ad859b12cd033631c80cd20bd1b1e31c80ed151e19d4797835d15962bd49328ae881db196407687928c2f4adc05144db838e324a239c55f05aa37e48c8435d895e441c39486b4837f19d45b540ed8eda3822056c5650bb6382a019c6390cb21e4475c80ed006625ac9b7896e806704240978101015a03b479784db0c7219643c88eb906ba3ee40df86390cb21e4475c87930e861ccc239936f00662bba239c03315e50d7654c936f152909fe568936f15a906fe561936f157d03b633a80ad96d60d7431c80ad0caa258c4ad883912d61684181895908c206fc73486171c4d02b61ae80ac819b0d5c16a8964815b3acc3c9876d0c72256c4b287d30abe09fc16a916706ae00d41ad910512c20f8423981da806712747958fcd26460f8427f8033019a066405680ec86bb0d742c0c65505490f2657589a327662bba1aec10902023cbc31c835d1cba267c363810510722bd21aec10902023cbc2c0835d0b360f246c38ab8879318e40828a8f07922bd21aec35d1576356c56145819e5e3acc3cc87650f261db43ae86391c1e166c4088acd10962b521e4caa506be11846c2435d8c7204145808d5b16110ce68cd861522590b2e3448e0501350a96402867684ff2574082895a83b7427c8aa909504fe076a080c101054a19d46d142a5820219d4712835d0792040419c8655021218e432c87910cea3ae416584db039201e4897818501d644f4181858109360a941ab8c4508b916065708d6915c9153631c86590f223ae46a484711ac1136e5688d6915a90ce61ae83c9020219d431c86590f223ae43c987330caa1b1c16583391ad22b94557930f15a90ce6570854d15a10b2e18185971a9217bc6b085cd1ce104061ae8581020218e432c87990eca25ac4b18e9108d225642cb89672766250a080c1010b020f241ae8639021204bc5b5810b821619643cc86870caa0c0c165857108ba11644598e9113490b2e03c80870c0a227c5fd415d95922a74748410b95f62b84568849b249104062c0863911c6160419c848d0caa0f2431c86590f221cec3c987330212267c5898f090936447c075810b0aea0c0c2438e69020244f43ee84db1afa404c0cc80cd02b9042e31c899f0cb21e4c3998b131e120b2c085854da61e2aaa19ccb6b0b020f241ae85970c72267c32c87930e662c4c88f80eb1e121e6c3ab87990dca2e040f88cb715f62a5458689ad0a9a3aac5778339115532de31c86590f321d946cd810b8216159465b4d9b95764ecc4ce410b8cb21e6434387930eda042c65bc83915ed2e0631c899f0cb21e4c3998b131e120d5c2b94b1395b22acc41c8ae0933f2b24558883915a120464cf820715991606589835d0c7219643cc87651022164c2c0895896270d7432a881100010b2e31c86590f221cec3cc876515622acc54d82cb157520462d0835c8def4774839826e87930d7408483c919a6368c33a83c986ba04241e488110dee3a344a446f790220e0407b86cd0ded204631c881111c725ac4b1895b1073119474848118c7203dc65b870916d620443a5871703f2091c136826903de01cc5c04811952a2a340c68e908b03257c4b3858112850f26747835d021219541e4435d907204244088965025e0d72408c8e3102219d46cd48e39022042441c86390cb21e4c32a88e3162603ac33a86391b7e35a432c87930e66447c56a4d878c7219643c9876d0eba361c78f8db11afe2a1a6c3c2d51c1236dc8f2481190720424097881112ca0d7631c86590f261db42af82d522ce427c01a86390cb21e4c399879112ba1f4c1ae895e9023204441c8adb15962bd431c86590f261ccc88f80eb09361e6c3ab87431ada2a3c2a692491b0d0d7624d835d223e406c3134811907218e432c8793021204bc471916703e20b5401a83570eda427c2af87911d721ccc6d589811c864bf456a849b020a0d7488f86271022406a41cce9b1072042432a896501ee2c4a74dc1090c720b541ab84c909a2441425580f712ae252474bc0f71b42201a748c1bf03ed20e60848e8f0c7219643c88eb91d2220e456d4e918c720b541ab93049d1f18e432c87911d72258c4af92fd12dd3a3675d8e838b764aba70dc5cf234137ce22583dc9b430b0c1238d8d86323f6c8d34cd7839244bc8e88f2c99a7072407b90d9030644f499f8a629493260478f42d789520b5c3d046f7a1d231345b5467f86ca10ca26ec1f90ae5117e12387ba8213042401241bb86ee1a5a084c109120206ec08489f2837706ec0848954837704241688655100a06ea205c00108fe4a4a0ddc10903760b464cb8a7d05424dfc54041bb8212) (ReplayFast.packedGroup 6 0x31b42b98655100a00340e489151b562912190cf070312060c87c83830b861cbc1a6809708aa0c82522c3570cba1e4c39987990d0e1c8c52289f5152a321c66b8db115060f6464886d49b634684639939c948b19743c987330e8a15de50689fb141228147e68f09250215dc5224dab83920de451280f71706321c168c2d103112456328811d14ca24526a9cf410f261e444b4895726f2259a636c00d1aa619743c987910eda3ae44b4896f12ae33a44b34b4b81323d5a353c6a7169631b26cdc21905f9362e07e81589a930de44074c7b86f213225f3c25b19ed28b687080fc918b1454462851093bf193c90c8383069a0d2496489ab9f1a28b42c847f5848e122a12dc2bf0fe908863278f670d9e096c12c8ec9135607b404c90671c8a138c1104997823a054a416c53b1cde397c7348c8907823db2298c2150b0103b6328918b21bd00360198c7b0caa0a9463d86550a6219d4076800d132d14c629880328b0b0dcc3da45318caa31ec152800d18f6195433a8585132d0036019857306ae31ec006882d0c72195432c88050a611dae129874a8e271e4c3998be71b361dac6894531935a26743b589a4801b003463d882d00661d1419486550606270418f8e48801b00cc63d800d13ea15cc1bc89df0e950036006857306ae18e432b87930e6627fc7e689fa801b31ec4fa816915761c4c00685310fed20b641680329a27344c568482d98f619546d5882d0cee03b62b9837f06f220bc0768d8b055a2cd41588c87039601cc8d88020905b36ac32a8c7b0b0b0c0c41785731b6235243a286f70b5e3c1c90c82c716b6040c59a8279105a0ac40c48d9123d216142e14db1860620bc1568b149b5719544028c7a8ed71e6434387930e461daa6d1c3d91a67056469980fc9b372ac47e68ab49b170c1402e8b5a9b0f02f41374d8588c63c345514d7f9ba232241168e269afb2abc2318ac298f7195401989491ab635fc6be857306fa0e048798c7b0ced35fe01986550ae6356c1bb89491afa0fcc23590bd0492008440d851501ca208c64c86529afb00cc2b98949187e255a0bac3f308d644043978455012e05d261fc24b187d35a612481950b9217ac1fe4d61a3ba41cc1334d5b8066354e4a48ee712ad35262b9856707760f541ec8303105e34f66e88df11cd208446444cd796de3c245b84cd38c9a1efa661cdcd1bd2089c70e49df8586277a65bc15902aa068c0964c4f87e611ac39789bb0892313a3b5c76b231231ce1ef8c72922b14cc48a4c9f93b608544284c938ab6115c3184c878492040a640c58709ea170a63dc6090c2a170c87c826e98e7172c2e149df905e1a7a4dec9df137931be4ed936a8f9b1f346e64c5b81124e32622d2550a1a2d9a61ec249187d303631781ef0b752e661ec842a96b33d947d08c9e96971a9c639822718f51c261bb80d28c8b165c3844643973215ca320c643169619045ac46438c8619146064c3786fe16ba614c6d9084d309e6ab842881a303442b94c23876e0d5253dd11305b10e3e53d838e92f311a4231897890970d9474c47dd8fba212a068cf9501a1307e1678020983b11543974c0f8bfe11640df4b919be61082594cb29172126160de898497f73a2c2ed89c90f512fe623f8c9484af025412b8fda8fa707bc3e94beda3be0fcc3974bd18b9647125c3c3131fb60cba5c0ca2103052d7687f90170b85248e7f381d08a7b248c29e892696274a2c21449d586522752580c36f07e211f42104abb82d212d41fd8514953b026494e4a9389624ba21aac62906a926ee045808d0bed24b64dd8b86917324b445c43a1869e0e843974a819db609a253dca7b15022fb2379c5c90de6170a540c35f06c62f4253dc36106c62eea4f4c3b50556221a4eac91d0a76177473e499f8b1217124aacfd1184524fe14c9086926314ec498401980321442498c8431cdd24b65fc8c270a36303a45ccbf9186d210e4218c291172146c60c492987e21722471c2ab0766238c2784925974e2a4c0104921a1fe47e42e14915a3e61cba471c0971fd9235e00e8386915f22bc230846913a922be4f48463139d22ae03a8494845308a469e48618bca2182425c9291242119449247dd8fba24fc231892c90733bac8b685c2905f2f7c45785c49023173c62d47dd88c211a449840439be233ac72f80431ce11f4e2b9878d0b911f0e7b689148ec7397c7ba8c888e133bac2c385c28de70a4c12a4581a10e1712139c273245e31bc1158dca84e7379c1398dc48a730e2c008409f813e029c66143c988d20f22008c0110a723fa4643454d8a9a16021aec35d1ca916066018c3d0a52307a2a6c763183a307a29cc7c3077a3202238c0990de50f269b98606872708646ff420b8416385a1aecc89077e397a16bc10d05f10b4603f90fb04ff0e4c2ad41bf8eba1db48e5937b22a9057607b8cd6821712a416b834b0a29042615e882f0e7903360b38020806700cc0668a7a820311f494940cd80660b4433a80cc81db3cbc66940cd81da04040668033021204bc5b58a77021625545358a7106ba499453a410ba64219544aa840b021504060848033019a03b41c0895516d603dc051845d0e1243a45ae40ed819a00cc32e87930eda1d7453c8b6b0abe472c8c8835703e226044aa40cd806625542c0803312aa00cc0668a7914e210bc53740cd82123cbc019932114e6)) (q (ReplayFast.packedGroup 6 0x130c2b3802700f2310c0e58a2b08fa30ac5b391b706f63bf41f9843b01f602ba0e5c4c3004e19542b3812f0606307a057cc370635009e32a8aa9060e0ab494d80330986159c51583bb08fa009c0e281cb0b5239a471384070b6615d44f785c30b8a39c450883ed0d9202bc21a872d0e5528ae32a85670b61009e32a8aa9060e0ab494d85470986159c2d8847d004e40445cc4027840237446d28c891afe009c16c8a2b1a9d2c065ad898a95534a6c32a8567155211f42d84aa9a53600cc32a856715522c042d84aa9898600cc94d81c90ab60ab432a8303172e2aa46394b9783922e5a643c249088132061298b8698e724cc6ed8a0698db109c2e185c900ea20ca60ecc1d0b8531261f88020988701e473f8441010e44bc0c282450492495406c82b1084e47a42154c378496380c49486a90f75307e03c84070b620eec24b8ceb1f8e32225f3caa9140d2e065a7836c86df0fc41b783a2960712047a5458381320fb4522858295530594078818294cb094c2c04a4587da112421043a5a06a05da1d0c3a5074128ae8018b80940f1a6c2e2825300410e761f9846b1bc605a40b6839c93bf0e4c18d82630b9217142278004926724cc3da49d18b762ffa4afc95f12ad0f561258623231e24a438b87bb153a0f524afc96f1292092c49489bd06560c744af49bd924e25224afc717214906b61f984af23be402c86381ad12be109c03b809b0bce2c0a4afc60f160611da36bc55d0dad24ee1258b869267094c3dd492f84a63632495c3df25c9249e2e590a6923f370463991ae91d70fcc88048c58496429c2f68b8690b700740b9453f86ca2772297d12113a21d6a261c53f00650d9e161869e86830d0400689648683256c6ad8957057a14fc4b488c512be18dc475852512b20d9c1a0896286cf14944ae89570cea25ac29f89690abe0af44b785cf122a2584297885b1aa50d0616a865706ce25bc3c88eb90f261db429186e11f6e130c1a0831d226a425248ac5291f1d23ae4ab894906c23d747738968918b255c4a48ee712d225bc31982d506ae0d9482f895c90b712a430187e88fc317446244713a3a64ab496746d5a20a2b9a350cad5085e2b0a2c2c92f12660d7c493453d925614f22bfc01d10b515de3a28ea88aaf134c475453589560a8a211c63d084506660cc8aa88a6728ac4a841f58c7a07d21f3c371123d0f5605b87e0872744046b383fc870718e45a1433f971e150a067c5cf019d050e6218142842317448d04143a5e611841b092670a3e148c20883e7078903461b2856e811f0fe487e400d8caa003404781430ae6165c2c980d106f21cf41c18211067e0e4c33b80f70d410e4e006808f0286034410889568707193c184839319ed08462b983790fea2f9a074c379067e35a467b40d18422023c0a185730b2e164c00680d12432193c73689df07062a04134834900e60ac4306821b0b21034632a808f0b2608440a185730b2e3c1c1ab800d0cba1e4c39980d10612017407d853307aa040c29a80e9063609846bf89bc8a6b1c4c32e40e999023c1c18d90f900e645fc2e1853513dd034604785930cba1e6434387930e6608442b983570b2e00342998c8101a218b40748b35056202348f985c30b961e0c2ab40e9801a023c0a182110b26197429980d10c5a32043cc86870f261ccc2b983570b2e0f5413790f900e6170c2e589ef01d2155e5418a952342335a074c65d0a6a1c4a068c5970ae6486478383570c9e164c06880e90e2514ce04782110b2e15cc90c8f0706da307c28c85cb19bd0f564ab8211811e15cc2cb800d0c9e0af483141438422003404781430caa0c241ea44bd940e4d4c5044479a5da27d21eac64f0ae633dc15f839286e712a46649104842308444fa433f89521f52108c00d011e050c10883210c9e0af4616894916d603dc168c1c905a10c8679789488423050c006808f0ae633dc15f82190d3e27d20a1c573011e00341ab865d0f261ccc25e849922820af44fa40e9823a193c5328c81067d023e32a808f0cee1684522408f8ae603a432a8675118a003404783bb0ace0f641ea83091ba2322473482111be203be64f8b60811f31b40778675118a023c1ea893b0a322a5454c934b004903a64fa808f8ae631b4077800d057a19d446283210aee23642f7837300361614193832508f2023c2ab83cd1925023e33a8c6d01de003415e88c506420dcc00d858502ca0c6419380e9028619540c2818300e6098404782c906123dec5b08c6a81d30724074857306e70af436a8115993e3502074c2bd02ca03c408a848901d1050e636800d057a231433a80ef0caa48f42b9814307760dcc29981cb0ab219442b383091ef637447348c8904221efc64f8df08a67050c1b98651057a0c241ea87bf0c5e156c64f84e10989050e0e4811d0a6615fc5d68073028609b2462c6750caa16ba2bbc169063215cc123881b11890c8615e923c81df15cc6368655100a30dc32a8c6d122a15cc1ab800d0cba1e4c39985770642072c0778c91190e155c52286d5061232846e78b4f17ea26f2190c5770caa31b440289150ae6159c6488c8706420eec1ea83d90612328469e43219e0e03ec1904c9193ea15de32a8c6d100a15cc0068745192219743c9873306ae15da648c745057a19743c9873306ae19443178499097b12f44fd4a4598da195440285ae922b) (q (ReplayFast.packedGroup 6 0x1a7e32a87090019136e1ef85cb0b86009223ac243048e1b64633436f8b960caa149c8eb0496429c88089290f761c5c74f90cb1fb6231475a87d4850b1d141258573187e42f47734257894e192482f84cb06f2238c37541c5852a0dba005c00b1136255a005c673038a19c42ca84ad094e12a43168629050a0bfc2ce8b2d09b613440aa820104ae27dc149848d0ec61b440054293895a0a4c50342579866004c6dc8acf1ad2095a142c1c50ce612ac25684a7095218b41428475178e06840b993050d3e02645c38247175616742ca91ce8d3f1e8c35987b30da511d623a82850ce612ac253862d00262b3c47086b30d9e2e1a23ac285214e11d42ce86730ce21654596848d13ee129c254808304020ab429d8e3d1316260c64d822d1bb911d62568a06850b19cc33884ab095218b42dd847510de3e1c6c791090f760a1400944758bda3202149c3bb095218b43148bab05264ea443a8426852717b47688e030402162434f41c5838a19cc0e742798c5a18a46cd41c589a216742cc85950c5a07146ad82ad04f21aa41898882838b16742cc85950956129c31685bb070a30c41498419148e071436c847515da085c6b44293895612b425384a90c5a19cc3718292986307948d582008527166473f82930b1207a42e28c3085271acc0f782931f7e0a8a636c0bb1da5318634e90fc989f092c8214c0b83f20082340c3010c960c22107c62f1dda03943c640a78156029c6d6419b8ca2066a0ecc1d90d02089c1074bf7837a28025b6c4f309de12bc77c448b87b20172110c48b0066193c110460b8b2218547c692c484430884245865d0f261d741f3835709a10f9e8e580248443182c263848b006603dc32a856704420c2430183e72592166c309838506921b2e3b18a8287cf03dc1f3805c8c17122c0198655099212ac25380f706121c3410c874a8547004c12c42218442122c36580328443088415187d5004d088624585670c5a182c01385bb0432221439f8220910b4ea47c842218b762d9c84c82210402096a305c4a70c5a11fc5b685bb004e182c833448b90e62214327848b04a60af45c6448b910a3594937859b0faa193c2f284a710c2065424548858bca359443985670b362f7c013888509ea164431484c920461c1a4aacc85191613f4630479792aa2fdc60544df89be1e5a5f3cbe724c105d60ba8c4e8aa70fcc6f1816d0aa631b26c3c3650f0132fe1be85a10b2e1cbc522ca450b8524ee853824b12521eec38b8299127513a607b81c90311138627084e91dd9139627284df1dd927163c987910e863ae448f453193b614c465f458387e627141ce80a30b050c36186914692ab2fdc4aa4a3f8dc626ec90985f6938302544e048ff854223fa4e0c089056126ce4d989c092a30a844a8498d947e263263bcc771c260efc7084d69803e07bc76386b29ab702647f546ed8dda02547684bc7978e0c526a9cd5707f90a2e145831298eb40446c3805e948f1b8c936425784ae05cc7804a3f8542291a51ec8a71cbd260e4c1846108c6296a4c1ca3d147d1c36314870c8df31be41ee497988aa3ff20eec03d03b925de26e85f8890f091c12d427b81fa121a11dc44d0a8107760ee827b0475215600e8079009e2152463c9db043e231c63a47ff92ee25e44c147fb82421ffc3fd821e98f7442c3f484a917333bb45cc47ff8ca21ffa5c1cb830b7631ea6a0c0f707021342515c2c114550d4689d844b076a0d442874d3d88ee109a57cc4a92625205e40b8af899bf148c2a5c54b2232498266bc5d11e25078e0f18cbe933f370c4cf4cc986ee1cf2654cb350b01072e9d68a25039524ae0b483191256402a650cfad17210bde17b84f28feb1e0489f87c88d9712a43018bc889b719c432585ab0d96132c268862d095a12ac24381190b76086481182f506de0cb43fa904309b60ac48d54c9f86c236c2649c2a11411205e2538603102d1b2e254910521ea3cb430192ef0d9637f2648c62d057e0b04265831b01f12c4e589848c988f192c62382f28fff0b043ff4c73a2c21b3261ecd5708051c36316870c986f0d8c55846918d22041a610c3f10145307e2549142979314d43a548ab979220c22c1d1bf0b0622ac78a4c0f87be4c9a2eaceeb0baa10a25f3cfa3020d2e668c38a8082d72eb40b54019895200625cbd0c707e63072599cc59121e318c48348619aca3bac4304adf93de17121f4c3e900491f8e2e285c9089e1f8a554c249170128ae2598ade93bf477402d80bf085520b625880208983091c260481381ee4c145128f2d06e212b42dd89df18791fae10c88128e5b17142e485eb0009136e07b84da8e57173c60746c98d3600821b7c09905320ec42c8431b8fd617e2168c6fb184244320e5c0f71e5e0b420e0ce03015f184485340278986009c05785670c2a01e40e08086815f009c30980270cea27d432a84c30066009c2b3830303960c6c2d685e50d3621cc129839d0f6a21cc1298d6523360c2c02f8925015d0c6e0e58033004e27d41b7859b098600cc18d893286df0fc4599431b8ace080432a83032336057c7bd90511601072e2b38655098600cc01389f5063616b42618033004e27d40e5831b90e617946b28be70f660fb43d141cb8986159c100803303960dbc33189330e2e057c34f41cb898600cc1ce8655060614ec65440af9dd620b2013d29b0066) (ReplayFast.packedGroup 6 0x2bbc58685610b9619f428c8a9518aa25aa2b0c5610b8642ac61d80248ac30f7c2858c970ac200921b9cb1b0a062bbc1198533001a0cac3d285cb0a3242ac1b983e90ac30fec2b085c486e7140c577853306e60b3e58d850315de08cc299800d14fa00cc934831f0b961e942e282cf0a3215860f28021259a2a52299c50315de12a42998a7d09863acc3c88eb91636379428c90bb152914ce5828b1b0a062bbc25485330aba2c342acc64f185a0af454a4533a17e3b0a281cb1b1e82140c54a82bd23aa1b845704503963629f40198a09152a249c93442cd8b961712119cb1b04662c1401382cd20be0dd440742cd8a060b3228ed0a700610b364b582cd163508ce4b58b1b04662c6c8a2850392d6497c32b87911d722b8454a885915de14a498e87a50b960c7434d8932873712147a54323a54601ec8bd90b285cb18dc6d790ad08b20f7c78b42cd9e821e4c3b6875d0c6600941198b05047f11cc50442339e821e64372800f219e07c411992471a822aac48b89ad009a324c11a4233801e14ca06cc0d902fa03e2115c671123107ce18e831f03e508a648c832b24d20c740f9c90113b2240a0a2c66b0b720c7448182372261044e8798903073a23ca065c2a111f502ae646822b1c55014e2e682a1022501461e6915a80630804018898b055a324c6e54031941200c4024c2a1131500c65058a09006227f4506931b0ba2172c5028e31140628245058201055a01242d84031931616c45058637055a280c02880311412080471385a9029609cc024c58f009101461848e268093262c150804903ee18cc506404993160a8402483031c4d01264c582a10c9e014450680491e824c6c3cc85cb0dca1474119405188b2262c3fc87fd07ba0d5c02883091afd014632781f3054215d41dd812f141a3d0498d937f0f261e642e584350bb21d7437285690b22158410182330156014434786e90e161c1411f839b0646381c71082cd1c5900c65058a0914060ab42d481f70e02172c1008dcb00620c0c74e4031859215d432c87930eba07dc3808435077604bc0a28053007e08a468d8c7d1a8e00c406580ab210601442b4868f0ffa158c2b0867884530eec2e58e9d18fa0b9405582291bcd014e16483bb0aea31f471b80ab0b1e014c6f3414588b2172c1ec83d313d638d480987111dea140c6a381451c4d140e68d8e9d0eea05346ce44bb80362d8a105c033041511d65878df1081a275c1038b3e885b0c3c216446d8b823b22205c4f908090f1e1de84310d26135c3608715207d0eae38b8318874b10c420783bd01490db607f80f901ba132219ec67115550296052846c85f713e48f9428b8abe01e47a684590fe90a1e257920884ef05a41258c8083c70e7400941678c96476a080c4dd0b464862066caa904d1027e22e83570f6d013e96690bd04a60db2021c73d05f5003e021912f145203641d58079080e159c1d2800f019a11048d581f91816319c4e08d5b067a0ddc027925501221f940bb8edf0146452c2c885771fae03ec019812f02021adc1dd85a306062c3c67789e7013e1f9c3bc8ce482030e9406691ab0882356c0218a29138244bc06c81f918ce02440078c0b06ee028c03c804f0fca452c2c881010ce616ba066c00f008644bc51480d9075601e40668c0b06ee013c0518d57062249dc8a340cd874a010c8978a2901b2021c066857306ee008412381e2819b021c1438043145244bc06c800f074a0eac0b48c452099003e1d28043225e28a406c83ab00f218a431580cd02ce021c2b982870cbe41cc1be83770042091c0f4828b02c60f1c28187890b5e1f544128fb5006604b45cd8303165e1f340888e4b04ee338c6a58c7f001e37a21e3cb670bc6143a145c3a5019a010c514912f01b2059c2b983770042091c04381e3938205da0b3c3a5019a010c8978a2901b20eac03c8c0b06ee013c051816724ee05da0b3c043225e28a406c865f074a03340b084750ced03363158043225e28a406c8079088246ac0fc8c0b1382319c0279255051605da021c0cd020603340b383ab0ab2438407886e3074a326c03c85c11b1e45a412f86811b36117452383bb0b2e0f440f18c890a4e010a1d5c3ab1816321c01043ab86ee30820b3c559019a0e943a2816710aa12ea0b3c559074a19dc03c8187019a0e943a286730b46343c06f80e702ce0394596862f0c921984325815510f22752066c0791ad2070c1d5845d084e0ddc1e38187081607e4605816502ce0334944809923560e94768440b853e39fa1e3c3a51ad20eac22e837701e2343a1d5cd69078e102c1d5859f1cfd102e6b4840b078e39fc1d5c0790ae2302c1d58c4c878f35a40e483770146110c30983c70ced33be646877919dd35a66b485598ab211746cdc5711b1f0e9473f44bb8dc6326c00e837706a64c5c0e9809523fa12ea6b4c3a50cee0e9437183c699372d9c0618c9a878f168c93683c71cfd343e6058e7e874b19c420540cd874a013c0664c9b96ce028c1be849485271d141494c85966a44b2640c1d51a1d30fe24e919898630c243864aed848609aa49ec9bb1d9a44b2471c71b18cd226e38d8b669107039416348758c7a173c98a454f8832153c8118c5d23d121be5cd802712791b1e24e8eb70f261ccc3a1911f0d8e3c22384c44716d11b4e488891b0dde245a367c913037a2bda354c4f90a75)))) (q (q (ReplayFast.packedGroup 6 0x23ca321c919028a138448846278ce6152a115c6430456244447986710001152e2a586270c8719c448c81450b422442313c54b1212242c48789050e721e6c3388f411231152e485863d18b2243c48b86431222189c48284691eaa152c48c85951225189e3218911122e13843134643922e3164484890f028a430448c890511f618d62ce8ca71225189e484890b18b2243c4838b3308ca1d442a5873312264b2c2cb89108bc7146428f915d121907d64878907028a2464230822b122e147462c81f506660f22115c1450455147628e858d8ce6243a28ec58d121a147c6a289130b3a19cc48285670c9217ec82f851d091a04941c2834900ba1d8a2c6d0f50c92159c2fd858d21c203e428e887d12051636253910506ae1b4c4898d271922450228ec567094e17ec29a84c906ae1b4c4898f990e2e240a0fac1f51215051632a851d028a246a28ec91b0caa23f428e8902828b24642c68913004a157c01986331e820b3c3c987910eda3ae40a285cf122e166c482836312120884479458d804a157c48c80331e921e4c3c8876d1d72246c2ed81448a3b092c2e285cb045107ce0f9858d122d07ce47d8911054207cc01285cf26fe180448c877d0ef619cc3ae8eb9121e472c7528d6b0bc507ce47d8911054217ec0f9829b0c02243c2e586730a3907ce3be877f0ef61d743ca8eb91e822464339890f11fa092c0f9823d1f6e45ac2b485e392161a6448445d9966a20f22c6c59b120a08ac4888361080e18cc6ef82cf121245cc110856184020d02065c0cb120a0dfc4bb88fc8a17032c482850b1235144e6bb80248a1717442cb8912819719743cc8687120e118c065860689c323cc00788fc858b167c40241bb95062a1c542930f151105b615e8b3082133af47ee88ce80ef19d403b81e3129101de162816d0a1605bc2c681090d1209a403b8c0b0c2606ea03bc58d058a19d42b0816d0a260424344826900f2142c6e48ba500ee193481542f19a2a31ca03bc6710cea23ac2c682c50ac201dc0b685130212026c7eb80330d1209a403c850b1b922e940e8830303fe138430985ad084241041ec8da31efa21e447b41098c2a0422177c2ef03d5042628982c526ce02642c6816d04d215c4084832f20621f7a084c675058a158428580790a2637242c6809904d24d9c03b8ed302da074408492c906264604164857103fe40c477686a305e231aa2c6c2c50cea1584285816f00f2144c6e4816d00ee07444758671048e090c216831104c2008423b809b03761a5c638907b1f2a176489e86530d56163480e45d9a28216b2285c5150c5a37d440d42c58c2a0b141f785130a1615dc78280208aef09a41238020858b144c1f783eb0a16006c16287c1171e19d43fb87612225144e47590fd0c2a3444289850f096a15843ef8d1700ee4b3401090ab0c5a18a4475867104d207e4309842116fe15dc30483cd08ad15de5d68563806625b22b0c16d084e2d5457684768ab305a42e791d322aa08dc1ef83e587ca0c62145c5cf051514ce45b9391099d140e853802489db27bc85344bf8a1a3ad21d4ca7d040e26b20dfc6550c860032056ca95009f013c57781bf015a009450491011ace429c2e58b1b0526470c00284f50c5619f428c852909da2b821b9c04f15de08cc5688afb05aa3d0215cd127001902b60278aef037e282458d85b300660af47a086e115c21e4475c87930eda4c944b58b0d001e2e9c15c8c0b0019013e4b58a95015a2bec1198ad1009e06fc00681691f723c145958ae10a322c6c25f87a501d60c748728fdf062d02b60278373004a08cc5688abf037e26b432e87930f321e44399876d0eca3ae454a83a915c24c3c5558597161a02b458d43a996362a544b592e7075102b699280ad057a29f21d4c3730cba1e6c3ab87911d7200940278abf037e19a49798b0d0b2e2aaa1b9c1bf009e003454a8a09019344040fc8f2907f60082027c233009e2bec1b983f3037e11ac2e590bd15a22c6c65f858306ae0ddc4558ae1095e1d845f6900b0c9a032431791871105013e1b990f315c23adc3c88eb908d6172c58d8a95112214640274373837e2a544b5823f801e00cc15e8be3068d06fe1198ad1160a06fc57086371d6e1e4c3ae87330eda4b2c55f896b06e608fc012437386e62bec4b583a9160a06fc570823315a23adc3c9873325962afc2a98a9486e725ac1d48b05037e2b841198ad11d6e1e4c39992cb157e151c1b9839d15290ea658281bf15c208cc5688eb70f261ccc9658abf15de2824363896a837f2c141ff8afb0a062aac1d48b0d1e922c141ff8afb0a062aac1198ad107522c342ae87930eba45ac55f8b1b08fa1d0c39987910c6a14cc5778d13093a0d5c31382b5037e10841ef909302b62a548658a08837f08cc5688b0507fe2bec2818aab07522c342ae875d22d62afc58d847d004a0fa40df4533a0da43cc1ef902f0049140e1198ad106c619743c9875d0e66232c8e68d1313e22afa1d4c3ff15f62c141198ad10caa0ea4018842f0cba2afc3c980270e661d0c59b8aef0e5225aa1ffc54725350dce1198ad1160a19743c9876d0eba10bc55f80250abe46448e581f106ae25ac4c08a0885ab12744e242cf85aa0092119c50315de0b3c58d8373063a156411987a10a3219f41f48a9507fe25aa119cb1b1e821e4475c87930eda08cc299800d0a06) (ReplayFast.packedGroup 6 0x4968ea82bf0582434c36982bd0ca2129c2e185c9048a00841d18d4906920dc43c18125237213cc07c8455024620cc039852d0daa1ba463a86ca8dd3170c2e4883304be1ba2296c52d0e611ba622a82bd0daa4034835805d018d0e8e37491d5057e0b0401083a3102d1ba68ea82c121a6129c8fe46d58c1e1232369cc49004234548b0837501451b1e2e28b0b0b910b5e00892aa82430484160801b0ca20b5c7f046c1930a23da35dc00f12ad1aae26080128d4b0e9c3e8882d09e5155e79a855718311a6e09889028d332f7c3528268836b40447798fc3036a06121d4c3a916191a5e2578eb480f709a403d469389662792347c01b0f7d1a0630984a08c4b18948b746798b6221cc2d641cb9292072c4fb43238a6a0e0488283228cd30a8452d4661894e1baa32bc5c50b0226ec64243e582d20f92329d1910049190e49487bb1a5a1712320c38106db0db4268463b87e62e94863461d90722a4c4904605a292032a11cc5230471095e2d1905f1a92095a00bc4a30a52351493087a90eba1d0c00b810683c712a434590bb02d2078c1a5935903aa4d1a0f1d0e703c517fe3398b2883eb07d4641423f8b7208fa2f6c2ff132d17ae31b90ac811f113404745bf8592009a2dcc553073915965a48640861b02b458c41ab83560c32285c5eb210103a61c080e888670f6437b43a587b2358216dc2db18dd083626e84cc805f00bc1d2413f857a03248e1409f827e2bd4106802503be2bec04f8432827f08340ef8afb004a2bfc09f8af7134a0a849bf859515f908364b18a01041a190c57a420d9402077c57d809f156e142c5518d8506c215941068ded03e2463c5464565940201cc04f8ab70a162a8c1b085670aca2a342dbcd67175a27622b2caff013e077c2468afb156e36145008a770c7e0c7c37a85cb214e170c194887f1ce5142e28581df0ced142e09f859d15ed0e369b792a706d7249c01242118e661d0c394409f95fe077c57d8a01013e00944b1800f05162bd2106c1df17ca2bea04fc13f15ee08342e585ed03be2bec5008963151a003c03c8c4304962bd44d2826b03e20a8492a809e83bf280409f8af703be45cc54641df804a077c551867115fa0844564861d12c6000457a42118ce2084457a880512c508463388afd027e2bdc110896283bf04fc2cd8af6827f15d457f813f15fa16fc3c88eb903be29dc95385cb151a2804853803283bf15d409f8afd0b7e1e4c3b68aff03be0094329832b0b96083654690a71401077e2b285db0b720cac11b9287151904fe57f85750ce22bec09f820d20e229dc5468653057a0094992876d0efa0ccc285413f827e1eb4343867115f615d40ef802517ca142a0efcaff0ca616da09fc7ad0d0e077c564867115f62bfc5008a77027e2bd41b58aa304222adc007896286d72bfc3388afb03be2b2453b813f0b462bd209fc31f0f5a1a1c3d4875d14021f3c083813f03e20d5c4b18605156d077e57f867115f60dac53b820d0f561d7c0ef8aa30b462bd43f089a483bf1eb434387ab0ebe17442ff821115ea2adc8a28ad903be26921b5c67115f62bfc500865715ea168c551836b0f5a1a1c1088e8d156d0dae32b8af50b462a8c3388afb15fe18ec93090710a322a3432982bd004a1594992876f0ebe0dac7d3838d24ae2b6232bcaff0ce22bec2e8863b134a0a844dc87710c022a34329877d057a00943b693248bff15742e887a90f561eb43ae875f0d0e041c1b583bd0bfd194e500831d13b22a32321c745151916de4dc89a488672adc2db843312c516de2e78afe886710cc2af89a5054218043be875d0eda15a42db835707c21b52219cac91d4a0d943ad84330e9a2b9c546855915fd18d61538aec8c4f3724857428581920a1213fc37b208211f4264842b095201ec7c4827e8bc723fc47c458d84a6096a2a5cbad0d7514768c3826c8a27174498d450b9d26180216bc30905ad0f2626484d10c5a12ac497880687232bc41c88ae2808f011c58c43918a262b02115d0cf001907d603b8e3e83e708f476241458fde0e12065c22b122e044c0f98919028a2444065864303e716340f986490226129c1158917123607d448384650a3a24442d18595122618ec66b85190a3e495c278890d21fe41e20fac11303e608ac48b891b20824514482891108d214720f9c8fb0456245c48d81f303ea2444339890f18b211a46538657120907d60f9822b122e168c48284690b1907ce48d890b0456245c0f989110ce616544878cdf122507ce47d81130456245c48d81f5004a07cc4898ca70dde0e44114c357220907d611589171236242c31e81130b9e157c80387c90a322de41c841f383e608ac48b891b121618f4339890f18b23c4c2e5846b0b86303c48641f38b3a2414089891b0ce607d2089c2291222051448c8673045224444848113120e0d9411589171236243c23286ef122607cc48142298a16241447d82291236152c487822b122e240c15088f30bc60f22114c6730451142e2d1822991fa246c48c822b122e044c47d822909c30094140c2a126fd08a648c822b122e246c28582288227190c08986271235044e321890909c2244408989050b1a08ac48b891b050243042e585cf0a3e0094235890c822708ac48b84e11222190c48d88fb0ca619cc4878113121a147c31a46578b3a244a329c91b0456245c01288fd0516)) (q (ReplayFast.packedGroup 6 0x3174811807103222a0c0a184610cba1e4c3cd87230eae105c2a88069036e062405080f70d9d050e2b3804b00660214016802701d613248118c5d03222a32042c12b098600b40258027010a285451b863906c21964038879914b21a1c1108a5b130644e43034085825600b402589f30c72050c0428a39063e1e920a1c5190986050c5418a351471050e32c87930f321e6c3ae87230e321d5c0a18a0c8257009c4fc802d0096009c019856701d6132462e9023032204ac54141918f1a4402095c655009600b4013856701f200cc07584c9204631743c685c30b962dc436b8b77014300b42618655014103ae25684a909560f3c01040a1844219da016c027005a2b240258b9d037100b6016842f005a012c01380330ace02840998ba1150628c48b981968143062c016406b950a27e413b8ab4805b009c558802d009600cc2b38133150628cc3699173174500b6042836108c2197403882d50f261e643cd84d30eba1c8c38c875706b215bc2088417078a388c21c80a1005a01ac847839e80970a1c0258a730096130c01985df01d60eac4f9809f098600cc013881314ea06440de80ca8097027c26180330bbe03ac1d58287004e012c32d8813049604ac0ad8eb70f223ae497e8e1e8cb7012c75b87911d724bf426180330bbe03ac1d585eb02b6426c52a45eb8256094c18d412b86320b0c18d404b81d6177c143804b098600cc52586cb063e35443d2404b898603ac143803304ee18e432d879115ae012c57240eb850e2a245358a8d0986177c1438027006603ac09584c30ace19545138139844200c2095c65510260c1c481812b223503ae75b87911d724bf439d84c300e20d5c9828903037a4dc409c80eb21d22e2a2efc28705ab009c01984c3013e1ad416a8a85156609dc55a85eb06e70f7c88042d5a64219643c88eb9085e2b1453892fd15a90a1e019828705aa1b4c2ef859b0daa3d043c88eb9085e0dcc4fd8a87071a29c236ac42f15a91b4e038836515aa2b247a487911d7200cc2618a71063e21dc4fd8ac704ee2a1a2efc2d5050e10bc56642d58986016482f8d2906ae01c45024287804e130c143805913f10a1e04f83bb004e0a1c56184c3004e0b54019819716720c7c3d2851f176609dc5b74197804e00cc2618f410f261e443cd87431d721d5c3698b3d108a211c36a8b3b0a3e370461a8b7b21ee2e5483f85df032e1f6236ac27716411b4e7a087911d72130c0138033063e21dc55a827715090b565218a13063e1e9428c851f147612bc85d8a1c850f009c4fc8033013e009c5618f410f223ae4143851f05aa4db2143ca6f063e3ce495385190b960a1c8538b7287572aec0b4876b07551b2e2548abb0e2e44920f1c1e321d11ad64fd842f13f11ab662484208c174524305464d879e07fa308c3490709182e3b1890481f3042c2728059a1a6042c0238f2f01f2051402c860b060e184458f891d191201344d9461186520c1c724460b894e132407a80f91e5e042c1988349209218ac18a8d232211016602c805f016606120a2d05f1e5e434c08584a70c921bac1a480f501f2011c01083311016461c22081450b2a095a07ccf2f0216129c51090d301ea05f407c864920be13cc1a480211016147207cd0d302fa03d408584a701f219347cc860b058e079c28e460b8c9a3cbc69287168ba7031458940f981f2011c2d740f98c2a434c0be826f01ea082c0108671008e3cbc07c90308a5b02648f8897888eb40ac134437f8f76216c18b42c1883a09b2023c10b0582349c023420b9fc609ba023c0470cea11d4160810b060e082c1bf867521a6417c1b882c120820c6c1248195067217242278ecd175211be06c826a86ff042c2724047a0be011c23a82c102160dc4253837f08de132c18d80f5152e1c5c1238331170e036431a446f88ea011c4b6837fa082042c2618033063609240ca85e9079e184496f846e808f11d482f837106fe0d5c820810b094e139426580f50042027c0238a8f160e1c5c01986b5079d011e186852d152e2c3c560871708ca1ad44248339008d14b60198071079e09dc54844e5898625b223ad05f0582042c253864921a60f3437542c18582417a238c30308e90f3e00f833885830b041b883cf1a0e18240ca43cf86e2341c16083711e5e410412481950b921b1c1fc8c7b0c9a24f21d1c1ff0673092436342c185820dc419c845f1e5e255a19cc3711a0d0cc601087171be90b06797904102160b046918339074611c419843a38672434c1b88f2f208214b4403433986e2129c19c864d1ffe3bb408b80208673434c1bf8f2f02160ce41948da103fd0ce6079837106fe3cbc820810b094e1fa440581e50c920ce42d442c186e2410408592c7079e0b041d19041258e0dc4085860b003613942e987f68c17129c5ff43a38216410479783a707460cc44e890411e5e14b61238a8086633d7c198807d0d5a099a1d1d041079e4b1c1b8810b058306940d981af2156054474b832881f3000407c410b82164752092c2c512ad042e82f852d057e0b041d180210692371c1b883751a92049432884a70c16434c92b84f301b2048c175810b0ce23ebc89585aa8c170afc16080211a920dc41a482bd024a19442d885ad0c12182a296c2bf058200841b88d491df50e8e15f82c10042049415e8d49206239b2092d1d505820afc092878d20bd) (q (ReplayFast.packedGroup 6 0x14ec0a98447028a0a1c680819108ca0c7c42b40a18012019c03080171a06019466a824704961ae42168cf10622033433880a11526198a050c0850a9a0284095831f10990026066812f010a005c004806300c213d4081824b270a4e049508403080243f400e8353012e4bbc37e812d01ca32d465d8cb319720f1c65240e5810a0392081c085002e1e2c0b19385080643f437e80e5873e040c14340cd81ca0334042801702861fc40cb878b035604d42008d531c06192c8a84135802e04d20cbc30f0496060437184008287005c04280e5032e13d403080cd02c6100c2008353089e1b8c41f92ef0dfa06040dc8311187a191c41582250106050a0dcc06100ca337466d866719a1065e031806100ca4e1434e824b195d039600b80cd01ca04d6371818881cb005c03080670d72019466a830f19e2058412580850ce204d2066c085002e019c0308065019a335435c830f04960584678867101ca04d6030806700ca335476385411a0a340c33380a111dd039600b86b900ce0184042806519aa0c3c0b28161048e0c4404687b500ce018435c87cb198a2a4c093853b1956340c2ee81351ef6314a066c085002e03340cb844d0372100c1a986fd25de06140428671073e039414341b9a31e1d141fb83a2832f10040b1d18f079e1d140ff40cd80c6018403287cb0dc632bc1258400810b005c406816904ee02140b486b900c601940308caf048e090c0b190e502d21ae40c2806300ca01846578247048613ac0cb925b26b203320cbc7a307ea3bba0b1c169030a0fac1f787a3010a033498881a70c42026c3248f4b0d1e47a2066d0e5169e03ea042c145003306143d081a70031005e338801700f2021406680a102c62a34033806103721c8419c40a180c6019c46d88c9112a028485081450e42483c4544163802e0214066807300f2027c03180650256440412587b90b8a35bc18b87e30c3e358c2a48d708257019c0cb888b1c02223a066c06300ce235447788c310d642e428f87470e921da43d78de510ae0af490090cb063a35545ca85951055021600b80790256058c042889311de083c5558461019a0c7418f8857240221aa107c017025601e40b1808510d6005c095807902c60214477806704ee0cdc473851925a6083a066c07902c601cc031806700ca36246b78d8104c6098414880cd066e11345b440cd85aa14dc066408580f2021403c835908ca21721acc0630cca35ea0b1c7b918b62e22042c277066e13ac28c8331096a4bbc41f806700ca021444788470c7e0c7c8464085a14202143908f2510a504ae00b807900ce019446a88db02562a3413b833711a6141c2e790c925de1da442687ad254d04ae28a84b7096a0cc454640178ce2005c0958169151a058c1b4816900f20d621b4c0730b8617241248833170104ae338807900ce01840958a8d03721c844358339882621720dcc8630e82018c03390b9107d04ae00b867100f2019c880812b0a3214ec0a28153050e06440cb88e71186228439b92d30372083e2ce882a832f018c033806108260214390893511810646031806700c223bc46488a90826428c8b2415380c6223446988d511b644cc45e412b802e19c4031806700ca04ac46988d511b622f486485cf0ee63c743a488ad21260514564412b80f2018c0338061050e040c3248145025623bc46488a90826428c849412b8256230404288c28257018c03380652172147c3a38e150e4a1da41318311061e091c8508d550f6a3e542b941038142040c41a40a180c6019c03088ef119222ec20990a31fa5005e33880790d3a005c1cf8287014210042018097003a0d4c0bb92ef0dfa039641f80e50207019c0308413010a1c843a088b081cb018c461885706d222d2050c28702d20b5200bc0a10d3a005c2868b810cbe3bb200bc0e50142098c08181f10d3a19c40bd817d00e601e4095883f0d3a054c00b886682a71e1427a864903c213dc6a980970d61005e3c283cf09ea098c34e867100ca005c41586470e5a083c2ce8a63032d005e0f888ed002e2172095c079079e05f4039816102ca13b4853878d004220ac74f84cd0dfa276441f812b002e2052095c063109e22743e388be802f019c030855d1ab20d944508897002e2262072c0a104c6040c34e867100e601e444688d511b6233407288bd079e2a340b0816509da008441586fd002e22b2072c1691519028633880a101ca01cc0b0824b0c4613b465440e581421a74338817b02fa01cc03c812b01ca19c43dc83a107f60d2c3c2866502a6492a095c0a10ce21ee40bd817d00e604ac1fd834f0f0a19948ee8a630c1504ae050869d0ce201e4072c0e504d204ac5c08d5b07f904ae0398079067206540b183f913de3b32072c17b0492008424480e50cbe18ba050c69d0ce205f403c839f050e0b54143806700c205a4950840311b2064437e80a10e42428420a8ad106ca2372050c7410e9a028409588b0873f019c03288d311aa236c86487690f5a4dbc546884d02d2192c15e8c3c86b30a1c16ac86b10d2021441f428780ce224c44a888f1c02222c0b4885c837321ec44488711102021455541978e3e31dc7b68e188323133c87484ab0805050e6678d0d0af233f2095d09f117d0286031806721263abc44b408580ce018403290dd082500b62b384c30066009c025802d0256021407584c906ae) (ReplayFast.packedGroup 6 0x34bc6de8d092116357a0b6c4a10f8505ae2c980ff01ba15c40fc82c5118e07042d0859f0cea01f40b9809714be10040f08327057a05ac0b682e71846302a0b9c0ff01ba0b142c9857103f2231c0e0859f02e6053e1818033029d05ce30980dd038219d40fc82bd05ce14ec87e80ff058a01f431a809b0b4218242c9857108ae465c1da801d02e64804871840d12b5070607f81250e8a0a1485381c11e5217a403e8089189d03fe06e857121aa1d640078957044a08ec32e800f0b260af407f423b8b3e003c4b64225801e255c49d859f001e158a10dca7f040e26ba109c0770e9e43f2107c303029f37c4109894681ff1e4475c87930eda259c4b7932512d103762b9820f04360894007859f0cea0ddc1c084330e2e08ec0a780ff01fa03747be80d7062a08fc3518156847f485c07f414f8436083c1bb87170b3e089400786750476053c1848a66829f19d4107800f043608941bb8717047610cc03b814f24fe05420a7c675041e003c10d822506ee1c5c11d84330b3e0c6418a833104862d4418185f1029d08ee4708acf105207445df8bc6844b0aa4723421b8d76083a109cb0f040e25c2107c59f001a0b144b6420d81d20af4173808483c300cc23841c3829e0b5a0dcc6750061065e32a8085032e01dc0184197810a280c4fd89fd0a4a27e20aac5bb01d307e424340858b2e0214115864f0cba1e4439d87990dca164c0748197141a0ab41c080ad03e227f44fb898b02aa0a8426c907d0469065e0fc8e8281d3164c05680e91afa22cc4d840e98372065c07480248373164c05689f913ee118c459898a81d3021411581f901d217e20cbc633010a164c056822b0cba1e4475c87990d0e1e4c3b6932b221e4dfc28c831d053a06e40fc81970952347c2888cf7041a2e0c11b846e837327e470d89f682ab2be44ff413f8d7627d2042c0850227195424940e7866a436a042c64f0cba1e4c39986550cea021418e8597022606e4322813f02aa0b7c073899e827f19743c987330cea021418e8597022600340dc813f037506e605680252222070a089c675010a02b418e8113001e06e4012911112dd06e6007829312ad044e042831d0cea044c32784bd0c8a055675f8a0c8227021416f86750b2e02b432a831d0c9e044c073899f004a444454c411385be0bb433a800f145a044c00391dd176209ba089c15510f2044a042c085141a02140dc8949068e27d20dcc675015a19743c88eb90f261d0c4ff81e113f902160428675015a19743c88eb90f261d0c39981b90386083c55981e11569083e32e87930e6602140dc81c30cea02b43c88eb90e86083c5628ad70b2e1e9c54f420f83c22b1c987859715410786294931d10ea136c75641c395ca2b54561930f0b2e2aba0dcc0850c9e070c32e87930e66165c0dd40858c9e02140dc800f12ae070e15e87df003e208a0dcc085129208fc4fa4085810a06e450689fd0a5227fa0dcc675015a003c4b7819781a614a44d08281004a276454440d393460a0401289d9151502162cb8675015a19743c8873b0f321b943c987330caa02145728ad513622abc31b8b9f1e120efc1ab80d303e20a8411a40858b2e19d4056864f0cba1e4475c932b0cfa00942e585c30b8a141410d8219010a065c8538956832f19743c88eb92656009433e85cb0b8a26f412a4085801e095415e8084832319540184009801214aa0c6c0090af5061e004868282cb0634546416394d20a844ca40e793ee058c2d88a0b01a61a7c15e864f0c5e16244fb858f0432008407390e102ca47746368f7682cb003410c82bd1e02170c20c876282c7163c32782bd143e001c7d5835c82a73c3497f414591a21a620a1c649096213ca09aca9d222504ae4e3810386c230da070ce270d6e39a2066c6710b55032616e80e1201d02860b28a2a80cb02bc8d54061a3b24632004c00924e201840048f41107d01863fe880d00c21e4475c80650496002432a80f9103a20fc31b8213063a0c7c4ec880880cf0fb45224063850a470a030c0610ffa1d0c40a80cd00ca23ac406406180c21ff403380630e862064849840701420194004800d068222fc13b88668143101c3a18065104e0334064880c80c31c8c030874310be0334032880104ee1f6a032c0650012009493a909e80cb0094004927500ca028441f406580ca20ac41a8593104d019603380651a990186033806121dd033603180670199039612582930cad033640c909310410286004806700ca4a12004c7d7107619cc00440858c5e0c546ab80e70971002600487fc802f110c3dc841b017216942474009901a021400b80090ce20284072823b0199039633880a100c601840328089012e05846578a29030e092c0e1840524b60d2c2f08616819b005c04280090ce20284031806100ca03346578cbb1452061c125824309aa3bfc65e8cb5068a4bbc19791090dbe32c40f08ca50cce135c45d40cd802e018403280cd061e3362066c4c10012003c06687b303fe1102066c165002e02140048c6702ca238c33880a10832174c8d58e030622313432f8d568143003c033806100ca028c2138cd50d720d5c8808247048605842168d31113633c46828ecb1a06199c47488df1f52427a004c01700ce0184066800901420bfc67340a1802e0184033800900ca3354123824b0d7210b46788161010a028428c86710a82))))) (q (q (q (ReplayFast.packedGroup 6 0x19540198acb09ca280c5478277030201343c982110e661e9c55c41819e822d5a0b7c879120504460b787c081c3032c4d9811081a70044037406382e6380a026caf301a60734574867115de013453a831f134626e4031404d81a619c40e68ae901a60134031c59515d50136577804d1346018c57982a10b9a4e24545404d809a018e15e8a8a809b2bbc117806f01a60134339809f08d20bfc4d182a101c10136577822f00de073457489610196018c2b981f113460a8402682350dce1e1c4ff800f1bde2ad2031c025039a2ba4069864b0c5e08bc0378f95194616542b8848b13462bac5ae806323aa12b41c08ad700421b1c075839703d20ab43534063819601bc4d1804d15de0a840e68ae912c231f415689c1166a20f434a800f00c606047838176845f073457485a301a50736069938b1346073453a8af312c20b546f5877d0ef61d7475c8a8b05ae027c4188ad7045e27fc0b5c24b02d508be5798961004a004c14591cb00b208bc55a42d78ce6034a16acaf30b9e00942e589ff214e2a2a0e6c1cd13fd080e2e78024839b073457789a315e6080c2e585cf0a062a2a117c365158d080e47892a6839b19c4069414f82e6463a069caf301a6053c57881cd006625841178ae881a7053c0698961100a29320a7caf1039a053c06941cd9516034c101802f039909fe03c8635057a2d5469e91ab041605841938342839b0af4578865d0f223ae43c9876d039a4c945758ae9039a2bc432e87930eda1d7431980d312c208842398ac71d4a2ad2101c1cd0b66034c4b09099144507360e689fe83ef01e45fc85ac83e70c741b741cd839a2ba4545802512c22bc432e87911d7218cc125817313b209b418e81f103e5073601780d3839a00945798aef15e219743c88eb90c66443c18e8af103ee0734069803283ef2bcc0e68a5115e2293c13f937e839b2bc40fb89ff039a2a2a0fbcaef03ee09fc57882030d86196457987911d720a844db92a70b960b520fbc20315d207dc01842d5a14e26fa0fbcaf115e61b0c38085cb214e2bc401686c30cb21e7438187911d7207dc22c8b27063e379419d851918c9080e1018ae912c227fc117c7451515080e2b3803104062bbc57881f10cba1e64343912904962a2a101c56715e219743cc86870dca1e4c3ae896100620b5457589a315de193c1508deb0c0e08bc2e5856f08b2080c2e1859106ae117427a42d5a3fe2bc2143c1730c9a463a142c203142d04262e486c706960fdc084857284a30af45d68313062a09440b0809a8503118c037427f931e2942131c27f22190736579863315de429c0f082930b96165c55a81cd00dd09561a081f10cba1e4c3ae856112ca47fc8c8896722e625a2121c01b04a60b0c09790bd258108fe16484c284770a2c78f4225817e11248cf420f88a640b2104c76300dd04ce06081d08257091459a826a80c3018461a406f825619cc5518aaf13ee0824107812b1542147c5418959026619c4853824b02e627641358aab0b960c7414e806e826725640958671004a082455089f702662a94555932905162a6a099c133154e16540954209825608942ca8208844b2a94107812b155e027c4ac867115562a0c15e8169063208dc4fb8277004a0a2c3898a9a8387147c0e1420f955e266c536863f063e04ac4fb8a8312b2083c552833d071a1eb4343843f06d637aa107c12b0ce2003c3a28aab02a60094150881084132a9c099c133155d07863a280e48267266c0f08aab13ee15d4099866e83c319c409541c3893a228a099c5d113720a8418e8a8313b20af49c4802482572ab432e87911d721e4c3ae89f7155e25640958a8304961d14552813302d727640b9831d231e08f48d2413392b204ac4fb8a830e8a2ab40b5813282e701cc2db412b955e256455681730cba1e4c3b6875d004a157c8e5919106ae07c45418a49155a2a0c0b980330cba1e4475c87930eda009415e9325154e1d748e586330f321a1c54d812b108208845554173804a25645578aad02e6070c552802f1556003c7a087990d0e48cc0a9c153013d070e4a68a1a82e72ab401286751556266c1408aae82db173c0b6416f84a60c4a032c24b00c905b63b787ab200905ae552814f8cea00b209bcfdd037d04be1618208824b2a3c543842f1509018e149806281ff22bc4cd40dd98360844564408f9f2a309a041c137019501f602e81cf0c0900be09281c101ba15c40fc85a10b2619d40178083057a0b9c411808f00fa0b8c3ef835106a901f633a80dd038200bc04182bd03f20b9c04785930b42206c0978823058a03fc2b8807d029e44ec19f844700222a6a0a7c0dd03f2206c07f85710b42164c28b816f18162a6c312835480fb184c03e408f811e0cfc87e407d829e01f4206414f9872143a097c05b187243f4287408381ba07042c980ff0ae207e416288c70b3e00cc2c9820e805f164c07f80dd0ae207e416288c70382167c0a7816b011a022404582c501fe03742b881f90b42164c15e82e7076e04bc0178263233a477405c8d8d0632410c93f8eb5003a1a8c0e1402f82d602342c985a101ba07e415e82e7076e19d477c85710bf6184c0418ea11a123a1c0178e94825f184c06e859f0b2603fc2b881f9058a231c900927f05e60c24097816b0112469c1bf8263011a168415e82e7076e0b240e084010cea3be40b68b2d0106) (ReplayFast.packedGroup 6 0x6e209cc139141a25244fd89f5005a28045b5865d057a10bc520804d073a27e209cc9f50ace04e403581fd0ace04e44a489f51e3e08cc2a9887c827325244fa83bb002e08bc0e5823513fa08fc15e8139009a3b040b485ea847f08d432a89f3060e350c88d88fc846b25244fa8fb9046704e4026422f93ea00b40fec2bd23aa00b44a489f50272307c0264139941a3d044a485670caa1e4c3ae81fd06ae041c09c8a0483fb27d482f89fd0f1e1b82018ceb30f2a16fc32a8031059219543bf803303fa0c341178bdf225108be164830306522a641868999063e44a466187cd048a1f120fec6390cb21e4c3ae82c90caa0c0c19487ab0efe00cc0f88a8f15320c34542899922c615ac18f82a10c0e103c11e81fd19c501ee03d826e845711ac026420fa2ba01320f6c21304fd07560ea9101219613d41ca4115857a07e408a4155857a05548a041c9898e0e1a0ddcf2d1291052e0a5805c836b054409885e2830f12841ee806e82bb2d6c4a141199f2a0e12067c23707c9012e3b6875d0abe033c8e54017802e19cc025401782320dec00b93050602012c08c801702ba0ca41bd9041260a14cc8858671160616747bd8b9107a206ec47e91491c92120c51f8a2f044601020aec1ed2219005e02586fb09564434885837b05a216744ab83c91d2e178485980170391012e820910b009a05740da804b030e083a025c04b02ba25d20dac04b06f644340da822b041e1374131420f82ba04641948303041d06d6168804b82ba04641bd930500960c1c19481b5041f21bc72441b5a21a0dec264847d260a41042cb81b5172105e6781850080970dec982815d22160464820853b041e012c0bc420fa216410408c837b260a14cc0ae85970aca2c0c1828f7b1722116449886590f361d5c481809f1a6a15420bcc32902f1012e025884282f30c1c4378e4a8097012c3cb415da21605740bc820f06f62c0c08c84cf0d9a12b4266822f00f2004c499812f1a5a281a117c189254624cc12987e2841f05740bc81eda2162f241bd8119003e07b495182530c8604ba0f6c07902fa04bc009417982ba0dec9829247221a11f461580f50d5a0364097415da2160dec0ae910d04c613246d084ad0565057688590410a7604640ae884302f20c1c36081cf1b4d05e688689d11b42254a0aec1190096442c02690410cee1cfc1ef8033048616844e8823f11ea2d4c8c18b468233442c08c81ed129104660f6815d08fa120408c910d0df618b4107817903a60694117420fa08204640f6815d08fa14ec47e820f009908be18a89f4841f28345008bf70a3e36f20f6c37b02ba442c08c847f05a206ee29a8079179231345c9820a830f027c1728a8882bb05741bd845d02320db20aed10b030e05745b541878df6061c1bd842107e2046464a9011208217140dd910c830f1bec64a837b084217041f883ed0232404482085bb172207a43598c3082330dec98284c90c5218b40f68b8d0232094c124894a823307b408c8c95221a14d41bd84c9220a4c1482085c5030e3eb40ddc20f0df10466886837b0a6a44149828119037611fc23e82010b4619da08cc1ed06f611fc26486290c5a2e34893822f049e09240f4871b023200c417f84c4845f2e34606825b0a6107b61bd9305030e07b495c90b283db0dec9828187099218b4314910d220a07b41158219110a42ca115c535100d07b60c381c98a6a0dec88293052082328495141bb9d2e255a0c3c37b0a6a44148868e9717b905769238262807b151c08180071be200f476a815d00d619540378e270ae2016c76f82751caa477459685af013a39a42158ceb1b4a103c1de8e5f0b0e39c474e843517b2207c0c3418b86be4e720c1ce8d064505d62ea84452661043e67f84c8820700cc0ba804d00d600342b983570456040c007810f13f506067a083830cb105d6035822b0ae60d5c0068103001e05742dc83f3217a1bcc0f68175093212bc99086590f2643ac4fd417588d632645cb410380d605740198957045600342b9837706ae0a4c121894f141a317c7a089fd0f26334c399817502050576035802f138504167ee86c682073f34026406b830201bc32a815d00d6009c1c5810306c6060a081c15d14e21954037818100d6062c0ae802707160c1c016831f02062ac47208329153a466c33a804f0922118c729406b82ba01bc0c0806b004e06ec08289f28377009c4fd8ddf13f101ae0ae80330302130c037806b01e2009c0c58f410f261e443998eb904664a9c08185cb00e206548538a9103760b1c492418b8302009c0ae806f020a062c5a141058c722b0c0828ad480d700b426181c9006608bc897818900d208cc31c86590f261ccc11a8105277201aa11ac02d0cea18e432c87930e46040c5588e3915a108ce0c58a70845f27cc31c802713f204144fd415d830200b42618033045e03dc0ae422f8302009c11989f9046606041178f410f221cec01384c30066016453780cb15661a14035423380de06041178f410f261e643438723005a0d8401986751b6208ca117c181004e01bc32e87930f321c8c343802d006619d45618c9f0465060e1838e5482bb3cb427481c9260a057420e8fd903061724476855b04a61ec20e6c0eb09950606501896514f2060402c93210066073418f8b08839b19643c88eb9151e2b6c13b8b09009a14a479c418180de)) (q (ReplayFast.packedGroup 6 0xf48b78b930a4d00ce2cb8102803b006c00e87fa806301ac0198031005e2daa035d29b006702b4019806b0062003c4b7403380d600c401980ad0142083454c40a1814201ac33a865d0f261db458b8b1b162246b49ae896f15320f7c06740a1806600c4026806b0cea00b432a865d0f261db4050808501ce0c3401293691621039e5eb8bd917aa0a840a440a18062003405681f900d625bc03580310caa2a6415e820d19f2048407880a0815b2834035c675015a00b2018c06b004e2c240168031015b138405640318cea00c2038c027140500c601980e7006201c4075865d057a1e4475c80f901ea01341a38169063a434460040f9804e2c2207ac795004e147c3708f47057603d402c8bc107c2302207acbeb07c22ed2075c033057a07b2073c0271ad901c60138af480d7009c4b24031804e2a3a016c98b005a00bc1ff8030809f05a480f40318062250a01ac1bf05721a7c042858d19a500c601389a7134a19d44d6898b13321d1432e87911d7226c401286331fe6443a016c9a7004f013c0f8802d027200c401386290c5a01ac13485bb181a096c30a80ee804f08dc01a865d006200b4254804d0272009c07587930eda01c42af802480e34634012404f805a00c409c802701d6013a035c031005a009c09c80eb006500b601881390ace01c40358033005a130c023867509920d5c18d9321049203440f8916281a309a42ec826c80e319743c9875d006201c4264835707cd01c601884cb01a204e407380270682053c018865d0f321a1c01a85670caa03dc18480f506ae01c407c848b013e32244cc8a91045a088414d830c81f319d477d85a90c060c6a07ac4c900610346018865d0f261d7406840e78cba1e4c3ae803103e2034685f856e809f19743c9875d0ca500d60ed8027006a013c019865d057a1e540b68025009f009c0188655027203e455981390062009c31b804f0986440413b80eb099613241e780f50f19013e09c824b004e159c15e8f232196013c13b8286809f00c40138341033a07c485f9162806b00d40138ac2809712a4892403583b600d401380310caa04e407c804b1e821e6c3ab804f178a2f3407380d0809f00cc7a087911d721e4c3b680270062159c32a813901f205ac0c087a5009e146467490ab04aa088445c4181804e00c432a813901f200cc0b582bd1e821e4475c87930eda1d0c3ae831d24020c4c0ad823703024644674873503e2199c1a0822102d22b74798804c83032f0c5e58fd3009a1a2c4bd416b82d60c74630920082d71e9428c90fc809f2f0c3468bca809704e4025804e81a32f143468bcc809f00b401ac675015900c602780271586034402780350066130c09c80271e821e4c3a1803104ee440402683df20b6424c294815b03aa2aca018c04f006a009c5908035005a19d42b3803081a3013c01a81390066009c59c8bbd24d2172c8538b6e809f00d409c8033005a19d402790a70b9610bc0c087990f221a1c75c8ad10c022b54199866a809f00d401686750ace10bc0188b22806b00d4217804f006a03440b581db804e2a120b5c1390cba1e4475c87930e861d7401382bd13b2092c865831d02b60cac11e85cb0b8e0f7c849804d04ee46941a040d1809e04e401a865d0f261d0c0138b7d057a432c0ad897f04ee44049be804c809f009c068865d006a05ac3ca8a85057a0094027816d958618cc0b6404f809e2a120b5c65d0f261d748b5861b06ca0b3a01ac035004e03445dc8b6f177a18cc32e879502720af40b68bb7009727640f990a6806b0344568895d150e05ac01a804d004a19743c9876d0ab22b5201ac95d150e05ac15e865d0f261db43a1875d03ee012c4528bf10abe472c1f0918d006a0d6c11b81db0632129498f404b8cba1e643438793009600920fbc0d112ba2a1c0b582bd0cba1e6434387930eba159c32a91910ad644845f78bf10c361b845f089dd1bd60a147e5416b857a04e432e87930e861d74865814f04ee056c88081f1009a0f7c69f856a81a319743c9875d03ee07c4013821101a219743c9875d0f223ae409c8567024a256c350816b0ca5084632e87930eba07dc0f8919102721e4475c80270ace04944ae86a102d600920fbc6750272009c1a0865d0f2a159c09282bd029e1a8404f802503ee10bc10885210099084615e865d0f261db41a3892b063a1a3456241f78f361d5c3c88eb90f261db45588a41047201344958ab2835b0dd43a540d5857a3f5c7ed86d908ee19da013c02712be0352095c2492179009e06a865d0f261d7409c856700f2009c33a8c4303e215bc1ab812b08ba49547f240278272035403c80270cba1e4c32a809f046608ac33b831d0d7e27640fb8a872492084424c804d035a18ea0fbc1390ace19540fb42338272035432e87930ace1954119804d042219dc56a81f7844207da119c65507e601e421386770c1e11aa06ac65d0f261d7432981f10eda009409c855f23960d5c4c080d5015a36544b740d58466009c32e87930eba194c0f8876d004a04e42af91cb06ae260406a807712ad035604f865d009a255c15e821312de290428f895d01aa10a424c8755084108ce32e87930eba194c0f8876d004a04e42af91cb06ae26043cc8655046619d418642338d0e1cac4b7422b865648a42e5822a845f143c02641fd8f4201320e5c669132104e609c85670caa) (q (ReplayFast.packedGroup 6 0x1a4047808480e30c3c01a80708033092c017830b048e0c3c148867509d601cc00c8c010662208c1c581b3013611342288354814b0614016408f8abe0f848c68361218901c6514802c80c700bc12381ff005a166c4ed80dd0496091c18782910cea018c193830301d637c2031c02f0002009423d82cb0c1203e428c8b2b21fa115c1d380ce806b069401a91510cea069401a82a70552019c04d82bd053a06dc18e8133005e359c0008033013e009400c833b01ea00f437f827f223a1d0c3b68085014224ac975804c806b019c01a8309006a018c135830f229e00b2031c063064a19d401a82e105c600b40178001034a01cc33d817302f601e40e98025003241140a6824700e2023c35280f90a322cac067408f800201bc1c5818708a22cac01e8c3f009901c623d844500de0e2c3404063860600d6033802d01ca184c33a81a501ce00d40e986e3016a380c135830b233600bc00c8065010a018c77c8b4d1871018e01285fb21fa49ec02680d10776018c067865107121032031ce671cd6322c67683e307c2008c05240358f462a7403186750c26071c01787a3153a0af403280e7063a009400c80f50206344402680d1020a033c73383e1018e023c0388423006904161d3928281a3000403780d10716394472b84fb07c2466404741038002146422880f90a7201ba07cc59b01ba2fec01940f58fe6175a073c6130cea06945a087a3153a0af4073806580ca084c5b340e7834a19d45a0802f028e039c07a83d30b360374304849f02f641144ed804081eb03441c58e5481cf073400c40e5805e0a4431a826902f64162051c0190059012e00f82f08033016400c807900ce01dc29d90fd01462d5410581ac8033019c042804b00b200bc00081df004a157c05080e701ca05a462a81e3144a006409a817f01960c1c18b81bd1b3e45e41998d9881cb009402680cf09460f8482e82b501c9012e033802f004a00042af80f500b20af402580cf01cb013401280e5006602143a387490c7a0f843b487af0cda44dc2de40f580b20282000c001160d03ae000821a81cf00042ab40e580020e4206ec001161d03560008e8881a300041c740cf8002210a063c001139502be0008e4e815b000441b40a180022b8a047c001177502160008ac080e300045e7406780022a5a027c00114fd00f60008ad2806b00045ed403380022c72018c001141500b6000896c804f00044d7401780022c74101830c801b248c699400389520132000c00d0002000c0168a9115320a84289400d802e003432a82c50619005e0138a8f000300340188001002e0ae40198745009e00d47ee8108806b1d1480f837d00ce0e6c61582511fbe190a019c655001a0a9400bc071001a00c400b80af049646ac31182770c99005e32a80030b5100060008655000616b2000c00d000600c432a8745000200cc09b85810b8a0a643dd4011a3ba3b547f2400d804e25940188949038200c44a4800301ca255a002c2a11431000e01e803100060214006800522010036018808522e6092c0088027001a40c41c9827712c900460688030800b0fc438b88c48007000c15e8084800700340018191000a000c008800d006219d4327862f1aca0f7c24c865d0f261d0c0138017185a00d200bc64f0c5e126432e808f0b36065c4304005802e0044018864f0c5e126432e87930e86003401380050bca359423583df006b00d402640178cea0016001800d0321000e0068031002e00140508002800b00c432780850c5e359c88080ad00090216013800d151d005e00b8085013d02b6880824b0db50216008800d004e02142918ada810b003407c40178062005c006865d0c9e18bc24c8011004e023c042850d21962a3a042c79b0eae1e4475c80270109023e3cd87570f223ae43c98743004e01343cb84ff07be02166b285c30b9622446178bd318c6310201ac79709fd005e01880110c9e003432a8035002e2e341248678806b193c31784990cba1e6c3ab87930e86009c01a8079011e0214026879701ba3b8c0bc40858256208a01ac0270c9e18bc24c865d006a23ac4b94035806a0132008c031010a028400880ad04920b9a01ac7911d721e4c3a18027006902b6018865510e619da050c08b012a091456f401180620044042800d0007142c0138655151e259485389d9049605cc318800301aa156a042c00d169a193c31784990caa02140dc802714ad0216018804d0cba003401389c514c10046008803d801a01c2008cb4d1f322fa40084035930e247c04f401180620e4c092800d806200440428dcf006a003401e8be9169a302c082403d802202142cb862d057a1cf41d6878300de00b432a805d12060c2471d40358caa00c400880850226142c2cb8dcf0b2600b401e80a1006a15cc34f8cc90faa00843e9824f015a169c27184df0b8609e420c88650ab502b62b98cc91826093c2cb90670b8202b408e812300ba30a41578272815b09e429b84ee8143373c2b880a1057e1cf46248c248143165c2b889df0c9e18bc49281e51a3a17142c381870db2048c691827880d70ab4063403d8b12086436440339d7a1a7a008c593006200b432a882f0066165c037803d0606027c18684690ae20e64008848d0b0601347e28a0d05262a62008c57100224bc42c38c7920aa171201ec655060600b42cb806f006200cc41785930ae2) (ReplayFast.packedGroup 6 0x3cb400a865f00a6028c2b891870099014e0008003099202943388f2d002a40ac026918717920c6c38386110b56046402980a7062226aa026c85104da00e406c804c81bf00042d182ff023a16542bf827a81bb018425980df09ed035e999848c81ab01c414089ce81a32b745a28c03180e0b4c4f040af815e24e44a040af8a5202ba067c2a116bd023e73a8e77011e323a066c6972211031e2f783a1206502be28f8936815b00e43f940a78006005403c8dd517490286001880a80fb322472a808f1cbd01ee2b8818680f3000c1174039812a3d0a00bc375002a16642ce86470ce6199400b84cb007200845d5874b01ae01f201cd1871dda180c31783a504d211048f589c10eee200a00bc6650b3219cc00a85950b3a191c31684ad005a16ec03d8039181a005c2198dbb048201e40ac8cb710ca059a03cc7eb039e04a4194914901c224743e640398b320dd431685bb0b3a16540168003095a005432380110072022c04c8d1d038a229c24a840b05ea2d9c65b8129039e182a01cc1e50b2a16740088015000612b431686470142056465b81670016219403c8038814300543f58129170e05ba03dcfab03d2085c42840599a564b12025c0a112aa02147308d7909fa396a023c1750919005600a80008073006c1618f0503ca3f6c6794015a1a602bc32480ad008e0054330905f0c2202b432480150cc219c402380af094e14d4180805d205616ac2c5858f1a421c5c02c8329055a2d6c4d98e48802b19cc338832101e6129c7968047015e192405680c7002a4a3c628811b205614b482f8039201a1e3420e851c8073192425390770c4e1c3c0258a80802b031c07984a71e5a19241d6801509e200e4387871c8073129c324801509e202bc19080c7075a201c1d78f2d008e40ac8c38039201a0b0482f40398112270403d4015815e0c8406383ad100e0ebc2538f2d008e192405684d32096046c09d813d09ce3b5c8c385870b1e079c38b8fd508ea21442e283290d6e09c477b803918fe00542ff403980720ca45fa89b31cfa4d0c6c18e79014e0662063c047015e0332023c4a7008e06ec32480ad0cc20f3482f40af8b2a095c2538f2d228a192482f90d306f203cc1908b99004102b60858478814b19cc000406588aa0192051c5bb021d02860508e62801300242c240a19cd613f46bd409b8ce20002018c51b013d000600080308127000c265406f877a01ba047c3bf00dd02161e0806e80ef0f0c037407188d201ba034c39700dd019e27c854480cb13e42a0406189f205da026c5110099014e28a804c809f12bc026403da2be137a019c2bd0a9500be0748114803300640af402d869a0722013c3db0449006614a82ee802f0a7c74040098ace14f2000c001061a019c00c807700cd0006033802d010a002402685fb004e00040178077007a009400b867e805b00cc013800100ce01dc030802480130024042802d11d6019a016c067004a00240428033004e0184000400989f2101c004802d00cd0026033803301ba17440138001010a02b40178077007a035401281b10dde2f9c3488f2108ca116c233819f04fa0022017c085006617ec013800100ee009400b855f00e201bc02380a1122a0134016806501b900b6042802d045200cc01380010bf600bc038806f008e028431e807700d20092016c033004e0004042803d00ee00942fd802f00e201bc0168d3b013e11946c3402d807a028431e849b005a157c2ac876f0ed21d9c3d682b50126443a017c5cb214e005a013c033011e0214033802f061a009c03b8025002e014c02792c902aa03a401e809b1036013204dc3e10b2e01bc8d087270315014e31f830d010a165c0378463063e1bd2013c0dd00ce00cc2fd81e1004a009c2e885fb015e014c9c482bd009d023e007802c80c308ec0164019805a00cc00c8675013e028c01e808f084a013403083170626056c15e87c7009d018600c808f084a013433a80a3007a1aac04f8025005e00042af8033046e1ecc030804f0c7e0c7c0e182b7056a056c1a140618032023c212804d0cea028c01e809f004a00bc000855f0066480413f815b00c20212047c0190cea1aac012802f0002157c01983df03ea43f41a785190d3a4b4c18a83172402037431587b3009e1fb431f8bd080ef092c03b830d003200b488090a7062e113c0b0868925be179a03bc02d011e0dcc03b408f8efa092c1668deb004d01de3a28077009a1d0c01992a90142016401e909302b6432c09781d5057a07fc1ea407784ee00b2039c5190a3e083a038c463006646843bd8eb906c21e040128071063a4a9c03389d9009d01c6231886d0c361bd2034c55f0ad246d43ad83df1d72435c85540658952019418e84c906ae0dc438b810717ce1d6c28c874d21560f7c8d681110049019685f8690806b278c18f89b4803300d400c86750145006600c8758806b006401a8bf280c711840374035806a006433a831d00c600bc019887301ba00040f8855d01aa027c2b6802d0eb609dc75c8b950099018e017802d00c605a482c4063806a07c4012802f00020134031815b007a021424e884a80c7006418c802f058607fa01ac077003219d401a802d145246ac0d5861900c9006600c8261061e00d40524019805a01a4026807100c60c3c01a8019030901a61258071005e018c03782470002009411b81ff04de)))) (q (q (ReplayFast.packedGroup 6 0x2405980310006012c030802b0062007c38b80a5011a0ecc1d8858b009e466c22f802c80c3007c38b801b025a04140c480cd230e2e1a025c01b014a03f48cd80528057018400480bf0056466c025402b80c2018c00d80090062007c38b80a5000602cc05e809d011a022c0eb8387243215c42b380f9080e03ac1b381ef0be6091c00980fd005601b467d80671bb100ae68d8e2f19c2351c0158fb50d8a35d2036c43100da342c6658ccd195a15e40c7818c80db019c6f08dc50af217f44c4406792a201b2031c003001202cc05e800b03ae007c6da8d9d198e01bc6d98387243215c40758567080e364c6cb822700d90186018831d003e0294029845f1291014e00f80e6809739dc73d806f1ce900c600480b3017a00c200bc0a50169000e00f801b0112005c0258015011a02942a181fd02e21c5c03c80030992022c76b932f01f22992025c017012603dc02e8008802f002405980bf002e264c052815301c9010e3ff806300e225f200bc08d003e002405f8017204602cc213840b0016005405e808b0086132c0c4820b0486012c2e285810b120044903404b803e02341d881e908da15f2021c017098e023400f8009017e408c05984270816022c021871704a601d464c85808087002400580890036018405980bd041606144a44017801202fc05280b309a2052c734842b02a5002604d80170086094c004808b0b01010e04d8017003e012c22f8f1f00ce012c00b801f08be014c021800b014a060c0404067801216aa025c009013616ac04d8017233600bc04d8053002a010c00b808d003e00241d9800b01120454001806708160294009808f033a060c087848d0095023e009864101031234040407584a61712029c09b001216ac00b808d003e00241d98053030e137400d808d0112022c052810b0ae6035c782848d0bee46145038013097d014e00d8043002e0024005808d003e48642b88053090a106407085770e5e004c07e8d330105014e90c800b00a60294035c0e1008b39a44b58071013d010e04d8009002e16ac156802f23361302016c01f0e2e0224045801b22122e1c67982530545005e046801f00120ecc00b809b0b56010c0358186802f029400b81090012007c00d802d013616ac86780a1005a002404d85ab0702023400f83b3030e035c86781e501161604205402d8136005400f80170e7a04240468009076612340c3802d1b22024a016c01b011a007c00483b3091a061c39e810900160224030855505f6012c09b810f1b22011409880ae802f026c044808d003e00241d9800b00360294021802d025a150c00b813701ca152405d402d805a023400f80090766010c0c3801500d704fc90c40538136003c03a806a808700b4052809b027e123201ec273136500b602980098206007c047873d001200f4021862f0172031410c801f0e7a03e404d802d25a203840884043807a023c10c801f01c2010a01ec08f0432007c39e8089003600f4722812b024d00f60478219003e023408980090172031407c809b005b023469b8a5d06ce380c1004009811e086400f873d01f2040c005808d00120ec40c3862f005a00f4602812a807b03843864009811e086400f873d01f2006c04d800b011a00547dd81870222043c07d80c301c604c4004803d0ab61f7474240c3811e03e400a8fbb1e96030a088c0f901363b5c2719240818703e400a8fbb030e030c071c4e30c05030e005801b002a03f4098811911e502d62158164811f002c05a801f011a023c1d884e301c203060ab8604811f02d407c809b00160234044808f1f7600b400a80e300060544098906f014a182c03380af018a02e410581b51c51023e0c380c50172082c05a919b011e283c31680f90136022c10080c102222f7c5c340c1811a022c2c483670be902ee63480851b6902d600f81030c5e1c5c4ab801f020618bc38b91871dda27d4046808901162dd41364031841627d2005c01f011a002c1d880150766026c05a80c3017603042c780f91f7600c2051c0a315fd03fe4d687bd01aa33d47198dfb03b2375a018c0a501c210ac1058e6904022d6c07f400b818602ec060808d0116002c018809b0bee061c7dd809b0ae2038409cce691afe04d674e89ac809b088c180815c8063002c06180bb030e04d42b890cf014a026c00a80c30176061c046808b2622013409b8031012607f403c906b14ca4cb209bcea1193a021474a40318062147c56c41358016014e04d85aa8017030c05d8187016a0304045801f0036040c04d80f91f76002c3018eed23e2014c13980e5135a01c40528990801700b400540d180e226b200bc329165208c40684001802e0002099c143000104be30e800082030404000400b80160002095c167000104a62f68000824b311c00041219526000208ccd7300010456977800082271acc0004111a49a0002087c2ff0001042e32f80008213192c00041058c920002081c647000103e62ca800081eb167400040f38b460002077c5711cb103ae0008ed30116330411185951f7503a600083491da6023482988a70b2a00541c340e792661aaa072c0010cca39a2070c66500010366052809e814f03bc0a2401180220802026caff091a005405386a90099029e05180151d424cd402640a380e22eba026c04d12dd014e8c3880b04cd01360498a0d0002000c26480a50ce2) (q (ReplayFast.packedGroup 6 0x18bc34982c68067026c05283d7002a00cc100800d03f500ce00a809b014a0f5c8ee842b0ae616ac2ba8b1501fd00a60528b6a804f026c0528105004e477407483d700b60174734800316da045c3c6842702a5009e0528015001e03bc5ad809b135a006c0028e69083e09bc4c5401b8036397c3688e9c801f029404d80151ab6009c35b8e691daa00ac00780f911ae3eec1c5802901360ab463380a5013600543bb8d8a8053026c05280270d6e39a476a802b002a356c00780f911ae1bb407d8082804f026c07a8df100520ea454a80290136356c0528015004e00cc376896b016e10ea014c029013603d447280070ba239c2016c5d10c021dec75c89991286269403992608053026c07a8a9111ca0ab40038e71214e0fa2013cb6517fa3f3a003c0270136001c07a88e51ce20ab44d8802d01e600a46f8828316221734020820507a62fd4644825f04ca38343788cea805b026c58d4027800e026c05286b715fe39a40388b1a800f26c4003809b01f203d40528aff004e01c473483d70069009e00380f501f2026c4d8802d0069001e58880271362001c6f88207013600e4079803d1c4e2c5402080cf03fe0a640848b251dd900f601c89b1000e0f4c2934039800e009c04580171361001e04d8e27004e001c46889db04d2058a003c9db0132022c0528215007212547138e6902c6003c0038b60807303cc02c8a0c804f009c62b809b02c6389a013ca530136009c1ed8a0d1cd2029457f8b1b08ca2b0c24b896e804f4774013826f1419009e8ee809b0b563b7c2b88e69014a10ac0514001814a0002011c3cb0079001606a848d1cd10006002809b01f203d401180271c4e00bc7348d5d091a0f5c0238b8500fa39bc20f8035135a26c4030826f0002396201ac527200235fa017c0f501f2026c74e89ad005a006c293858f1cbd00b68ee801104de2822013c00501ea026c6ad86b71cd23b5400d8a3d0055008e00280f50b0e397c011828d0c1a39a405e801a804700142c38e5f007e16246f880f501f2026c2ba8e2704ea009c644807d003602a473484491aba1234936854f170a101c20f8da51cca39bc6758193086e008c3cf4027a3ba004467581d91ba1001604d80051cde30e401c802d056239c40138a11135a00d4706804b005e39942e385b51895012e0028e6f187200e4158802d1ce200bc2e183e8806b276c00b8b1503ca03cc0ff402f987211340568a7a804f30e401c82b10e12188416c4005800a2b7404f85231621005e02d8526800b005c0028e5f018e45b2002c017003e37c42f785b311ca389c4dd843d009a00d42938b15040e009c02d80051cd203cc0ff80b10492079c706802f216e077201ac04d002e2394713801f1be217bc02889ad00c2014c025803522023a7c72440538a46027a026c01711ca389c00f8df100a2042c02689ad00a601864c685232271014e1648df10bde16cc5ac8e0d04962662026c5ef003e26ec4728527162a016c07981ff205601341004051821617bc00f89bb11ca26c40b18527162a081c02d80cf01e607fc815804d849224fc592404b865224b4724401f93b60a5c84340178a3239c400f8e5f0082005c2e885090bb6057c1768d4f09ae14c4608401793b639c401485c501e601a400b8c168053276c50680a7139a016200fce710a32112c028804b076e0ee401480f3003e40c408680a70a122832025ce551cca356c2228a111cd210842048bcd178a148c5ec402980a239542258e65076e0ee407983d107a640c47348c8917ea00a42e889b0807b111487f80d6806304145b68edd09dd00b601c91028057395403b8c888037021464440178b9a3052007cc8900ee021472a90151cbd0036052802b003e03e4155800d0e2e079c4f4802d0766026404b832f0446026c6ad800300b600f404f9343019239a458a80d0801b00b4015801f01f20ecc04c8097065e0ed4082809b1ab6000c02d801b0c5e478400684c1014a014c07e81d102a206d41808e26801b00b407c802b003e0ecc04c82230136356c49083b521fe000c02d801b014a038400b8c0b0202003c07e800d0099005e0708e69013609640f78571084201fc00b402f9a720ca2016c01f0e7a0424015800300b6006c04d80f9076604bc1da8099012e356c052802d005e18bc8fb86af09c600c408780fb03a61a6a016c02b003e1cf41d983b5014a025c09781090006006c5a59185005a138c06f805b01f6074c09888f2805f042417e84e30c5d00b604d802f002500ae016809b00560ab4001805b030e15c4139898a805700b4001805b003e006c04d8c0b01f200ac39e81ef182609042f782b104e6038409a8e68805b000c02d8187243200b409f40318bde04e2016c0f90056026c298802f1e3e00b40528044805b03e416d802b803e00b438b800300563eec02d92190036026c05280310dba2a748108a0700f6038412681ef17ea025412382a3128500c604d80a500a601aa016c00300563eec02d8329005a15c40258030805b00b473d404b8136029c50740319f7615c4001805b01c239a41948bf5136600b664780851ced00ae001800b80b6061a001c09b001202f4001800b0166082c00f873d011a01740158df71a320ec2015c0a5017a0234044802b0a86389c0b1898d1cde148c0e5402b821204745b6400b821e0172001c009017e039404580890016) (ReplayFast.packedGroup 5 0x3c03e80150136001407780a701f20e2c052826f010e107c0224011801e12ec002810505122af414782eb002e004c13480591f56004200bc0a5001e2af408e8005052e0a24004809b002a0f5c5088026802700141478fd713e9003e002809b000e163c00f800f05da139c284400f800a163c00e89db1bee002404d85310016049404c828920a6003c02c801181e600ca007c0050b1e026c29880288017276c14a801905d23d64196804f014e0c6478f8cf28013001404a80090016003c2c78df7002e0492007c00b0012041469182f68017022404a8005014a026c00a8223043a03e407a858f1f76357400540098112025400280a50136041400a811b02461af410e80f901ea163c7dd8d5d00be034a002c09b014a002404a80971382004400983d7000a03d42fb8a10800b002404480131da6026c05283d70022003c00291dd0855004e008809b00122704052801301ea3574734801b0055004e01080131be100860048097013602542fb80170042008c09280c1034e0684443831513663932011c0a5002a046c0d181a9023e032c9cd89451b51008600880070ba226a200bc1a5035e0302009c009012e026c04a85f700222704003800f16b602ac07982010b9e00940ca81fe8023026c00489c1135a149c004809b135a003c07a8df107a60ea469181230335003e04d80091382022400b400981360294082800901ea00441e980231be2003c0a0803705f20ea2007c0110012005404d80a50046009c6f880f5001e036c1d4400f802a026c05280110046009c6f8800907b60f641e980f5001e004c0108129075100860048011002a026c0528023004e01541e9810500ae05f401b82f922122a52009c055020a0624215818500ae03c409984ef09e6008428387b10416307400940279682404421d896a8047008c0078b15014a002400883db1cd2027c232899d1316125c4a14023820a004400480f31dfa40c43a9804f07b639a400780a5000e036428f8e6f00ca3a72008c00f0a4e002407a89a9013626b4008800901e6003c05280070ba2269c016802303e20ccc297402384d2174400a802d1332250c125808700461d744e481070a7e274a011c7a9066641c2008c00901e6003c01a4009801e026c0528027002200ac7348009004600d61008b00801300ac73480a5013600cc03e8445092a02e400492248067029404d802b1cd2008e07c802300f90046013800f014a026c08291dd07ae39a42158033041609ac02d8b2d0116004412e87bf02420c440c280428023026c00791dd004e00cc137805b002203e44dd808d0116017410580a507ae10ac0828e030b860cb46e990ff16ca))) (q (ReplayFast.packedGroup 2 0x3b406e93ab266e2522001c0170022003c25d8009000a029404d8015000e276c00f821f0b56000c00685811dba002c28440178026003c00280a50136162410c80171cd200c41758924802f0ab401740138022001404d801701ea004c3e2803a802f460405340138136003c00480050026356c04882088027) (q (ReplayFast.packedGroup 1 0x3e402c8d5b13da227a003c09b055a389c0248a0880070024002809b014a0054082800f09760044009800301ea07ac10f862d009e14c40058c33219a) (ReplayFast.packedGroup 0 0x1c2000404d80050012000c5ef8007028a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35714 : (runProg 6 (evenMask 217) (s35714,get4 s35714 0) p35714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h69 h84 h90 h96 h108 h113 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s35714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4215 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z5201 u22 22) u26 26) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R Z1921 u69 69),Z5797,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7623 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4499,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1146 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z6840 u28 28),Z2069,Z2069⟩,⟨Z3323,(R (R Z7799 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z4784 u26 26) u90 90),Z493,Z493⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5403 u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7022,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3616⟩,⟨⟨(R Z699 u94 94),(R Z5036 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R (R Z5550 u29 29) u127 127),Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z7365,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4283 u26 26) u90 90),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z967 u84 84),(R (R Z5226 u22 22) u29 29),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5821,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7690 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4579,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1200 32),(R (R Z5355 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2093 57),Z6882,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3378,(R (R Z7843 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z535,Z4838,Z535,Z535⟩,⟨(R u32 Z1562 32),(R Z5420 u29 29),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2405,(R (R Z7141 u44 44) u108 108),Z2405,Z2405⟩,Z3671⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,(R Z5662 u127 127),Z1792,Z1792⟩,⟨(R u116 Z2704 116),(R Z7447 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4314 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1050,(R Z5266 u22 22),Z1050,Z1050⟩,⟨(R u7 Z1997 7),(R Z5861 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7733 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4635,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R (R Z5371 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6934,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3430⟩,⟨⟨Z577,(R Z4888 u127 127),Z577,Z577⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2451 u127 127),(R (R Z7223 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3733⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5114 u29 29) u84 84) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1825,Z5719,Z1825,Z1825⟩,⟨Z2761,(R Z7491 u28 28),Z2761,Z2761⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4386 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5302 u22 22) u127 127),Z1105,Z1105⟩,⟨Z2041,(R Z6769 u28 28),Z2041,Z2041⟩,⟨(R u128 Z3104 128),(R Z7751 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4698,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5387 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2228,(R (R Z6988 u44 44) u108 108),Z2228,Z2228⟩,Z3505⟩,⟨⟨Z628,(R (R (R Z4944 u14 14) u26 26) u90 90),Z628,Z628⟩,⟨Z1724,(R Z5508 u127 127),Z1724,Z1724⟩,⟨(R u57 Z2515 57),(R (R Z7289 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3780⟩,⟨⟨(R u1 Z827 1),(R Z5158 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5757,Z1879,Z1879⟩,⟨Z2848,(R (R Z7563 u44 44) u108 108),Z2848,Z2848⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4255 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R (R (R Z5205 u22 22) u26 26) u90 90),Z928,Z928⟩,⟨Z1925,Z5803,Z1925,Z1925⟩,⟨(R u128 (R u116 Z2909 116) 128),(R (R Z7639 u44 44) u108 108),(R u128 (R u116 Z2909 116) 128),(R u128 (R u116 Z2909 116) 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4511 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5331 u26 26) u29 29) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2074,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2074,Z2074⟩,⟨Z3337,(R (R Z7814 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z503,(R (R Z4789 u26 26) u90 90),Z503,Z503⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5407 u26 26) u90 90) u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2334,(R (R Z7031 u44 44) u108 108),Z2334,Z2334⟩,Z3635⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5048 u14 14),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1763 u66 66),(R Z5564 u29 29),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u116 Z2646 116),Z7383,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4294 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5231 u22 22) u29 29),Z973,Z973⟩,⟨(R (R Z1975 u110 110) u118 118),Z5835,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z7694 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4587 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R (R Z5359 u26 26) u90 90),Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6905,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385⟩,⟨⟨Z543,Z4846,Z543,Z543⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5424 u29 29),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2413,(R (R Z7154 u44 44) u108 108),Z2413,Z2413⟩,Z3689⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1799,Z5691,Z1799,Z1799⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7452 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨Z1056,(R Z5283 u22 22),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z5869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4647 u127 127),Z387,Z387⟩,⟨Z1341,(R (R Z5375 u26 26) u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6945,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z584,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z584,Z584⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7247,Z2463,Z2463⟩,Z3739⟩,⟨⟨Z797,(R Z5134 u84 84),Z797,Z797⟩,⟨(R (R Z1844 u44 44) u52 52),Z5730,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7515,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,Z4014⟩⟩,⟨⟨⟨Z247,(R Z4407 u29 29),Z247,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5311 u22 22) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2047,(R (R Z6789 u44 44) u108 108),Z2047,Z2047⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4719 u127 127),Z436,Z436⟩,⟨Z1378,(R (R Z5391 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2234,(R Z6996 u28 28),Z2234,Z2234⟩,Z3517⟩,⟨⟨Z635,(R (R (R Z4948 u14 14) u26 26) u90 90),Z635,Z635⟩,⟨Z1732,(R Z5529 u29 29),Z1732,Z1732⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7300,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R Z5175 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5772,Z1898,Z1898⟩,⟨Z2855,(R Z7588 u28 28),Z2855,Z2855⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4269 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5210 u22 22),Z941,Z941⟩,⟨(R (R Z1945 u46 46) u54 54),Z5811,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u128 Z2913 128),(R (R Z7663 u44 44) u108 108),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4542,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5335 u26 26) u29 29) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2079,Z6853,Z2079,Z2079⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩,⟨⟨Z518,(R (R Z4793 u26 26) u90 90),Z518,Z518⟩,⟨Z1490,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1490,Z1490⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7049 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R u7 Z713 7),(R (R Z5066 u22 22) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1768,(R (R Z5571 u29 29) u127 127),Z1768,Z1768⟩,⟨(R Z2665 u113 113),(R Z7401 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4299 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5247 u22 22),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5843,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7705,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4607,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5363 u26 26) u90 90),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2123 121),Z6923,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3413⟩,⟨⟨Z547,Z4856,Z547,Z547⟩,⟨(R Z1605 u127 127),Z5450,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2431,(R (R Z7169 u44 44) u108 108),Z2431,Z2431⟩,Z3707⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1813,(R Z5707 u127 127),Z1813,Z1813⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7458,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3895⟩⟩,⟨⟨⟨Z163,Z4350,Z163,Z163⟩,⟨Z1064,(R Z5289 u22 22),Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z6719,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),(R Z7742 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4658,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1362 u28 28),(R (R Z5379 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6973,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3471⟩,⟨⟨(R Z594 u108 108),(R (R Z4934 u14 14) u22 22),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5487 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7254 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R Z808 u96 96),(R Z5142 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u116 Z1850 116),Z5741,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2830,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2830,Z2830⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z4471,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1129,(R (R Z5317 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2055,(R Z6808 u28 28),Z2055,Z2055⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z467,(R Z4730 u127 127),Z467,Z467⟩,⟨Z1386,(R (R Z5395 u26 26) u90 90),Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z7003,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3524⟩,⟨⟨(R Z646 u69 69),(R Z4964 u14 14),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1740,(R Z5533 u29 29),Z1740,Z1740⟩,⟨(R u116 Z2602 116),Z7340,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3806⟩,⟨⟨Z864,(R (R Z5191 u84 84) u127 127),Z864,Z864⟩,⟨Z1903,(R Z5785 u127 127),Z1903,Z1903⟩,⟨(R Z2873 u127 127),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4275 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z5219 u22 22),Z958,Z958⟩,⟨Z1951,(R Z5816 u127 127),Z1951,Z1951⟩,⟨(R u128 Z2924 128),(R (R Z7682 u44 44) u108 108),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4559,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R (R Z6874 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3372,Z7831,Z3372,Z3372⟩⟩,⟨⟨Z525,(R (R Z4797 u26 26) u90 90),Z525,Z525⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5415 u26 26) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,(R Z7118 u28 28),Z2401,Z2401⟩,Z3656⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z5582 u29 29),Z1787,Z1787⟩,⟨(R u116 Z2697 116),(R Z7434 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5257 u22 22) u127 127),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u7 Z1992 7),Z5847,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R (R Z7719 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4618 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1251 57),(R (R Z5367 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2131,Z6927,Z2131,Z2131⟩,Z3424⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4875 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5454,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2440,Z7193,Z2440,Z2440⟩,Z3713⟩,⟨⟨(R u32 Z768 32),(R Z5095 u84 84),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1817,Z5714,Z1817,Z1817⟩,⟨(R (R Z2741 u54 54) u61 61),Z7473,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3967⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4366 u127 127),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1073 u69 69),(R Z5293 u22 22),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2030,Z6751,Z2030,Z2030⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7747 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4670 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R (R Z5383 u26 26) u90 90),Z1368,Z1368⟩,⟨(R Z2210 u44 44),(R (R Z6978 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3498⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4940 u14 14) u26 26) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1715,Z5501,Z1715,Z1715⟩,⟨(R u128 Z2500 128),(R (R Z7274 u44 44) u108 108),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3763⟩,⟨⟨(R u1 Z814 1),(R Z5150 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1860 116),(R Z5751 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2834,(R (R Z7548 u44 44) u108 108),Z2834,Z2834⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨Z293,Z4486,Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z6829 u28 28),Z2061,Z2061⟩,⟨Z3317,(R (R Z7783 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z4751 u22 22) u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1391,(R (R Z5399 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2295,Z7015,Z2295,Z2295⟩,Z3575⟩,⟨⟨Z679,(R Z5005 u14 14),Z679,Z679⟩,⟨Z1746,(R Z5539 u29 29),Z1746,Z1746⟩,⟨Z2632,(R Z7355 u28 28),Z2632,Z2632⟩,Z3825⟩,⟨⟨Z897,(R (R (R Z5197 u22 22) u26 26) u90 90),Z897,Z897⟩,⟨Z1911,Z5791,Z1911,Z1911⟩,⟨(R Z2877 u127 127),Z7605,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4189 u22 22) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4218 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5202 u22 22) u26 26) u90 90),Z917,Z917⟩,⟨(R Z1922 u69 69),Z5799,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7627 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4502,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5328 u26 26) u29 29) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z6841 u28 28),Z2070,Z2070⟩,⟨Z3326,Z7802,Z3326,Z3326⟩⟩,⟨⟨Z496,(R (R (R Z4785 u26 26) u29 29) u90 90),Z496,Z496⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5404 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7024,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3619⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5039 u14 14),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1760 u66 66),(R Z5556 u29 29),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2638 u52 52),(R (R Z7366 u44 44) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4286 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R (R Z5227 u22 22) u29 29),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1972 u110 110),(R Z5827 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2946 57),(R Z7691 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1202 32),(R (R Z5356 u26 26) u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2095 57),(R (R Z6897 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,(R (R Z7845 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z538,Z4839,Z538,Z538⟩,⟨(R u32 Z1563 32),(R Z5421 u29 29),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2407,Z7145,Z2407,Z2407⟩,Z3672⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1793,Z5667,Z1793,Z1793⟩,⟨(R u116 Z2706 116),(R Z7448 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R (R Z5267 u22 22) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z5864,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z7734 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4639,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6936 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3437⟩,⟨⟨Z578,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),Z578,Z578⟩,⟨(R u1 Z1672 1),(R Z5472 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u127 127),(R Z7238 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3735⟩,⟨⟨Z785,(R Z5127 u84 84),Z785,Z785⟩,⟨Z1831,Z5721,Z1831,Z1831⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7494,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4391 u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5305 u22 22),Z1108,Z1108⟩,⟨Z2042,(R (R Z6775 u44 44) u108 108),Z2042,Z2042⟩,⟨(R u116 Z3106 116),(R Z7754 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R Z5388 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2230,(R Z6992 u28 28),Z2230,Z2230⟩,Z3508⟩,⟨⟨Z629,(R (R (R Z4945 u14 14) u26 26) u90 90),Z629,Z629⟩,⟨Z1726,(R Z5521 u29 29),Z1726,Z1726⟩,⟨(R u57 Z2516 57),Z7295,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R (R Z5164 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨Z2850,(R Z7578 u28 28),Z2850,Z2850⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4258 u26 26) u29 29) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R (R Z5206 u22 22) u26 26) u90 90),Z935,Z935⟩,⟨Z1928,(R Z5806 u127 127),Z1928,Z1928⟩,⟨(R u116 Z2910 116),(R Z7643 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4523,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5332 u26 26) u29 29) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2075,(R Z6845 u28 28),Z2075,Z2075⟩,⟨Z3339,Z7816,Z3339,Z3339⟩⟩,⟨⟨Z514,(R (R Z4790 u26 26) u90 90),Z514,Z514⟩,⟨Z1484,(R (R Z5408 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2336,(R (R Z7033 u44 44) u108 108),Z2336,Z2336⟩,Z3642⟩,⟨⟨Z705,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),Z705,Z705⟩,⟨(R Z1764 u66 66),(R (R Z5565 u29 29) u127 127),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R u116 Z2647 116),(R (R Z7388 u44 44) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4295 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R (R Z5232 u22 22) u29 29),Z976,Z976⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5836 u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7696 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4590,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5360 u26 26) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386⟩,⟨⟨Z544,Z4849,Z544,Z544⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5425 u29 29),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2423,Z7157,Z2423,Z2423⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1802,Z5696,Z1802,Z1802⟩,⟨(R u116 (R Z2715 u84 84) 116),Z7454,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3883⟩⟩,⟨⟨⟨Z156,Z4342,Z156,Z156⟩,⟨Z1058,(R (R Z5284 u22 22) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2016 71),(R Z5870 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z7738 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4650,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R (R Z5376 u26 26) u90 90),Z1355,Z1355⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z6955 u44 44) u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z586,(R (R (R Z4923 u14 14) u22 22) u29 29),Z586,Z586⟩,⟨(R u65 Z1692 65),Z5479,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7248 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3754⟩,⟨⟨Z799,(R Z5136 u84 84),Z799,Z799⟩,⟨Z1845,Z5734,Z1845,Z1845⟩,⟨Z2825,(R (R Z7518 u44 44) u108 108),Z2825,Z2825⟩,Z4030⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4411 u29 29),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5313 u26 26) u29 29) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2048,(R Z6796 u28 28),Z2048,Z2048⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7760 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨Z1381,(R (R Z5392 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2235,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2235,Z2235⟩,Z3519⟩,⟨⟨Z637,(R (R (R Z4949 u14 14) u26 26) u90 90),Z637,Z637⟩,⟨Z1734,(R Z5530 u29 29),Z1734,Z1734⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7333 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R Z5184 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5775,Z1899,Z1899⟩,⟨Z2863,(R Z7589 u28 28),Z2863,Z2863⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4270 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5211 u22 22),Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),Z5812,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u128 (R u116 Z2921 116) 128),(R (R Z7669 u44 44) u108 108),(R u128 (R u116 Z2921 116) 128),(R u128 (R u116 Z2921 116) 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4543,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5336 u26 26) u29 29) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,(R (R Z6859 u44 44) u108 108),Z2080,Z2080⟩,⟨Z3353,Z7826,Z3353,Z3353⟩⟩,⟨⟨Z519,(R (R Z4794 u26 26) u90 90),Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5412 u26 26) u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R (R Z5068 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,(R (R Z5576 u29 29) u127 127),Z1770,Z1770⟩,⟨(R u116 Z2693 116),(R (R Z7407 u44 44) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4302 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5248 u22 22),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z5844,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z7707,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4610,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5364 u26 26) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2125 121),Z6924,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3415⟩,⟨⟨Z548,Z4862,Z548,Z548⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5451,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2432,Z7173,Z2432,Z2432⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R (R Z5088 u29 29) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1814,Z5709,Z1814,Z1814⟩,⟨Z2719,(R (R Z7464 u44 44) u108 108),Z2719,Z2719⟩,Z3939⟩⟩,⟨⟨⟨Z164,Z4355,Z164,Z164⟩,⟨Z1067,(R Z5290 u22 22),Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z6725,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u127 127),(R Z7743 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4659,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R (R Z5380 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,Z6975,Z2189,Z2189⟩,Z3472⟩,⟨⟨(R Z595 u108 108),(R (R Z4935 u14 14) u22 22),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2488 128),Z7258,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3760⟩,⟨⟨(R Z809 u96 96),(R Z5144 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u116 Z1854 116),(R Z5742 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2831,(R Z7528 u28 28),Z2831,Z2831⟩,(R (R (R Z4057 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,Z4474,Z287,Z287⟩,⟨(R u7 Z1132 7),(R (R Z5318 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2057,Z6811,Z2057,Z2057⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7771,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z470,(R (R (R Z4735 u14 14) u26 26) u90 90),Z470,Z470⟩,⟨Z1388,(R (R (R Z5396 u26 26) u90 90) u127 127),Z1388,Z1388⟩,⟨(R Z2239 u108 108),(R (R Z7005 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3546⟩,⟨⟨(R Z647 u69 69),(R (R Z4973 u14 14) u29 29),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1741,(R Z5534 u29 29),Z1741,Z1741⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7343 u28 28),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3808⟩,⟨⟨Z868,(R (R (R Z5193 u22 22) u26 26) u90 90),Z868,Z868⟩,⟨Z1905,(R Z5788 u127 127),Z1905,Z1905⟩,⟨Z2874,(R Z7594 u28 28),Z2874,Z2874⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4278 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R Z5223 u22 22) u29 29),Z961,Z961⟩,⟨Z1954,Z5817,Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R (R Z7684 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4562,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1177,(R (R Z5352 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z6875,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7834,Z3373,Z3373⟩⟩,⟨⟨Z526,(R (R (R Z4798 u26 26) u90 90) u127 127),Z526,Z526⟩,⟨(R Z1499 u125 125),(R (R (R Z5416 u26 26) u90 90) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2402,(R (R Z7124 u44 44) u108 108),Z2402,Z2402⟩,Z3658⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R (R Z5586 u29 29) u127 127),Z1788,Z1788⟩,⟨(R u116 Z2698 116),Z7437,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u22 22),(R Z5260 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1993 7),Z5848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R (R Z7723 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4619 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5368 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2136,Z6929,Z2136,Z2136⟩,Z3425⟩,⟨⟨Z573,Z4876,Z573,Z573⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5456,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2448 u127 127),(R (R Z7198 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3716⟩,⟨⟨Z776,(R Z5100 u84 84),Z776,Z776⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7479 u44 44) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4374 u29 29),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1074 u69 69),(R Z5295 u22 22),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2033,Z6752,Z2033,Z2033⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7748 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4671 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5384 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z6979,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3500⟩,⟨⟨Z599,(R (R (R Z4941 u14 14) u26 26) u90 90),Z599,Z599⟩,⟨Z1718,(R Z5502 u127 127),Z1718,Z1718⟩,⟨(R (R Z2502 u108 108) u110 110),Z7275,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3775⟩,⟨⟨(R u1 Z817 1),(R Z5151 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1863 116),(R Z5752 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2836,(R (R Z7557 u44 44) u108 108),Z2836,Z2836⟩,(R Z4083 u14 14)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4487,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),(R (R Z5323 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,Z6832,Z2062,Z2062⟩,⟨Z3318,(R (R Z7787 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R (R Z4752 u26 26) u84 84) u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1392,(R (R Z5400 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2306,(R (R Z7018 u44 44) u108 108),Z2306,Z2306⟩,Z3579⟩,⟨⟨Z680,(R Z5008 u14 14),Z680,Z680⟩,⟨Z1749,(R Z5540 u29 29),Z1749,Z1749⟩,⟨Z2633,(R Z7357 u28 28),Z2633,Z2633⟩,Z3826⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z5198 u22 22) u26 26) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z1914,Z5793,Z1914,Z1914⟩,⟨Z2878,Z7607,Z2878,Z2878⟩,(R (R (R Z4190 u22 22) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4250 u22 22) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,(R (R (R Z5203 u22 22) u26 26) u90 90),Z921,Z921⟩,⟨(R Z1923 u69 69),Z5800,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7629 u44 44) u108 108),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4506,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5329 u26 26) u29 29) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z6842 u28 28),Z2071,Z2071⟩,⟨Z3328,(R (R Z7808 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z497,(R (R Z4787 u26 26) u90 90),Z497,Z497⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5405 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7026,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5040 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1761 u66 66),(R Z5557 u29 29),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u116 Z2644 116),(R (R Z7379 u44 44) u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4290 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5228 u22 22) u29 29),Z969,Z969⟩,⟨(R Z1973 u118 118),Z5830,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),(R Z7692 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4585 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u22 22),(R (R Z5357 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2102 57),Z6901,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3382,Z7847,Z3382,Z3382⟩⟩,⟨⟨Z540,Z4842,Z540,Z540⟩,⟨Z1590,(R Z5422 u29 29),Z1590,Z1590⟩,⟨Z2409,(R (R Z7148 u44 44) u108 108),Z2409,Z2409⟩,Z3675⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z5670,Z1794,Z1794⟩,⟨(R u116 Z2709 116),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4325,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,(R Z5277 u22 22),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z5866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),(R Z7735 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4642,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R Z5373 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6940,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨Z580,(R (R Z4914 u14 14) u84 84),Z580,Z580⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2453 u127 127),Z7241,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3737⟩,⟨⟨Z788,(R Z5128 u84 84),Z788,Z788⟩,⟨(R (R Z1839 u44 44) u52 52),Z5722,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z7497 u44 44) u108 108),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4394 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5306 u22 22) u127 127),Z1114,Z1114⟩,⟨Z2044,Z6781,Z2044,Z2044⟩,⟨(R u128 (R u116 Z3115 116) 128),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u128 (R u116 Z3115 116) 128),(R u128 (R u116 Z3115 116) 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4706 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R (R Z5389 u26 26) u90 90) u127 127),Z1375,Z1375⟩,⟨Z2232,(R Z6993 u28 28),Z2232,Z2232⟩,Z3512⟩,⟨⟨Z631,(R (R (R Z4946 u14 14) u26 26) u90 90),Z631,Z631⟩,⟨Z1729,(R Z5523 u29 29),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z7297 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R u65 Z843 65),(R Z5165 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5761,Z1893,Z1893⟩,⟨Z2852,Z7581,Z2852,Z2852⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4259 u26 26) u29 29) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),Z938,Z938⟩,⟨Z1931,Z5809,Z1931,Z1931⟩,⟨(R u116 Z2911 116),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4527,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5333 u26 26) u29 29) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2077,(R Z6847 u28 28),Z2077,Z2077⟩,⟨Z3341,Z7822,Z3341,Z3341⟩⟩,⟨⟨Z515,(R (R Z4791 u26 26) u90 90),Z515,Z515⟩,⟨Z1485,(R (R Z5409 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2339,Z7035,Z2339,Z2339⟩,Z3644⟩,⟨⟨(R u7 Z707 7),(R (R Z5064 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5567 u29 29),Z1765,Z1765⟩,⟨(R u116 Z2648 116),(R (R Z7392 u44 44) u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4297 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R (R Z5233 u22 22) u29 29),Z982,Z982⟩,⟨Z1977,(R Z5837 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7698,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4595,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5361 u26 26) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),(R (R Z6913 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨Z545,Z4852,Z545,Z545⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5426 u29 29),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2428,(R (R Z7163 u44 44) u108 108),Z2428,Z2428⟩,Z3694⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,Z5705,Z1805,Z1805⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7456,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3884⟩⟩,⟨⟨⟨Z161,Z4343,Z161,Z161⟩,⟨Z1060,(R Z5286 u22 22),Z1060,Z1060⟩,⟨(R u71 Z2018 71),(R Z5871 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),(R Z7740 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5377 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6967 u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3447⟩,⟨⟨Z589,(R (R Z4925 u14 14) u22 22),Z589,Z589⟩,⟨(R u65 Z1694 65),Z5485,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7252 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R Z805 u96 96),(R Z5138 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u116 Z1847 116),Z5735,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2826,(R Z7522 u28 28),Z2826,Z2826⟩,Z4038⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4418 u29 29) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5315 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2053,Z6799,Z2053,Z2053⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7762 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4726 u127 127),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1384,(R (R Z5393 u26 26) u90 90),Z1384,Z1384⟩,⟨(R Z2236 u108 108),(R Z6998 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3521⟩,⟨⟨Z641,(R (R (R Z4950 u14 14) u26 26) u90 90),Z641,Z641⟩,⟨Z1735,(R (R Z5531 u29 29) u127 127),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z7336,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u65 Z854 65),(R Z5187 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨Z2864,(R Z7590 u28 28),Z2864,Z2864⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4271 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z5215 u22 22),Z954,Z954⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5813 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u128 (R u116 Z2922 116) 128),Z7675,(R u128 (R u116 Z2922 116) 128),(R u128 (R u116 Z2922 116) 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4551 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5337 u26 26) u29 29) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,(R (R Z6865 u44 44) u108 108),Z2081,Z2081⟩,⟨Z3355,(R (R Z7827 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z522,(R (R Z4795 u26 26) u90 90),Z522,Z522⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5413 u26 26) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7075,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,(R Z5579 u29 29),Z1771,Z1771⟩,⟨(R u116 Z2694 116),(R Z7413 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4303 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5250 u22 22),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5845,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z7708 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4611,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5365 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3417⟩,⟨⟨Z551,Z4868,Z551,Z551⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5452,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2434,Z7179,Z2434,Z2434⟩,Z3710⟩,⟨⟨Z754,(R Z5093 u84 84),Z754,Z754⟩,⟨Z1815,Z5711,Z1815,Z1815⟩,⟨Z2735,(R (R Z7470 u44 44) u108 108),Z2735,Z2735⟩,Z3947⟩⟩,⟨⟨⟨Z185,Z4358,Z185,Z185⟩,⟨(R Z1070 u69 69),(R (R Z5291 u22 22) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2023 71),(R (R Z6727 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),Z4663,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5381 u26 26) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2204,Z6976,Z2204,Z2204⟩,Z3489⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4937 u14 14) u26 26) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1706 u113 113),Z5492,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2489,(R (R Z7261 u44 44) u108 108),Z2489,Z2489⟩,Z3761⟩,⟨⟨(R Z810 u96 96),(R Z5145 u84 84),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u116 Z1856 116),(R Z5746 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2832,(R (R Z7535 u44 44) u108 108),Z2832,Z2832⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z288,Z4478,Z288,Z288⟩,⟨(R u7 Z1135 7),(R (R Z5319 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R (R Z6814 u44 44) u108 108),Z2058,Z2058⟩,⟨(R u128 (R u126 Z3304 126) 128),(R (R Z7772 u44 44) u108 108),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z473,(R Z4745 u14 14),Z473,Z473⟩,⟨Z1389,(R (R Z5397 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z7011,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3560⟩,⟨⟨(R Z649 u69 69),(R (R Z4977 u14 14) u29 29),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1743,(R Z5535 u29 29),Z1743,Z1743⟩,⟨Z2613,(R (R Z7349 u44 44) u108 108),Z2613,Z2613⟩,Z3823⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1908,Z5789,Z1908,Z1908⟩,⟨(R Z2875 u127 127),Z7597,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4279 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5224 u22 22) u29 29),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z5818,Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z7688 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4567,Z334,Z334⟩,⟨Z1182,(R (R Z5353 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,(R (R Z7837 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z529,(R Z4799 u29 29),Z529,Z529⟩,⟨Z1553,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1553,Z1553⟩,⟨Z2403,(R Z7128 u28 28),Z2403,Z2403⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z5656,Z1790,Z1790⟩,⟨(R u116 Z2700 116),(R (R Z7440 u44 44) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4310 u26 26) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1048 u22 22) u29 29),(R Z5261 u22 22),(R (R Z1048 u22 22) u29 29),(R (R Z1048 u22 22) u29 29)⟩,⟨(R u7 Z1995 7),(R Z5851 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R (R Z7727 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4623,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R (R Z5369 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6931,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z574,(R Z4882 u127 127),Z574,Z574⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨Z2449,(R (R Z7211 u44 44) u108 108),Z2449,Z2449⟩,Z3719⟩,⟨⟨(R u32 Z777 32),(R (R Z5105 u29 29) u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1819,(R Z5716 u127 127),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7483 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4379 u29 29),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R Z1075 u69 69),(R Z5296 u22 22),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2035,(R (R Z6760 u44 44) u108 108),Z2035,Z2035⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7749 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5385 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2213 u44 44),Z6981,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4942 u14 14) u26 26) u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1720,Z5506,Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R (R Z7283 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨(R u1 Z823 1),(R Z5153 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1866 u108 108),Z5753,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2839,Z7558,Z2839,Z2839⟩,(R Z4086 u14 14)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4494,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1143 7),(R (R Z5324 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R (R Z6835 u44 44) u108 108),Z2067,Z2067⟩,⟨Z3319,(R (R Z7791 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R (R Z4768 u22 22) u26 26) u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1393,(R (R Z5401 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2310,Z7019,Z2310,Z2310⟩,Z3613⟩,⟨⟨Z683,(R Z5009 u14 14),Z683,Z683⟩,⟨Z1750,(R (R Z5541 u29 29) u127 127),Z1750,Z1750⟩,⟨(R Z2634 u52 52),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3827⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R (R Z5199 u22 22) u26 26) u90 90),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1919 u69 69),Z5794,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2888,(R (R Z7608 u44 44) u108 108),Z2888,Z2888⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4254 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,(R (R (R Z5204 u22 22) u26 26) u90 90),Z926,Z926⟩,⟨Z1924,(R Z5801 u127 127),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7636,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4510 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5330 u26 26) u29 29) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z6843 u28 28),Z2072,Z2072⟩,⟨Z3335,(R (R Z7812 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z499,(R (R Z4788 u26 26) u90 90),Z499,Z499⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5406 u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2332,(R (R Z7027 u44 44) u108 108),Z2332,Z2332⟩,Z3633⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5046 u14 14) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1762 u66 66),(R (R Z5558 u29 29) u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u116 Z2645 116),Z7382,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4291 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R (R Z5230 u22 22) u29 29),Z971,Z971⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5831 u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4586 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R (R Z5358 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u121 Z2112 121),Z6904,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,(R (R Z7850 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z541,Z4843,Z541,Z541⟩,⟨Z1591,(R Z5423 u29 29),Z1591,Z1591⟩,⟨Z2411,Z7151,Z2411,Z2411⟩,Z3677⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1796,Z5685,Z1796,Z1796⟩,⟨(R u116 Z2713 116),(R Z7450 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4327,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5282 u22 22),Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R Z5868 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R Z7736 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,(R Z4646 u127 127),Z386,Z386⟩,⟨(R Z1282 u90 90),(R (R Z5374 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,(R (R Z6942 u44 44) u108 108),Z2171,Z2171⟩,Z3443⟩,⟨⟨Z583,(R (R Z4919 u14 14) u84 84),Z583,Z583⟩,⟨(R u1 Z1675 1),Z5475,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,(R (R Z7244 u44 44) u108 108),Z2454,Z2454⟩,Z3738⟩,⟨⟨Z795,(R Z5132 u84 84),Z795,Z795⟩,⟨(R (R Z1842 u44 44) u52 52),Z5723,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7512 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4399 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5308 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2046,(R Z6783 u28 28),Z2046,Z2046⟩,⟨Z3231,(R Z7756 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),Z4711,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z5390 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2233,(R Z6995 u28 28),Z2233,Z2233⟩,Z3515⟩,⟨⟨Z632,(R (R (R Z4947 u14 14) u26 26) u90 90),Z632,Z632⟩,⟨Z1731,(R Z5524 u29 29),Z1731,Z1731⟩,⟨Z2560,Z7298,Z2560,Z2560⟩,Z3787⟩,⟨⟨(R u65 Z845 65),(R Z5170 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5766,Z1897,Z1897⟩,⟨Z2854,(R (R Z7584 u44 44) u108 108),Z2854,Z2854⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4266 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5208 u22 22) u29 29),Z940,Z940⟩,⟨Z1937,(R Z5810 u127 127),Z1937,Z1937⟩,⟨(R u128 Z2912 128),(R Z7649 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4539,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5334 u26 26) u29 29) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R (R Z6852 u44 44) u108 108),Z2078,Z2078⟩,⟨Z3351,(R (R Z7823 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z517,(R (R Z4792 u26 26) u90 90),Z517,Z517⟩,⟨Z1487,(R (R Z5410 u26 26) u90 90),Z1487,Z1487⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7043 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u7 Z710 7),(R (R Z5065 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,(R Z5568 u29 29),Z1767,Z1767⟩,⟨(R u116 Z2649 116),(R (R Z7394 u44 44) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4298 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5234 u22 22) u29 29) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5842 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z7701 u44 44) u108 108),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4602,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5362 u26 26) u90 90) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2121 121),Z6920,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3390⟩,⟨⟨Z546,Z4853,Z546,Z546⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5429 u29 29),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2429,(R (R Z7167 u44 44) u108 108),Z2429,Z2429⟩,Z3696⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1808,(R Z5706 u127 127),Z1808,Z1808⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z7457 u44 44) u108 108),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3885⟩⟩,⟨⟨⟨Z162,Z4347,Z162,Z162⟩,⟨Z1062,(R Z5288 u22 22),Z1062,Z1062⟩,⟨(R u71 Z2019 71),(R Z5872 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z7741 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,(R (R Z5378 u26 26) u90 90),Z1361,Z1361⟩,⟨(R (R Z2187 u110 110) u122 122),Z6968,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3469⟩,⟨⟨Z593,(R (R Z4927 u14 14) u22 22),Z593,Z593⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R Z807 u96 96),(R Z5141 u84 84),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨Z2827,(R Z7526 u28 28),Z2827,Z2827⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),Z4470,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5316 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2054,(R (R Z6802 u44 44) u108 108),Z2054,Z2054⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4727 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1385,(R (R Z5394 u26 26) u90 90),Z1385,Z1385⟩,⟨(R Z2237 u108 108),(R Z7000 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3522⟩,⟨⟨Z644,(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),Z644,Z644⟩,⟨Z1739,(R Z5532 u29 29),Z1739,Z1739⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7338,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R Z859 u113 113),(R (R Z5189 u84 84) u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1902,Z5779,Z1902,Z1902⟩,⟨(R Z2872 u127 127),(R Z7592 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4274 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R Z5218 u22 22),Z956,Z956⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5815 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2923 116),(R (R Z7678 u44 44) u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4555,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5338 u26 26) u29 29) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2082,(R (R Z6870 u44 44) u108 108),Z2082,Z2082⟩,⟨Z3357,(R (R Z7829 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z523,(R (R Z4796 u26 26) u90 90),Z523,Z523⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5414 u26 26) u90 90) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z7078 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3654⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R (R Z5580 u29 29) u127 127),Z1773,Z1773⟩,⟨(R u116 Z2695 116),(R (R Z7419 u44 44) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4305 u26 26) u90 90),Z88,Z88⟩,⟨Z1023,(R Z5251 u22 22),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5846 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z7714 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4614,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R (R Z5366 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422⟩,⟨⟨Z557,Z4869,Z557,Z557⟩,⟨(R u32 Z1614 32),(R Z5453 u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2438,(R Z7192 u28 28),Z2438,Z2438⟩,Z3712⟩,⟨⟨Z758,(R Z5094 u84 84),Z758,Z758⟩,⟨Z1816,Z5713,Z1816,Z1816⟩,⟨(R (R Z2740 u54 54) u61 61),Z7471,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3963⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4359,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1072 u69 69),(R Z5292 u22 22),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2024,(R (R Z6744 u44 44) u108 108),Z2024,Z2024⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7745 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),(R (R Z5382 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2207,Z6977,Z2207,Z2207⟩,Z3491⟩,⟨⟨(R Z597 u108 108),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1712,(R Z5498 u127 127),Z1712,Z1712⟩,⟨(R u128 Z2490 128),(R (R Z7268 u44 44) u108 108),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3762⟩,⟨⟨Z811,(R Z5146 u84 84),Z811,Z811⟩,⟨Z1857,(R Z5749 u127 127),Z1857,Z1857⟩,⟨Z2833,Z7541,Z2833,Z2833⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,Z4482,Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,(R (R Z6825 u44 44) u108 108),Z2059,Z2059⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R Z7778 u44 44) u108 108),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z479,(R Z4749 u14 14),Z479,Z479⟩,⟨Z1390,(R (R Z5398 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2241,(R (R Z7012 u44 44) u108 108),Z2241,Z2241⟩,Z3572⟩,⟨⟨(R Z651 u69 69),(R Z4995 u14 14),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1744,(R Z5537 u29 29),Z1744,Z1744⟩,⟨Z2629,(R Z7353 u28 28),Z2629,Z2629⟩,Z3824⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5196 u22 22) u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1909,Z5790,Z1909,Z1909⟩,⟨(R Z2876 u127 127),(R (R Z7601 u44 44) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4282 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z5225 u22 22) u29 29),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z5820,Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z7689 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4578,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1191 32),(R (R Z5354 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2091 57),(R (R Z6880 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3376,(R (R Z7839 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z532,(R (R Z4825 u29 29) u127 127),Z532,Z532⟩,⟨(R u32 Z1560 32),(R Z5419 u29 29),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2404,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2404,Z2404⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨(R u116 Z2703 116),(R Z7444 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4311 u26 26) u90 90) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5265 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1996 7),(R Z5852 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R (R Z7729 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4627,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R Z5370 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6933,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3428⟩,⟨⟨Z575,Z4886,Z575,Z575⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u127 127),Z7220,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3722⟩,⟨⟨(R u32 Z778 32),(R (R Z5107 u29 29) u84 84),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1822,Z5717,Z1822,Z1822⟩,⟨(R Z2745 u61 61),(R (R Z7485 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4383 u29 29),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1103,(R (R Z5297 u22 22) u127 127),Z1103,Z1103⟩,⟨Z2038,Z6761,Z2038,Z2038⟩,⟨(R u128 (R u116 Z3102 116) 128),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u128 (R u116 Z3102 116) 128),(R u128 (R u116 Z3102 116) 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4691 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5386 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2226,(R Z6982 u28 28),Z2226,Z2226⟩,Z3503⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4943 u14 14) u26 26) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1723,(R Z5507 u127 127),Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R (R Z7287 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨(R u1 Z825 1),(R Z5157 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5754,Z1871,Z1871⟩,⟨Z2843,(R (R Z7561 u44 44) u108 108),Z2843,Z2843⟩,(R (R Z4118 u14 14) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4498,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1145 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2068,(R Z6839 u28 28),Z2068,Z2068⟩,⟨Z3321,(R (R Z7793 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4781 u22 22),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1430,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1430,Z1430⟩,⟨(R (R Z2316 u46 46) u61 61),Z7021,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z689,(R (R Z5011 u14 14) u127 127),Z689,Z689⟩,⟨Z1752,(R Z5549 u29 29),Z1752,Z1752⟩,⟨(R Z2635 u52 52),(R Z7359 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3828⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z5200 u22 22) u26 26) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z1920 u69 69),Z5796,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7614 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4206 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35714 ok35714)
