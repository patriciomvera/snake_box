import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375461) (lf 8781415875692177211418) (lf 90117)) (node (lf 55528894341157) (lf 131948912312344) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 117661435084876) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503999142) (lf 7969669054559328321544) (lf 15503999142) (lf 15503999142))) (node (node (lf 1155085) (lf 1080949679992307723) (lf 972867686445547556) (lf 1155085)) (node (lf 1053944578930204834) (lf 9150548916650155622428) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040845519) (lf 981894676372734024) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 8781532959386884407304) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83418980732527781374738436) (lf 1080976068271767563) (lf 7969903268128231079992) (lf 83418980732527781374738436)) (node (lf 1387139475112755220) (lf 8633895980591412068404) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976631447) (lf 9150621006130030886998) (lf 122609976631447) (lf 122609976631447)) (node (lf 991345) (lf 747674510937079820) (lf 991345) (lf 991345))) (node (node (lf 119859250954395) (lf 900818886352863256) (lf 119859250954395) (lf 119859250954395)) (node (lf 102816283967642) (lf 9371864823832450269238) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832738461) (lf 1103503964429336596) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 8781478922788425629716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3260783) (lf 7453232291282698944544) (lf 1597587)) (node (lf 3691372583) (lf 7822194192156302082076) (lf 3691372583) (lf 3691372583)) (node (lf 58829979639883) (lf 136353669906516) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738633) (lf 720650714149552136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401540) (lf 98965106982964) (lf 828753597881057318) (lf 918828891648401540)) (node (lf 97318390243469) (lf 9371999917527620468764) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 9150666034429723279432) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 6272559594774731063308) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 1144031961552699403) (lf 1071964470836527172) (lf 30238247673875)) (node (lf 93696104730989123407855654) (lf 136351522422836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 1080989262411497568) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 882782497476739084) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 13422362648) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 9150639002936354357302) (lf 5033746499) (lf 5033746499)) (node (lf 139652943790294) (lf 1103512761730449446) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277119) (lf 8191075027137100775446) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 882793494874718240) (lf 10000375941)) (node (lf 3288653833) (lf 102265050841116) (lf 3288653833) (lf 3288653833)) (node (lf 1053962173263995074) (lf 139652607492186) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411765419) (lf 747672309632122888) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 13691314252) (lf 6789194546121779052586) (lf 2214731785)) (node (lf 4228243495) (lf 112161729380396) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 9150639015030982262860) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 675616916899020812) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 1080989262411497483) (lf 18143619768329) (lf 18143619768329)) (node (lf 855785096552431766) (lf 8486466143189543338036) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 136903762026697) (lf 9150666049822886068324) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 675621314945531924) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1053952271081603096) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 9150485882748046737466) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 5460866824533992112136) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 792716004769005590) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1677795333) (lf 119852807421963) (lf 765702103586127908) (lf 1677795333)) (node (lf 10920940896786177097736) (lf 139648446742556) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14832738445) (lf 131957099724906) (lf 14832738445) (lf 14832738445)) (node (lf 15906480301) (lf 7969786148149640167432) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 15704580202) (lf 96764003139632) (lf 10134659219)) (node (lf 3691405331) (lf 9371864818334892130348) (lf 3691405331) (lf 3691405331)) (node (lf 9002984002601856041108) (lf 8855473099850629562452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 7231844329804901122060) (lf 2007277) (lf 2007277))) (node (node (lf 84628054252200188107210772) (lf 1035913683047514136) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136351858475188) (lf 112162400469046) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733439179) (lf 1103464381473275916) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211553) (lf 720657311219318804) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1144030862041055256) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9150611983537613340730) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 6124985639985762959368) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408215) (lf 7231844337501482516506) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 8191210137324945391642) (lf 548875)) (node (lf 99517413499013) (lf 1080989262411497496) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 126457528238156) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 6272586614173472079880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 94567060471852) (lf 6789194543922755797030) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1026906483659112476) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915785) (lf 1035937872303882312) (lf 16174915785) (lf 16174915785)) (node (lf 1080995317913796814) (lf 74773770584072) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117110136283283) (lf 116554675683339) (lf 1071957873766760504) (lf 117110136283283)) (node (lf 101716973625493) (lf 9150422829054728552500) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060287959190) (lf 9372062999808240975958) (lf 122060287959190) (lf 122060287959190)) (node (lf 3195139) (lf 7453250294686092181516) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1035926877187244056) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 963870382258569270) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 69825498701915) (lf 1103478676466827296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 972858889278636052) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3359091) (lf 765699904562872352) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 125358687682646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 6789140484234552836104) (lf 8121098345) (lf 8121098345))) (node (node (lf 385041) (lf 1080962874132037643) (lf 855775195645329446) (lf 385041)) (node (lf 792728653582860428) (lf 98967589650476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 8855401037858544992332) (lf 14430150867) (lf 14430150867)) (node (lf 1666396739890462770) (lf 7231790286609372577804) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517438318590189256710) (lf 1080983764853276683) (lf 1071978764487606342) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 8633977045384704884788) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 1080990361923141728) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 8191264172823892541452) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 14630469656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 116560715481146) (lf 14161633475) (lf 14161633475)) (node (lf 6510338137) (lf 1103489673193881656) (lf 6510338137) (lf 6510338137)) (node (lf 3178821) (lf 6789140491931134230550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 85770966892555) (lf 909815092638990368) (lf 13221666949)) (node (lf 7046750217) (lf 9371783744745506291740) (lf 7046750217) (lf 7046750217)) (node (lf 182524098199620) (lf 16107044960) (lf 182524098199620) (lf 182524098199620)) (node (lf 1071986469458493610) (lf 747672311913824264) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456909) (lf 14227767307) (lf 7453313361573549899818) (lf 11879456909)) (node (lf 7583703087) (lf 11543511084) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237843) (lf 963886874932985940) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800663) (lf 6789095450437302304780) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346057) (lf 1117024657037197323) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 1026919677798645812) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018962530504) (lf 9372063010803357253738) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3424537) (lf 7231817312605183361044) (lf 3424537) (lf 3424537))) (node (node (lf 53328528777241) (lf 963882476215304216) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 9150503897146556252218) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 6051162634893771505672) (lf 15772442787) (lf 15772442787)) (node (lf 3375437) (lf 828744801788035094) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899151881) (lf 126452897726488) (lf 7969786163542802956324) (lf 4899151881)) (node (lf 58827831877675) (lf 9150485866255372320796) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 139654083887216) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 7969822176946659196936) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 16644104312) (lf 7231979461982978293816) (lf 10403111059)) (node (lf 12148170899) (lf 963864884700430380) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 8412697199984778100822) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089087) (lf 720652913172807692) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 1144000075715018776) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 12214599734) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1103478675124649996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 6494001592850987663380) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 1035945568885194776) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 112163608428616) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 666607516339306504) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 6789140494130157486106) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 972862188887408666) (lf 1106053)) (node (lf 810742502000967812) (lf 1117019159478976536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532535098123517960) (lf 139651667968076) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454243913) (lf 6493974564656153624584) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293082253) (lf 1080958476085461003) (lf 8191147093527231856678) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 1144000075715575836) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 131955221430472) (lf 8486529204579442917448) (lf 131955221430472) (lf 131955221430472)) (node (lf 1974385) (lf 972852293282758664) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 1117009264881107028) (lf 972881979022819390) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 116560312827956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 9371972930014716657754) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 6789194529629104635916) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 1144013269854748696) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 139650796044470) (lf 8855419040162426601526) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364418639) (lf 1103483074781839396) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473719) (lf 999880488116797460) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 828750297064472608) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8486313007608072929308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 136353804124246) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 12214255627) (lf 972868784883286054) (lf 1187975)) (node (lf 1062946280693858444) (lf 8633886968994110799916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 1026932871938179148) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 100065692762246) (lf 128649974775819) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015777091735) (lf 9371864822732938641460) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 1144042956669141088) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 1071933684510949388) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 15704342552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734143692867) (lf 125356808634426) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 134702925938750) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 747680006213517334) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 1105944) (lf 6789149506826970382372) (lf 73735)) (node (lf 3825508361) (lf 117658213859356) (lf 3825508361) (lf 3825508361)) (node (lf 13758980293) (lf 128658162139236) (lf 13758980293) (lf 13758980293)) (node (lf 15906726117) (lf 765686708141637640) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187977) (lf 14630838362) (lf 7969903260431649685546) (lf 1187977)) (node (lf 16107577516) (lf 131952938975276) (lf 16107577516) (lf 16107577516)) (node (lf 121510330785941) (lf 8855419056655101018196) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 7453178237092054122508) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 819740897712504856) (lf 48930482233365) (lf 48930482233365)) (node (lf 66524279136281) (lf 8855464075059188760628) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909840411) (lf 1103469878763061256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 6051252713483388846100) (lf 3195163) (lf 3195163))) (node (node (lf 10805805200) (lf 1144026463994478616) (lf 10805805200) (lf 10805805200)) (node (lf 117111478853765) (lf 9150539925943575281722) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 7231754255613330292744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539277) (lf 999881586957139990) (lf 3539277) (lf 3539277)))) (node (node (node (lf 900799099506311300) (lf 810733703893778460) (lf 7969822192339821985828) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 9371864809538799108124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 7969849198544423469064) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 963880280480464968) (lf 7969876246530466807864) (lf 14161240211)) (node (lf 12550824099) (lf 1026915279752134700) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 9371927891819419615318) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 7453223273088327909388) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85232590957989897477251082) (lf 954857684640038936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 131953610063926) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253801626) (lf 1103472078591655956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 1144031961552699416) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 13422559304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616103) (lf 666607518621007880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 6789149501329412243482) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 738678306798600224) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1117024657037197336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 125358553464916) (lf 14564270217) (lf 14564270217)) (node (lf 7047274569) (lf 720650711867850760) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552835717) (lf 12080021515) (lf 828753595599355942) (lf 112711552835717)) (node (lf 130304007577771) (lf 9371972895929856196636) (lf 130304007577771) (lf 130304007577771)) (node (lf 131955221397648) (lf 9150620998433449492552) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175177905) (lf 5682263784414951669772) (lf 16175177905) (lf 16175177905))) (node (node (lf 954862087049461892) (lf 1035945571099918422) (lf 107759119417412) (lf 954862087049461892)) (node (lf 34638441930775) (lf 125356405981236) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 9150666044325327929434) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7453313345080875483148) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 12482723864) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1116992771199860790) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 1103512761596231716) (lf 140202699612375) (lf 140202699612375)) (node (lf 3473723) (lf 6493974572352735019030) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 7969849211738563002400) (lf 9463472261)) (node (lf 3825524773) (lf 9371756723147742019612) (lf 3825524773) (lf 3825524773)) (node (lf 129207314768067) (lf 126458467762266) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 6494001586253917896712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 102263641866298) (lf 972868785957175334) (lf 1187857)) (node (lf 7449485359) (lf 9371765739143089799212) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 9150611993433217990732) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 5903633720499123699724) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 139647037456480) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8634031088580233429044) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048106303450790821912) (lf 8855473108646722584676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195157) (lf 6789077440436839301140) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 954873077803057176) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 136351925076026) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 16442523718) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 747680008495218710) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 112155286503435) (lf 747687705076613156) (lf 1122439)) (node (lf 7046897713) (lf 126454307012636) (lf 7046897713) (lf 7046897713)) (node (lf 121509793849541) (lf 128658296356966) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 7010555456314998652936) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 786443) (lf 7969822198936891752496) (lf 1204243)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1117009263874277460) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543862660726840) (lf 8781343810401557757964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31338296188937) (lf 954848888546885656) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120639513) (lf 9371999930721760002100) (lf 8120639513) (lf 8120639513)) (node (lf 1558295504352788506) (lf 1103489669972656136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 7231844334202947633172) (lf 3440925) (lf 3440925))) (node (node (lf 1319056) (lf 1035944469373550616) (lf 1319056) (lf 1319056)) (node (lf 125907840311429) (lf 9150566947541339553850) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603336999258325028) (lf 630578721601978376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 999881587628425238) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106507) (lf 954848891969896476) (lf 882795693897973796) (lf 106507)) (node (lf 129205167022243) (lf 8855392004271011168284) (lf 129205167022243) (lf 129205167022243)) (node (lf 1827023) (lf 8043744296414825070664) (lf 1827023) (lf 1827023)) (node (lf 140203907735783) (lf 7453367386077380771848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190542357) (lf 1080973869248479243) (lf 972878680487936056) (lf 46731190542357)) (node (lf 1387139475112869924) (lf 9371972904725949218860) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511405016791359471638) (lf 1117010363385905238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203706269886) (lf 6494001588452941152268) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120409073885339) (lf 1035922479140667416) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 7822338321638029361206) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 1103486372243030036) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 7010591491709087449108) (lf 3440941) (lf 3440941))) (node (node (lf 3557138469) (lf 1144034160575987736) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 6493929528659879837704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375457) (lf 6789167515727921758234) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 7453277323980437848090) (lf 548869)) (node (lf 99517413499043) (lf 136347495694360) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 119860458373196) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973802150) (lf 8191029983444245594120) (lf 15973802150) (lf 15973802150))) (node (node (lf 42333143965709) (lf 810742494416699403) (lf 999889284209819684) (lf 42333143965709)) (node (lf 128655344099490) (lf 9371909845535072895004) (lf 128655344099490) (lf 128655344099490)) (node (lf 13893214409) (lf 8855419050058031251528) (lf 13893214409) (lf 13893214409)) (node (lf 140203773485263) (lf 909801896486158344) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980840616371656237074) (lf 1144026463994478603) (lf 909828286778523704) (lf 83418980840616371656237074)) (node (lf 101716973740197) (lf 9150404814656219037748) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060287959250) (lf 9150639020528540401750) (lf 122060287959250) (lf 122060287959250)) (node (lf 991329) (lf 6789167508031340363788) (lf 991329) (lf 991329))) (node (node (lf 981886983818403986) (lf 963869282075574296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855786745484361882) (lf 8412670160794827784246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 995415378645057692) (lf 1103489670912180246) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3391797) (lf 7969849205141493235732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3285391) (lf 8191102054232423186464) (lf 1597603)) (node (lf 6912598055) (lf 774704904257503260) (lf 6912598055) (lf 6912598055)) (node (lf 58829979607107) (lf 139652204838996) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121032805) (lf 6125057697579801018376) (lf 8121032805) (lf 8121032805))) (node (node (lf 918828892453732493) (lf 98962489376779) (lf 8781478932684030279718) (lf 918828892453732493)) (node (lf 130304007577765) (lf 9150666010240467468316) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 9372062992111659581512) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 6493920523659648335884) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 119855827910746) (lf 111057654333510) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 1117018059967332448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 909804095509413900) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 13690830872) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 9150666024534118629430) (lf 13624713411) (lf 13624713411)) (node (lf 139652943790286) (lf 134701583761450) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309887) (lf 720658410730946582) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 909815090625691680) (lf 11074117765)) (node (lf 7046832167) (lf 7379535384781250838556) (lf 7046832167) (lf 7046832167)) (node (lf 1053962173398212802) (lf 15301640288) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 129207851638955) (lf 7453232278088559411208) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 13690830859) (lf 792726997603581994) (lf 3288604689)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 9371999943915899535436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479))) (node (node (lf 31338296188951) (lf 1117019160485757030) (lf 31338296188951) (lf 31338296188951)) (node (lf 855784546461073558) (lf 8634040095779488186420) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117012018962530504) (lf 9150639029324633423974) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 6051225691885624573972) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1080973869248479256) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 7822338323837052616762) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 5534653800828964536328) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 8781442895090918227990) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899020805) (lf 9060483096) (lf 6789194542823244169252) (lf 4899020805)) (node (lf 10920940896786848202760) (lf 7822320292945868685340) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 15906480269) (lf 136355146301546) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 8191147077034557440008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 15704342539) (lf 909823888732012592) (lf 10403094675)) (node (lf 12282405043) (lf 954857685445673004) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 720652910891106316) (lf 2007261) (lf 2007261))) (node (node (lf 84628054252196339615170568) (lf 1053928081825431576) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136351858475188) (lf 116560447045686) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733373595) (lf 1103469879031496716) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 6125057704176870785044) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 981902372551442456) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 9150620990736868098106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260036) (lf 6493920521460625080328) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424599) (lf 720660607472500762) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 882790194058133530) (lf 548883)) (node (lf 125906229502117) (lf 1117018059967332376) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 128656551526476) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 693629116385280008) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 94564442800139) (lf 792724798580326438) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1035913683048071196) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963857) (lf 1053952271081799752) (lf 13758963857) (lf 13758963857)) (node (lf 1144046262788374734) (lf 1071931485487415304) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 99516339626117) (lf 1035944471588290644) (lf 882809985267433534) (lf 99516339626117)) (node (lf 1098979476296319140) (lf 9371783757939645825076) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122060220809366) (lf 1117012562409160794) (lf 122060220809366) (lf 122060220809366)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1053941275965161496) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 8486466144289054965814) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 1103483074513403936) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 81370840350740) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 792721502327144480) (lf 1409359877)) (node (lf 127005875298467) (lf 7379508363183486566428) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 126458199326806) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161865) (lf 7010501413119470108680) (lf 7584161865) (lf 7584161865))) (node (node (lf 647185) (lf 1116991672695062580) (lf 882796791127900198) (lf 647185)) (node (lf 1062946280693907620) (lf 7822230229749414133804) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 9150548943038434689100) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 666609715362562060) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279848181766) (lf 1144034160575987723) (lf 130849266532422) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 9150485879449511854132) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 1117019159478976608) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 909804097522712588) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084564) (lf 786456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 117660227125306) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 134702523007032) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 738672809240461334) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 85770966892568) (lf 972865487422292000) (lf 13221798021)) (node (lf 3825606693) (lf 109961632350236) (lf 3825606693) (lf 3825606693)) (node (lf 182524098199564) (lf 16643981408) (lf 182524098199564) (lf 182524098199564)) (node (lf 1062978719843958954) (lf 8781397851398063046664) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187981) (lf 14362001415) (lf 828755796904312874) (lf 1187981)) (node (lf 7583703085) (lf 125355869110316) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 8855401042256591503444) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 7010456379322219577356) (lf 8523800631) (lf 8523800631))) (node (node (lf 48932092846103) (lf 1144046255204073483) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524279136309) (lf 1053941275965521972) (lf 66524279136309) (lf 66524279136309)) (node (lf 136354006221000) (lf 1103458883646619656) (lf 136354006221000) (lf 136354006221000)) (node (lf 3490073) (lf 693635711173345300) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777233) (lf 112156629106712) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747322053) (lf 7896161328929044070458) (lf 117111747322053) (lf 117111747322053)) (node (lf 8634112179769926238370) (lf 6124949611188743929864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440973) (lf 8191210135125922136086) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760533807327459983364) (lf 128649974185995) (lf 8191147092427720228900) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 9371846795140289593372) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 139654620758136) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 828737105206640648) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 16643981323) (lf 855785088968278072) (lf 12013723795)) (node (lf 12550856883) (lf 8855401020266358947884) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 8634058128869695373398) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735103) (lf 6125057699778824273932) (lf 8523735103) (lf 8523735103))) (node (node (lf 50031738724379) (lf 810742494416699416) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 1103486371706159116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408169) (lf 6789149498030877360148) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 1053959967663112216) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 116561655005256) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 7453151213295266594824) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 7453223280784909303834) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 6125057710773940551712) (lf 1204357)) (node (lf 1026919682631049378) (lf 1144040757645852696) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564270277) (lf 117661971955796) (lf 14564270277) (lf 14564270277)) (node (lf 7584161895) (lf 6789122469836043321352) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479126669) (lf 1116987273641295879) (lf 792724800862027814) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 8634103132980131954716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263389507728) (lf 8855464086054305038408) (lf 113263389507728) (lf 113263389507728)) (node (lf 16175194349) (lf 999873891047030792) (lf 16175194349) (lf 16175194349))) (node (node (lf 810733704834072708) (lf 1144030862041055243) (lf 104460584534078) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 117659824472116) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882133) (lf 8634112174264247173210) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 792710504929165324) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 12214255640) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17047216314) (lf 9150566945342316298294) (lf 17047216314) (lf 17047216314)) (node (lf 105784551419033653416149022) (lf 134701180829732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 1071938082557460500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3539315) (lf 7453313356075991760928) (lf 4630618117)) (node (lf 126456052375686) (lf 8633886960198017777692) (lf 126456052375686) (lf 126456052375686)) (node (lf 129207314784459) (lf 139652339056726) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098570) (lf 8191093033839028895752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 12483354682) (lf 999890383050162214) (lf 1695889)) (node (lf 3288719403) (lf 8855247897879028072492) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 1053954470105055308) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 666609717644263436) (lf 1859763) (lf 1859763))) (node (node (lf 117657878806662) (lf 131948912312331) (lf 117657878806662) (lf 117657878806662)) (node (lf 101717107859607) (lf 954862083492184116) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 1117024657037197408) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 5903633724897170210836) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 16107044888) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 126456320278586) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 134703328313412) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 196619) (lf 7453232293481722200100) (lf 188423)) (node (lf 7046897701) (lf 119857237147676) (lf 7046897701) (lf 7046897701)) (node (lf 14832738507) (lf 131956697071716) (lf 14832738507) (lf 14832738507)) (node (lf 15906726093) (lf 7453250292487068925960) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 14630469643) (lf 909820590197129258) (lf 11879587985)) (node (lf 131953275011216) (lf 136350985551916) (lf 131953275011216) (lf 131953275011216)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 10469212184) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 9150611980239078457396) (lf 3825639449) (lf 3825639449)) (node (lf 1558297154224275530) (lf 1103473177297993736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 6125039689778361270292) (lf 3244315) (lf 3244315))) (node (node (lf 10805805200) (lf 963886874261880856) (lf 10805805200) (lf 10805805200)) (node (lf 125907571875973) (lf 9371900854828492554298) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603338648727339076) (lf 630578719320277000) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375445) (lf 82470351978518) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960357789828) (lf 819740903148535836) (lf 828752498369429540) (lf 109960357789828)) (node (lf 102815948431523) (lf 8412670146501176623132) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 7896161336625625464904) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 8191210127429340741640) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7748434236364146507923) (lf 109960223260744) (lf 8191237175415384080440) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1116987273641721900) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1026938369496318038) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114710238) (lf 738667311682322444) (lf 17114710238) (lf 17114710238))) (node (node (lf 85232590957989897410068490) (lf 963864884028997656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 136351656640566) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 1103473178103300116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 765693307493105684) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 119853210615832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 125357748158536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 5903633718300100444168) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 7453232287984164061210) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 6494001599448057430048) (lf 1335431)) (node (lf 1026919682631049348) (lf 1144050653250650136) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118760746287240) (lf 126458065109076) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642341) (lf 7453205256490795139080) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552966797) (lf 918833285130780683) (lf 7453313359374526644262) (lf 112711552966797)) (node (lf 95119232770189) (lf 9150620974244193681436) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955087179920) (lf 8855491107652069310536) (lf 131955087179920) (lf 131955087179920)) (node (lf 132507124990128) (lf 5903624713299868942348) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7822230220957683957892) (lf 1053959967663112203) (lf 909834883848290372) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 126455917625396) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 9372063002007264231514) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 7969822179145682452492) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 963872580610506776) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 1144014369366736950) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 1103483074916057126) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506491) (lf 6789122477532624715798) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 8191210140623480274976) (lf 10000343173)) (node (lf 2617548809) (lf 100066027552796) (lf 2617548809) (lf 2617548809)) (node (lf 981897982156300482) (lf 128657491050586) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407546245291) (lf 6789149491433807593480) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1140957193) (lf 1080966172666970123) (lf 999890383721447462) (lf 1140957193)) (node (lf 3154468903) (lf 102266124582956) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 9371972922318135263308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 6124994649384040972300) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 139646433230859) (lf 13745439023113) (lf 13745439023113)) (node (lf 855785096552530086) (lf 8855392017465150701620) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 119311441764553) (lf 9150621013826612281444) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227925) (lf 675621312663830548) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 963880277192015896) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692805) (lf 139650460008506) (lf 46734143692805) (lf 46734143692805)) (node (lf 15772459235) (lf 134706147213382) (lf 15772459235) (lf 15772459235)) (node (lf 3408201) (lf 7453250300183650320406) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 8781397866791225835556) (lf 1237127)) (node (lf 7046832137) (lf 128653330300956) (lf 7046832137) (lf 7046832137)) (node (lf 14832738501) (lf 131956831289446) (lf 14832738501) (lf 14832738501)) (node (lf 16175177901) (lf 7231916385199915925512) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 15301927012) (lf 828759095439196208) (lf 1543675923)) (node (lf 3691421747) (lf 918828888426643500) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1144030862041153620) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712106200) (lf 6051252709085342334988) (lf 16712106200) (lf 16712106200))) (node (node (lf 48930482233353) (lf 963856087935844376) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297269) (lf 9150666023434607001652) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350227) (lf 1103500665089097736) (lf 122610379350227) (lf 122610379350227)) (node (lf 3473693) (lf 720657308937617428) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 1053958868151468056) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1116994970223116346) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727093284) (lf 5534689829625983565832) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490133) (lf 6051252716781923729434) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 981870489734168604) (lf 90166933372964) (lf 221195)) (node (lf 102266125508770) (lf 9150539909450900865052) (lf 102266125508770) (lf 102266125508770)) (node (lf 1958095) (lf 963880277863219272) (lf 1958095) (lf 1958095)) (node (lf 132507192058063) (lf 7969876220142187741192) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801155093) (lf 112159246516300) (lf 999900278654812216) (lf 46732801155093)) (node (lf 1387139475112869908) (lf 9150638997438796218412) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110882003) (lf 1144031961552781398) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040505) (lf 6789149493632830849036) (lf 1040505) (lf 1040505))) (node (node (lf 120409073868947) (lf 1080958476085461016) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 918834385984782390) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853149) (lf 1103489670777962516) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 7969822183543728963604) (lf 3457325) (lf 3457325))) (node (node (lf 6778363941) (lf 125351037239320) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 6789077433839769534472) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 765696603746287642) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155659) (lf 3424613) (lf 792718203792261146) (lf 155659)) (node (lf 125905692565667) (lf 139646433230872) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 13690994764) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857387704486) (lf 675614717875765256) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 42333143932933) (lf 11543085067) (lf 1071946878650482724) (lf 42333143932933)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 16174932173) (lf 9150566955237920948296) (lf 16174932173) (lf 16174932173)) (node (lf 140203773452495) (lf 972852292208869384) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516339626131) (lf 963886877550231636) (lf 972878681561825336) (lf 99516339626131)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917878962176150) (lf 9371999949413457674326) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 925793) (lf 7010528436916257636364) (lf 925793) (lf 925793))) (node (node (lf 119859250946194) (lf 98962489376792) (lf 119859250946194) (lf 119859250946194)) (node (lf 1564735) (lf 8855392018564662329398) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 134700241305622) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 8191210134026410508308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 747685506053357600) (lf 873787397950718084)) (node (lf 6912663591) (lf 9150359765465805717532) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 119861129461846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258185) (lf 6272631650169745866760) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828892453707908) (lf 1026919677798285323) (lf 855775193363628070) (lf 918828892453707908)) (node (lf 130304007577741) (lf 9372026939125384740892) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586627) (lf 9150539935839179931724) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 6789068428839538032652) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 119853210615819) (lf 118754235842630) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 7822320306140008218676) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 1144039658134208608) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 76972793839628) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 14227767320) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 109963645616186) (lf 14161584323) (lf 14161584323)) (node (lf 139652943757518) (lf 1103483075587145776) (lf 139652943757518) (lf 139652943757518)) (node (lf 3350935) (lf 6125057705276382412822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 972865486348402720) (lf 13221601413)) (node (lf 3825524745) (lf 7527109337371195686940) (lf 3825524745) (lf 3825524745)) (node (lf 1679437) (lf 15435874400) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690250) (lf 7969741112153366380552) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 14227767303) (lf 7453277332776530870314) (lf 9731940489)) (node (lf 7449600047) (lf 117659287601196) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 9150666036628746534988) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 1080992560946429963) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515577) (lf 9150548929844295155764) (lf 1515577) (lf 1515577)) (node (lf 119311374647496) (lf 9371999958209550696550) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326231) (lf 6125012668180596998164) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 1117002666804314136) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 7896125300132025040954) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 7969822184643240591382) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1677860873) (lf 6442647563) (lf 792723699068698660) (lf 1677860873)) (node (lf 10920940896786848186376) (lf 8633977032190565351452) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 121509793800333) (lf 139653681234026) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 792708308187611144) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 16107233392) (lf 972874283515314224) (lf 12013707411)) (node (lf 12550840499) (lf 8855392013067104190508) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 9150666041026793046100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 7453205258689818394636) (lf 1941725) (lf 1941725))) (node (node (lf 84628054252200188107210760) (lf 1080949679992307736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16644513974) (lf 117659958689846) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066955) (lf 1103472078054785036) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 6789140490831622602772) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 117654187327512) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9150639005135377612858) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 6789068426640514777096) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490135) (lf 7969714100451206758426) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 909811792090808346) (lf 548899)) (node (lf 125905692565637) (lf 1144039658134208536) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123534404) (lf 131955086458956) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274597) (lf 6051252706886319079432) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017446539126980612) (lf 1026915279751708683) (lf 7453277330577507614758) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1053928081825988636) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174915729) (lf 1117002666804510792) (lf 16174915729) (lf 16174915729)) (node (lf 1144046262788341966) (lf 7969903241739952013320) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117108525670533) (lf 1053958868151468043) (lf 7969876249829001691198) (lf 117108525670533)) (node (lf 1098979476296319124) (lf 109963242962996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1144034160576036954) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 765688909446594572) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1080962874132037656) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866551) (lf 8855401025763917086774) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 134700912672800) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 909808495569223700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 7010591498306157215776) (lf 4630585349)) (node (lf 100066766635142) (lf 810733701276532764) (lf 100066766635142) (lf 100066766635142)) (node (lf 129206509478091) (lf 128657222615126) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032777) (lf 738665110377365512) (lf 8121032777) (lf 8121032777))) (node (node (lf 253963) (lf 1144013270459334708) (lf 7453367402570055188518) (lf 253963)) (node (lf 1062946280693907596) (lf 8043591158634331406380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 9371909871923351961676) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279781031942) (lf 125351037239307) (lf 999917871512141912) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 8633995059783214399540) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 1144040757645852768) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 8781559983183671934988) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 15301640216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1017928978064244931) (lf 119859250413626) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6510338081) (lf 1103500668310323256) (lf 6510338081) (lf 6510338081)) (node (lf 3342661) (lf 6494001593950499291158) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7231862348606289805445) (lf 100064618266648) (lf 999887085186564128) (lf 7231862348606289805445)) (node (lf 3288637449) (lf 112160655638556) (lf 3288637449) (lf 3288637449)) (node (lf 1495237412451287052) (lf 17046683744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 6494019600652427411464) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715081) (lf 14362402902) (lf 882798992432857130) (lf 10805715081)) (node (lf 132503030833297) (lf 126455380754476) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 9150548947436481200212) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 7231817308207136849932) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 1144050653854679160) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825655833) (lf 1116991671688233012) (lf 3825655833) (lf 3825655833)) (node (lf 136354006204616) (lf 1103463281693196296) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522841) (lf 7969687075554907602964) (lf 3522841) (lf 3522841))) (node (node (lf 10625473221738958618640) (lf 1080976068271767576) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840344261) (lf 8043735281518988918842) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 882787995034877974) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79174032212100) (lf 136348502523928) (lf 792723701350400036) (lf 79174032212100)) (node (lf 58827831861283) (lf 918820092333621276) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 918844281589432392) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 7231979435594699227144) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 17046757502) (lf 8191210153817619808312) (lf 14161207443)) (node (lf 12282388643) (lf 8634058105779951190060) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 8855419057754612645974) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523604031) (lf 6272631652368769122316) (lf 8523604031) (lf 8523604031))) (node (node (lf 85231410240267290920763402) (lf 819749693805658136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 126456051843126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867210) (lf 134699570216972) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457321) (lf 7969741118750436147220) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 1080981565829988376) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 117661166649416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 7969660047360073564168) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 738675008263716890) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 6493992592248802672672) (lf 1335429)) (node (lf 1026915284114751620) (lf 1117021358502264856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 119860995244116) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 7010483398720960593928) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 837768495797583924) (lf 7010591501604692099110) (lf 112711552868493)) (node (lf 97318390292645) (lf 8855464061865049227292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080977173958426768) (lf 9150611991234194735176) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 132507192107185) (lf 1071931485487693832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954848892909928580) (lf 117656804655190) (lf 999903577860980798) (lf 954848892909928580)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 9150621008329054142554) (lf 48934106603545) (lf 48934106603545)) (node (lf 3383707) (lf 7453277316283856453644) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 918834384642424856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17047216310) (lf 1026920777310273590) (lf 17047216310) (lf 17047216310)) (node (lf 105785658228184424664121374) (lf 1103500666968145956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 6051252714582900473878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7969822190140798730272) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8855247889082935050268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 14630518874) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098538) (lf 738665112659066888) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 12482723851) (lf 91266445000742) (lf 1695879)) (node (lf 3288719399) (lf 9150395803058917769260) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 1117004865827766348) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691))) (node (node (lf 963870385950048390) (lf 136348502524000) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841255) (lf 8412670159695316156468) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 1144046255204073568) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 6124994653782087483412) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 16643981336) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 128655343566906) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1103500669115629636) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 109960223064088) (lf 7969741127546529169444) (lf 319495)) (node (lf 7046733833) (lf 10469769244) (lf 7046733833) (lf 7046733833)) (node (lf 15906480331) (lf 136354743648356) (lf 15906480331) (lf 15906480331)) (node (lf 15906726061) (lf 765686710423339016) (lf 15906726061) (lf 15906726061))) (node (node (lf 1319057) (lf 786439) (lf 7231952435987167510576) (lf 1319057)) (node (lf 131953275011216) (lf 139649520484396) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510599237829) (lf 1026937269984690260) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121032793) (lf 8191048000041778364428) (lf 8121032793) (lf 8121032793))) (node (node (lf 48929945329673) (lf 900805692213133336) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639541) (lf 8634112153373526245428) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275482) (lf 1103483072902791176) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 6493974571253223391252) (lf 3277083) (lf 3277083))) (node (node (lf 1319068) (lf 116554675683352) (lf 1319068) (lf 1319068)) (node (lf 125908377247941) (lf 963872581281824826) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727339044) (lf 7453115184498247565320) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391829) (lf 1071939182068809750) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960827576454) (lf 10470088732) (lf 855774096133701668) (lf 109960827576454)) (node (lf 129204227498147) (lf 8486457122796149047324) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 954873078608461896) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 855758702970912776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 109957605818379) (lf 882806689014251576) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8855464070661142249516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 1053959967663194198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114710206) (lf 8781388846397831544844) (lf 17114710206) (lf 17114710206))) (node (node (lf 102814874558611) (lf 94564442800152) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 139650191573046) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 1103478675661520916) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309867) (lf 7969786154746709934100) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 1080983764853276696) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 126457259802696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 6051207670890045292552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 747682207518474266) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597575) (lf 3506539) (lf 6789149504627947126816) (lf 1597575)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 128657088397396) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 7969714090555602108424) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774704907479523460) (lf 954862086109429812) (lf 7969822193439333613606) (lf 774704907479523460)) (node (lf 130303739125925) (lf 9371981903129110954012) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 9150639012831959007304) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 6051198665889813790732) (lf 974947) (lf 974947))) (node (node (lf 954862087519248516) (lf 1117010364392734806) (lf 972885278631592004) (lf 954862087519248516)) (node (lf 34638307581975) (lf 128654940913716) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1035953265466703968) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 828739304229896204) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 102261024309272) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 9150611981338590085174) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 134701315047462) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522875) (lf 7231844335302459260950) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 882793492593016864) (lf 11074084997)) (node (lf 7046750245) (lf 819740900531290140) (lf 7046750245) (lf 7046750245)) (node (lf 1053955576194228418) (lf 131956025983066) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411962059) (lf 7010510420318724866056) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 13422878792) (lf 8781650069469870669862) (lf 2214731789)) (node (lf 4228243499) (lf 9150422824656682041388) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 8855473095452583051340) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 6272568601973985820684) (lf 2007253) (lf 2007253))) (node (node (lf 31337759301653) (lf 1035953267681312868) (lf 31337759301653) (lf 31337759301653)) (node (lf 855785096552530070) (lf 9150539922645040398388) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 136903762043093) (lf 9150639028225121796196) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 7969669061156398088212) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 981894675969933336) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 7822320309438543102010) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 134705073422430) (lf 15369789635) (lf 15369789635)) (node (lf 3424585) (lf 765694407004733462) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 765702101304426532) (lf 1368199)) (node (lf 7046897673) (lf 131951865233436) (lf 7046897673) (lf 7046897673)) (node (lf 15906480325) (lf 136354877866086) (lf 15906480325) (lf 15906480325)) (node (lf 15906676941) (lf 792708305905909768) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 15436144742) (lf 855780693203468336) (lf 1812111379)) (node (lf 3959857203) (lf 8855355984270085161004) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 8634103163766457532500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712106168) (lf 6125039685380314759180) (lf 16712106168) (lf 16712106168))) (node (node (lf 48932092911641) (lf 85768349646872) (lf 48932092911641) (lf 48932092911641)) (node (lf 12416630964) (lf 9150422830154240180278) (lf 12416630964) (lf 12416630964)) (node (lf 122610379350219) (lf 134699302060040) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 7969714097152671875092) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 1080980466318344216) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 1144016568389992506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 5682263782215928414216) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539285) (lf 6125039693076896153626) (lf 3539285) (lf 3539285)))) (node (node (node (lf 352267) (lf 1026906486007955484) (lf 8191264186018032074788) (lf 352267)) (node (lf 128654404575394) (lf 8043744272225569259548) (lf 128654404575394) (lf 128654404575394)) (node (lf 14966972619) (lf 9150548940839411433544) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735759) (lf 8191237149027105013768) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 1026932871938015243) (lf 101162049650744) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 9372062976718496792620) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040497) (lf 747674508655378444) (lf 1040497) (lf 1040497))) (node (node (lf 102265051635858) (lf 1116987273641295896) (lf 102265051635858) (lf 102265051635858)) (node (lf 104466155454618) (lf 8412634131997808754742) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832804045) (lf 134700107087892) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 8191183112428646236180) (lf 3506477) (lf 3506477))) (node (node (lf 6778429477) (lf 126450683084824) (lf 6778429477) (lf 6778429477)) (node (lf 40136939708425) (lf 139651399532616) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973802210) (lf 7231799291609604079624) (lf 15973802210) (lf 15973802210)) (node (lf 3440993) (lf 7453250302382673575962) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286731) (lf 3457381) (lf 828747000811290650) (lf 286731)) (node (lf 125906229436579) (lf 1053967664244621336) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 125358016593996) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243941) (lf 5903651732698609958920) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 918828887084204043) (lf 6789167522324991524902) (lf 42334217805837)) (node (lf 26941055131685) (lf 9371927859933582409756) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174932169) (lf 9371927884122838220872) (lf 16174932169) (lf 16174932169)) (node (lf 1144046262788374758) (lf 999873890375745544) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108525670547) (lf 981901276059746388) (lf 999900279326097464) (lf 117108525670547)) (node (lf 99517816152213) (lf 8855274923874838855732) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761685926038) (lf 9150666042126304673878) (lf 118761685926038) (lf 118761685926038)) (node (lf 3162371) (lf 765688907164893196) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1026919677798285336) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1103472079396962336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473717) (lf 7969876226739257507860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3482023) (lf 7453250305681208459296) (lf 1089541)) (node (lf 30239724199971) (lf 9371720694350722990108) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291179273090748661770) (lf 14362083414) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 6493992579054663139336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139275) (lf 1053941275965161483) (lf 8191210143922015158310) (lf 139275)) (node (lf 130303739076749) (lf 9372062967922403770396) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 963882476886474828) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7010429357724455305228) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 1053962166686400523) (lf 122052770775110) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 900818887963639860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 1053968763756265568) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 7969903243938975268876) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 14362001432) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 112162668904506) (lf 15235326147) (lf 15235326147)) (node (lf 1144036915530088654) (lf 134701986414640) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 9059893259) (lf 87967910117408) (lf 11074183301)) (node (lf 7046897703) (lf 8855274910680699322396) (lf 7046897703) (lf 7046897703)) (node (lf 42336231399437) (lf 15704342624) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690218) (lf 8191102041038283653128) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715085) (lf 14228185172) (lf 792726999885283370) (lf 10805715085)) (node (lf 1450033) (lf 119858310889516) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 9372062994310682837068) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800679) (lf 6272586616372495335436) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759301641) (lf 1117021358502264843) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 9150566944242804670516) (lf 3825655861) (lf 3825655861)) (node (lf 136354006221012) (lf 9150666050922397696102) (lf 136354006221012) (lf 136354006221012)) (node (lf 3408153) (lf 6789095454835348815892) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 1144024264971190296) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 8855355991966666555450) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 5903588682303826657288) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 8191183113528157863958) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899086345) (lf 125353386082328) (lf 7453277329477995986980) (lf 4899086345)) (node (lf 1400875) (lf 8855337961075482624028) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 136355548954736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 828737102924939272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 16107044875) (lf 999895881279586352) (lf 14161191059)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 981902372954128470) (lf 1761367) (lf 1761367)) (node (lf 16376496348) (lf 7969714092754625363980) (lf 16376496348) (lf 16376496348))) (node (node (lf 84628054252200188107194376) (lf 1116978477548142616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16644513972) (lf 119858981978166) (lf 16644513972) (lf 16644513972)) (node (lf 122610245066907) (lf 1103473177566429196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 738671709728833556) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 1026938369496236056) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 9150666026733141884986) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099004218327990436) (lf 7231790284410349322248) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178841) (lf 720660609754202138) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 909811794104107034) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1053968763756265496) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098123534344) (lf 136353133035596) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642343) (lf 6125039683181291503624) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95117487743109) (lf 1053936877918584843) (lf 7969786164642314584102) (lf 95117487743109)) (node (lf 1351106279510458404) (lf 1116978477548699676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174882961) (lf 1144024264971386952) (lf 16174882961) (lf 16174882961)) (node (lf 1144045712696983758) (lf 909801898499457032) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136348821) (lf 1080980466318344203) (lf 882809987549134910) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 112162266251316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 9150612001129799385178) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 8781415867995595816972) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 1116991671687872536) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819316918) (lf 9150548930943806783542) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451415) (lf 1103473179177041956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 972858890352525332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 7231952427191074488352) (lf 1409392645)) (node (lf 126455045701766) (lf 8412526031313100505116) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221763) (lf 131955757547606) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 7453223270889304653832) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 882796793409601574) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 810742497369554988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 9371927886321861476428) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 7969660049559096819724) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 128651921014880) (lf 1071978764487688286) (lf 118209782145171)) (node (lf 105015777091751) (lf 9150503893848021368884) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1117021358502264928) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 999876090070286348) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 15435874328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 12483035194) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 134702523285560) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 6789149499130388987926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 102263641554968) (lf 6494001601647080685604) (lf 1105927)) (node (lf 7046832165) (lf 116558702215196) (lf 7046832165) (lf 7046832165)) (node (lf 182524098150412) (lf 126459138850916) (lf 182524098150412) (lf 182524098150412)) (node (lf 16175177963) (lf 7231889363602151653384) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 14362001419) (lf 93465468256298) (lf 11879456905)) (node (lf 11879678096) (lf 128654404042796) (lf 11879678096) (lf 11879678096)) (node (lf 121510330785989) (lf 9371909876321398472788) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 693631313126834188) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338296188949) (lf 774704900767711256) (lf 31338296188949) (lf 31338296188949)) (node (lf 8120639543) (lf 8634103146174271488052) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 1103464381204840456) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 693635713455046676) (lf 3162395) (lf 3162395))) (node (node (lf 87046200935750735069642768) (lf 1117004865827602456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377215173) (lf 8855392020763685584954) (lf 125908377215173) (lf 125908377215173)) (node (lf 55531981545509) (lf 6493884492663606050824) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490125) (lf 882787997316579350) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900799099506311300) (lf 139647037456408) (lf 828752496087728164) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 9150503880653881835548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8633995070778330677320) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 855758700689211400) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013756563) (lf 17046683659) (lf 855785091249979448) (lf 12013756563)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 9150566962934502342742) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 738667309400621068) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 11543085080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 128655075131446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867162) (lf 134699570495500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522857) (lf 747678908983590932) (lf 3522857) (lf 3522857))) (node (node (lf 12013887651) (lf 1117010363385823256) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 119860189937736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 8191020976244990836744) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 6272640667264605274138) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 6789140497428692369440) (lf 1597573)) (node (lf 1026919682161262724) (lf 1144042956669141016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502109321) (lf 14227865684) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121032807) (lf 7231844327605877866504) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293049477) (lf 12080701492) (lf 7231952430489609371686) (lf 95118293049477)) (node (lf 97318390292621) (lf 9150611967044938924060) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955221430416) (lf 8855473093253559795784) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194289) (lf 5534689831825006821388) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087519248530) (lf 1026938371845161046) (lf 972885277557702724) (lf 954862087519248530)) (node (lf 34638441930791) (lf 12080382004) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 9371999951612480929882) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 792710507210866700) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 1080963973643681816) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650796044470) (lf 1080963973644025910) (lf 139650796044470) (lf 139650796044470)) (node (lf 122610245099727) (lf 134701181108260) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391803) (lf 6125039690877872898070) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 828750299346173984) (lf 4630683653)) (node (lf 3288653861) (lf 9150395794262824747036) (lf 3288653861) (lf 3288653861)) (node (lf 129207314800843) (lf 125358956118106) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545428901930) (lf 8781388844198808289288) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 13825605766) (lf 954865384644313146) (lf 909818391173873702) (lf 13825605766)) (node (lf 4228259887) (lf 819749696624312364) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1144026463994642508) (lf 14698569923) (lf 14698569923)) (node (lf 134155586912434) (lf 5682272791614206427148) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 117659959222406) (lf 136347495694347) (lf 117659959222406) (lf 117659959222406)) (node (lf 105015642841239) (lf 8486457135990288580660) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 1144050653250650208) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178773) (lf 6493929535256949604372) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 17046683672) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 131953878499386) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 134703328591940) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 8191102048734865047574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 112159246352408) (lf 8191102056431446442020) (lf 581639)) (node (lf 3825606665) (lf 125354795368476) (lf 3825606665) (lf 3825606665)) (node (lf 13758980237) (lf 139653278580836) (lf 13758980237) (lf 13758980237)) (node (lf 16175177957) (lf 6789194527430081380360) (lf 16175177957) (lf 16175177957))) (node (node (lf 1450129) (lf 1106016) (lf 7453313364872084783152) (lf 1450129)) (node (lf 16107577488) (lf 900814489917128748) (lf 16107577488) (lf 16107577488)) (node (lf 121510599237781) (lf 1080980466318442580) (lf 121510599237781) (lf 121510599237781)) (node (lf 8120901689) (lf 693631315408535564) (lf 8120901689) (lf 8120901689))) (node (node (lf 48932092846101) (lf 918820090991050776) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279119897) (lf 9150639001836842729524) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558297154224209946) (lf 1103486371437723656) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 6789122476433113088020) (lf 3375389) (lf 3375389))) (node (node (lf 10805805200) (lf 1026937269984591896) (lf 10805805200) (lf 10805805200)) (node (lf 117111747289221) (lf 8855401027962940342330) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134550210374361710628) (lf 7969624018563054534664) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424597) (lf 972859989864153110) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576452) (lf 10469212171) (lf 7453367401470543560740) (lf 109960827576452)) (node (lf 129205167038635) (lf 8634031075386093895708) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695947) (lf 9150539933640156676168) (lf 1695947) (lf 1695947)) (node (lf 132507192090831) (lf 882780298453483528) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004497941) (lf 1053952271081603083) (lf 8781532985775163473976) (lf 29139004497941)) (node (lf 1482805) (lf 9150611975841031946284) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1080981565830070358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114579134) (lf 6272640659568023879692) (lf 17114579134) (lf 17114579134))) (node (node (lf 120407060603027) (lf 1026915279751708696) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1103483073708097556) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 792714905257377812) (lf 3375405) (lf 3375405))) (node (node (lf 6778298403) (lf 1117012562409111576) (lf 6778298403) (lf 6778298403)) (node (lf 1646665) (lf 128656283091016) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 6124994647185017716744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3539307) (lf 747685503771656224) (lf 1335443)) (node (lf 3691307043) (lf 94568469331996) (lf 3691307043) (lf 3691307043)) (node (lf 58829979623499) (lf 131955623329876) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161893) (lf 8191075019440519381000) (lf 7584161893) (lf 7584161893))) (node (node (lf 918820095555379332) (lf 963869285364187188) (lf 8191183122324250886182) (lf 918820095555379332)) (node (lf 130303739125901) (lf 9150638988642703196188) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 9371999941716876279880) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 6124985642184786214924) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1144031962157006934) (lf 999906876395864132) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 131953475846196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 1053967664244621408) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 1116994970222805016) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570601027) (lf 9150620988537844842550) (lf 5570601027) (lf 5570601027)) (node (lf 122610177982670) (lf 134701315325990) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211583) (lf 7969714098252183502870) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 8191237162221244547104) (lf 13221568645)) (node (lf 3825606695) (lf 9150404801462079504412) (lf 3825606695) (lf 3825606695)) (node (lf 1053962173398221003) (lf 136354072559706) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411962027) (lf 7231871349203642138632) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 13422362635) (lf 1071947978162110502) (lf 3288473613)) (node (lf 7449468971) (lf 109962706092076) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 7453160222693544607756) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346069) (lf 1053967664244621323) (lf 48929945346069) (lf 48929945346069)) (node (lf 828762948696850582) (lf 963869282746941492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136903762043081) (lf 9371999957110039068772) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211543) (lf 8191029990041315360788) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 109957605818392) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 7896107285733515526202) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 134706147213416) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 7969786155846221561878) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 119855827861528) (lf 7453250307880231714852) (lf 1122313)) (node (lf 10920940896786848202788) (lf 136349911810076) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13758931085) (lf 139653412798566) (lf 13758931085) (lf 13758931085)) (node (lf 15906676909) (lf 7453277314084833198088) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 15435874315) (lf 882802290967740464) (lf 1812127763)) (node (lf 3959873587) (lf 9150503889449974857772) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 9150611997831264501844) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905573990584) (lf 6789122472035066576908) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48932092846089) (lf 1026906483658555416) (lf 48932092846089) (lf 48932092846089)) (node (lf 136351858475188) (lf 109963377180726) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350171) (lf 1103463281961631756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 8191075026037589147668) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 1117009263874179096) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8634103149472806371386) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 5903624711100845686792) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 6789122479731647971354) (lf 3359063) (lf 3359063)))) (node (node (node (lf 614411) (lf 1035913685262712860) (lf 909817291662245924) (lf 614411)) (node (lf 128655344107691) (lf 963856088607408156) (lf 128655344107691) (lf 128655344107691)) (node (lf 16040714443) (lf 9371909869724328706120) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485287) (lf 882780300735184904) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 83417800140907063963435012) (lf 1053954470104891403) (lf 1071957873766481976) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 100067638165556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881943) (lf 8855473100950141190230) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040481) (lf 7453232280287582666764) (lf 1040481) (lf 1040481))) (node (node (lf 119857237680274) (lf 12080021528) (lf 119857237680274) (lf 119857237680274)) (node (lf 104466155389082) (lf 9150503894947532996662) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832803997) (lf 1103500665894404116) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 828743702276407316) (lf 3522861) (lf 3522861))) (node (node (lf 6778298373) (lf 128649974775832) (lf 6778298373) (lf 6778298373)) (node (lf 57730333745223) (lf 116561923440716) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857387704486) (lf 675614715594063880) (lf 130857387704486) (lf 130857387704486)) (node (lf 3514795) (lf 7969759136447480545306) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p36233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a4354400f8e1a003a385c70b001d1c26384800e8e0f1c1c007438986d606f415e8388a35715fc8d5517b808e45ea2f2c6bb0bc90c3e35f830e86231afc188422d80ba08b2118c05d046108be02e822e8467017411944df8d7a137a09bc05b026d01d602c8074826b016c09a413380b604ca2f1c6bb0bc517ae35d85ea8bcf1aec2f345e98d7617a2272c6bd09c9138635e84e089bb1af426e44e38d7a138a038c05900e10c3635f830c86271afc189430b8d7e0c2a8b7c6bf22dd455601e9154846b017411a47a183461e82939c5c7004949c632986e6a4df1e1c3bdc8270ef549b632e86e68f43031c0e946db8a7e1b6a2c6c58f0b1a1e841c5526b8b4616942588572a4d319d437c47a38fee1e8a3e3c7a50f8d1d3e41f874ea4cf006400f822ca4cb036c09c8126a4c700841f2526181c6009292fc02307c949760f08214a4b702cc2d1525988f61a2a92bc0c703b1495606681d88e631bfc53040af8e6202ba3b0c03900b21d828afc03d22bd494e01e917ca4a3035c927c479016d1d068f6808c80ef00fc03b472f80a202bc028822d0e5e0c543a0524d8f5e1c5a8f2d1e50309492e3a887b0a4931114249524781960272922c82b101d48a61d09228a487035c05b52418f621f0e42087c2a47f0b3405b51dd81a6074a3d9c0b303b11cae05791dd0251000e057872b0e5e20fc41a87170f6601ac00183eca47b017405b523b81660b5a91cc283004648de23b8442a46b00a4046523380360a0a918c48d016d1cd639a80aea45f13642a2522d89b21532915c051028204a2914c63108511d0641a874090871cac05747a18f4202ba415c84310561aa28b3c04722cd489e22f8492a44b0144016840900d51e8639888230f41473e00780af239e1c22911c05b09fe04ca910c1e305591ee63d287b8a36f46dc90551eda3da02ba90fc043053648760f182108e5b1cb4057473980560144060818900d61ce407f521b81920b3a90cc3c3229547660f091d8a42f0384098c05b0261484e02880bb242548563698366a427022403592118e361c92137c36b04dd47ce3818c8ea37f128c2c3855496b301f41374b4b8cf617f259cc283055d29de5a58b588f2f210c3cb406d80b200ec036477580b200ec8df47298eea1fdc3944a3381920a8416749db81920a848f9498b81a607624b1c96313162ce407c8a3292c7258c07b80fb14ed258e4ed80fd12c5483e3c3876d904e1db25a5c6ff16951fae42187ea8e671ccc05747d590861f52906c2dd05f50dbe16e836ea4170b7417c47398e72210438c5209807a4802903c47b016d481624085a2a3d703148f5520382d647e2900c05900db0344036421b80b6086a8ffc309042147e616e91f8a3fb077c2fa82288e3720d438d51fb80a602bc8ee812ca3f30be48d4836e8f2b21143ca51f781aa07628facc630df63192391c8410e45472e35491cb100147ce021809c8ee321043b851f18366062c8f7c0af011647b6395883f0e4147ae01c809ca3d31cbc05747b7906a1eca3b4c7690fee1eda8f3c3a109e60fd28f2c01f05051d063a08126a3c700ec03651e188ee02da8edd1db015d477e41a8740a3bb1d0441a872ea3b71cc48b881268e7b20fc39e51d980ba0cbc116475590461d528ebc1e9050547560fe8cf28ea321043a851d3856247460f182828f5f20fc3d751cf90821cb23b3c47d0b451d86062806c8e871d0c4118766839b073407f8761239b210439c51cb908a20a2387c70f0ed1205e421881684370cc409842138426005410d51c9882e01ca8e3c0e90309471602e81e1045901ce02c8072a38701740f0822ea383005c011821080df00fc03751bf819a01b28dec6790de91e4e35e83cb0afa1372389c7130f2546a68d487948dbf1af429e86de83d707ac0f686b6a3771ae42a086daa37305ac0c851b7906e1e0e4218782a3631afc8d851b581aa075a8d9c6cd07d613d28d8c2e3061946be8b58024a35b010c10a51ab8d7212a429e810f09bd1e36422878ca35321143c051a78942130a8d2c5790dcd20b609283228fd320b435447d78eb21d5e41c87d68e971fa442287568dbb1ae436e47118e221d2a38ac7150fd2154a8d1c7f10ffe1e6a8d0c7d3233f21143f4519d81a60b3a8cdc6b90db546662aa91978d521fb441c882ca32b13d43e987df908a1f7a8c9c37d06fe0bc413e5191a31a1ada8c7c7590f0b20e43c2518d803e00842e5518b83e209f224dc6d10a36049427b4491892202cc24d51898a22461e24f84c0a30b004c01083dea30707940f18380a3030e048bfc1e304f945f602c80cf00d945ee18380e5022545e60708112a2ef044c00f8216a2eb02cc0e951738f6a45c64118742a2df0b94185516d816a00928b5c1e503ce1ada8b4c47d0885459e1848112a2cb120405b516381ce12ea8b0c4790b3d457e066915d80b201b28adc0e10229456635c86dea2af11e424c515580b2033c038515381a60b5a8a7c3a3229d454623c85a280df0164068841500dd453e228914d88ee10ea8a5c20f040e00928a4c6610d5a451e2c086e6a28b18ec13f514383d209ea8a0c41f0c6d44fe41b88039086200a89ec41f0ab144ee078817ea2731ac41168600a26f44dc66b851319ed44de28c8525199544d625684af004908d60f48234a267161c2518552a26344c428c851d17e144c65f6852f184d) (ReplayFast.packedGroup 6 0x20ba9eac6570dcd3d1e7ab8f4703163a929e9c6bd0dcd4f462ea93cf900e1e1a9e6c2db01ee0bea9e5c2db05f54f2633787f70e654f1e7a8818b1d393ade75b8ec5063a3b2a9e2c78324154f0e0fd93c18b6a17529dfc65f042d4ef630f85d4a77716d41348634a773107c2a953b78a7a466a416c6d110594ed624f851509854ece7a98ddf04923d829d8c5b504d24ebe20f8638a75b128429380fb2757130c9d4c2fb274f1e2c3ee53a5a5be0aba9d1c65b05594e8640385d2a73f07ec9ab4fff84d23ffa9cec4b10b3215d2773c18d1dcd4e6e0f4822ea733011405041ef83de07c435b53978d6e07c41c0539588de0e842fa83f487e717d41f95393887a110c2bc9352a72301fc23687c0a71f096c12b90a0a71b0cdc098538b86ee05f29c4c295270f078c13d538580424d9c89a811484af095c73282452125095e12c823f04ae39229c1c6210c36325a307c60f0c2a1824649537fa6fe4e0663586fd18cd4dfe38086fb18d14df602d8508a6f712c498b53798b6a17629bbc04b25254dd63ab8818a5b34b641f64fd58c9a194c21d43279fa63f542f88fb0863f0c7c3508326a6e70a1c5ac53718aa210929b7c047023105b60dd80df02d949e601b9278a6db118c050865b092d4dae07781848e57014c3955369809600929b3c5c30d6d4d9604a82aca6c711cc2f783eea6c303a409a535f86ee0e3a9aec35b22b10a9615280c901414d6e2c0809b03614d669ac86290c3e2d4a9accb5b0c462d429abc5b30ba94d5624f850f09854d4e258856e823b038c0be4117823a004c08b535189561e4a9a7c4ab09b94d3632786e6a697032c24b53498ba64d1e3ff8818a63316fc10285e487cf4c6422643dd87ba005c1f35345819602829a1c3a307bd4d063c582f8a67f1acc2f4533d8aee12ac26f533b8d4a174a99cc7d51006174c35184c0a66f12ac271533584160c42999c179035d4cc61ea84e2a65f0f3c996c4a909c14cae35885e50bc6012c1d283dea65312a426f5327901a1dda992c3d50bd14c8e8d4920ca64309dc1c0531f8b76191298ec579086615b298dc57b262d4c6640687c8a62f05e42b753158b7e0092989c07b00fe4bd425087ed0eae130a988c10d09c54c3e2df85bd00494c36255856ca617043c188530981fa0652983c77f05254c1613b8646a60716ec2f2530184ee0dea97fc7cd0fdd4bf616e8370a5f701fc03c844aa5f301fc03e92f78b6a18e297ac4a10ab14bce0098210a5e315e42b95245a48a17da977c045013d0e2e1b5838aa5db0c240238216a5d71c8c3d852e981aa493a973c05309e620d48b9812ca5cb00bc02980bd25c2209c971c73d0e414b860c78088a5bf1afc35d8216a5bb170432252db805a0ff41f792d9a49a01aa96bcf2d0bea3c8a96ac039013d4b4e07481308b2f165c968c4b10ad94b3e074817ca59b198423352cb8ace44ea964c4fd0ad907060e0831d024d4b1e109821505ce0c32947c651251d4b160be818101e215b2961c41900e94b0634b8498a4e7172493952bf8d2e0b5a95ec5cb0d6d4aee2bf86e6a4f749ec1b652b9a3c60f7a95bc7ed0aa54ad633e86f2a5670b8c18552b1803e044a908d21101154abe329864aa55b1a0c37952ab8436004c8ae52a98b76178a953c64f0cea1922951c39325460e52952c05b016d1a6634c86e6a5470bac1c052a1822a0474072830aa53f14ec2548792a53b0e6c1f6529b8cee02da94cc6590dcd4a5e0708134a52b016c9035293a3c60f8a945c48125154a4619b86b6a51f16ec325473b8e761c92946d1cd02014a2e378868c8e6f1cdc07f51e78e361cec8ef91e700d54a2616e836ca50f15f426f52858196069c230809ea507008c1f05281a2d6085293fc6b90dcd1cde39e8736a4fb13cc096527b8f3a1aa293cc4bf020149de8c18210a4eb1bc42d352658afa1b9a91ad16b043148ae3868780a4531bc41ca474f8fca20ba0d9c0df03661c9439091df0e9e049c0b6831524270da41c751ff8e261aa28fec0cb08be02828f8c6550559479e08085110251478e1d383a50d6d0a9e15386e6a2ef1e343c0484580764572421c0d509251da63b483ee8e5f0174397474180f21d02420c0bd23e109be03e826e907f01fc914483980ae47f241ac46d23cd1ce606e8738906701e49094831808e45da413c1b524c920960da922a904701e491a481b808e47fa035c05100d505b603d816c811b01e4046427180fa09c20b7c07b02dd05ce03d817287e3015c1f843ef80ae0fba044c0790111109e03f842687db015c1f643f580ae0fd21f9c05707e505c603d817084530154114412d80a604b2094c053025104ae029812a824f014c093442580fe1092045c079011510a603f84288db71ae436d480580b6478a3f4c8390fd11f8e41c87e28f7b20e43de474990721d223ffc83910091c2e41a870a8e7720d439d47c1907e210a383c83f0e0d1e9e41f87c08f3b1e9c3ce478b8f4e1e2a3bfc7a70efd1dbe3d3876e8ebf1e9c3af474d8f4e1d323f8c7ff0fe11f963ff87e48fb71ffc3ed47cf8ffe1f3a3dfc7ff0f7d1d763ff875c902b209c40d4811904e20423e6c8270f99201e41388068e1b2114386480d908a20523d6c84510191e963d287ac8fef1fdc41247f590461fd23b2c8230ec91c2642087088f5721043d546a990661aa2417c8310d5120a641786a88e1b)) (q (ReplayFast.packedGroup 6 0x441f1865d07bd521635d865d228d520e73d83fb1d2144962049124a8f751ec46b548187ee02d40588492a8ff3d2c7ad81a928fe3aaa7c9cf930d2e09047bb547f8316212aa3ec3ff1be151ee2ee9340a8f3199402e85ef0c0618b44a154779d2a0fec74054758b72179249ec6150c4224f2a39c57d28dd51c63588506a8bf517c724546f8032004408c811528db1afc8a3484180f621024a6c6ff129951ae3c18300a8d30e8423580b50bda4afc2d285a309ce153c92083f4a8cf15f49944fe3880243f2080c18f02013b8ea338fe3031a3b8aa33c18f03123b3a998c4a90afa4cc2a32c70310d9518e00e80110cb2195c1f05241a4821092a25c019228e05fa9a0c70311d1381e0fe920a9b8b1cec6ef8dc10316377239dc73b1b8e0634703473b831e06246e2410181161cec08052db8cb2193c21e474f8b661d3a915c6570bc5048e2d985d28243048c09091cea25f4bac04551298cbe1b9a85dc0fb098d408e1ad944a9fa30e6c96d4fa1912e07f446d4f3fa4560be248ac23704763982479d34126ad215642a88f3122a14c447848f38a36147c479485590c6215428b885c9c07016c254850690df052442e45dda336177479f8e0310dd3cce0a18dda9d0f04e46fd4e7d9cfa05640a0814d1e7139f673e8f57028e3cca73ec13b02a63e6a3a1c2290e8604b243fd14710fd380e05a85a30d7222e605a80b10926387c8d2486f90de3cfc45c8e029bdf135c37348b980b242f445c8e871d2637bc26c8e7d07f622f270fc0b50162126432c84929c073cfc43786b9016a02c400c8011217a22e46f784990926396408a48b99c06050445c4e0380b63f647e88403117937be02d80591c0637bc70f4f3f90de177405a80b10a7e15042d286dd1e7e07647d04f3f816a169400c80111e7e04641ad90229e7f016c02c8f3f1c0637be09c8dee9e7f016c85d814d1e7d408e05a85a520460e54457912900b60164701831d1ce544a6811805b217609247ec4fa180b6016470f90bb1f4142f605881d8a17702c40a081d91171408e058805d00b601647238fb70282076481150b3a25242ec85985ef217944a689791270be244a2897c5f30bea44ba48fc91f0dfe2452437c5dd10c61bfc437545f846e3992a28c57b02f206aa95fc05d109b19e430145dd8bba1ae442680b50162235c42881c910ea12642498e598cb2451a44ac2431c4d213605881d900ba016445e885100d238647078e210be6189446e944511b5177636e85410db622541ad85dd257e21322eec0b50dea1bcc1c785dd0b3d21361ad945f00ba016c02c884d1cb238147498e490de239d418e88ae9cb3017472c86f121ce437612090ba9cb3016c72c82411f8243740a094509cb3017402d8e591f7121361ad945f00ba016c426824904b63eb472cc14110a1213602e8059109a1bc472382431cc5213602e805b00b221346fb88af119a0494428484d80b6016411e82431c4e37e472c8309063a378c09c884ca8bf02c40ec80b500ba016445c859f0bba0e3c37a92bf28be5174a30ce0f04863842a2fc05d00b2517a95fc0b1257d517ea1a8e20a8bb092412d901a8bbb02c40ec86b9016a006400882e50bba0c4408a857b02f21b9c9b681ac9173017402c863ba046387c124904c8bbb1ae405a80b100ba18ec37886030bba1b9c2af8579092e0e0434d88b7852a0b3a2eec0110036177435b856707020a7410a86512301177600e80110036177410a86550b9518ee35c86f506f60df42af85670dce1adc14e863b2315225636d834506ba514c45c484f916e225407d884ea8b715ec373545580ba01649d948b9918e515445c89151142218ca2cc0fb241a1e243ed93b4a8af3ddc6f182491ed151564668851112e22cc07d9441274e4832a29c05d00b60e341758342a8a30c74426544f80d2384aa26c65f04164cfc185544b80ba016c171833ea89321441a98896a88f197c2f5544580ba510e2dc86008e9f1b343a791b2a88303ec9aa543f850650f6175837ca87715ec0d8543987360fe41f654378232044c2bf84dca83b00e4a0e51c9807e4722a1ad02b04824092a19c681286317042fe542f8de21a3aa16c3a3087550ae2b38184a85307ac11641738aa205caa13c4b3284b0eac35b5423857608a2a10c19d0239507e2bc842b0b2d50760628070a8371adca0cc47f0c7a0eac21e5417902a18caa0ac8150fdd2cd6406878093af04cc1a149878e061c04624489d913a261c4af80fb14e5261e07b80fd13ad22764c38a2f01f22cd2438c89d10e203ec43c489d81f203dc44e496d92da021c4a8519985be05ac8cc41938aaa1d2c0c954138cf21bcaa08c4a90d6d503e01d8072a81b0ee49d5c5b50ba51a7e34f86a12755502e258850aa8130edc31085d2a80f1b940d681ab00820282a02c5b90bc5500e3e78808a68717942f1804b26854cee3c287ff26760bea9a4c5b5269218caa00c2e902120c429ffc6670b6e18ca9fec66101360ab29fdc3c307a60092931c01324c54fe671d93f7a12e4fd61fe9098a7e70d3c11290a0a7e316d42ea9341a682202a9f7c0f505f94fb632f820b055d4fae8658f1d0512436a9f4c7d30fbe13da9f3c0f927694f961c286f4a7c707ec2ed53e18af606b2876c0f50985429e29f9158863743b47e5831b214d4f7e1d091cea7bb0ef49edc82f27b31f6c26053d78fb6) (q (ReplayFast.packedGroup 6 0x4425484e30afe15f42bb81d3109605fc04f873a90b70fdc02c853d1f1a216c70f88690bc6219c1dc860b1cfd075e0eb854a90db1284260485787ee02740078425016a02c402e805910ae214409d887b10fa21e443f90bd1c1e17cc4a1886d127921fe1fb801d002221fca2283e090ff0fdc09d887d099602d4058805b00b2111443f850b217a114424c94691c3521fe1fb813b10fa21e42a5487da91e007400883e307be521ca22805d00b221ec43e85f3217a383a43ec90b01f221fa43cc3f70a7a17742798879122e189443dc059217a388243cc0b5016221b61ea849283af075c2ee485790ae109409c9465084a04e41fb948f013a003c00e80110bba13cc42e853d07be521c431c45b0dcd215e212813910c521262a7859e904b19cc30147278ad205fa213c2110bd10fa603c807f1dfd0ec625d86b6844f063c0c48ed2813b109404e813b001e089c2c284f326fa2172113c227013a109409d85dd10d9089e04e842502761c0c43141b3a51a1cfa04ec425013a003c09f84ef00b62174284858510c61774297886c813b109406d800f01ea0fdc02c8427013a38740da822707d211ac42e81291d1a380c39f81b310b61c8c73d83b5006e215c6f484571bad089e2138059084a03d404e8e1d00ba391400783f7016a02c40278e9107f639ec0d983b11d1a375c1d09249044d027602c80b107ee02d4249809d1c3e356c37347098d6a0d0a213c42500b204e485e8e1c844f00bc03c80db036a37a405e87250e42477c38587c1044e049a1d8c0b50162489a0ebc4f310b907060e184f3025106ce00e801108a2453c99e83de801f42f4007409d816216040eb400f801e027402e901f0492411a080c7230111027604e81b5001e016c02e8fb104923f4a04ec00f084a0534060802b07ee02d405880190926387c222809d084e0404373857d0b0215e422d817f1dc6212443c81b308120ec40e087251bd23c920e0c02b00b6013c7e991df01b6209c10f870a8367016c7908fcd201637a406d81b30e4a442c8ef81c0820303d41fb805b0d761b8ca478d851b6635b40d880db031e04041dc887c884f02d405883f71c3e124c22f84610dce36cc2048db8813b02d405883f70926003c212805d013a3bf422f90ab081242d204ec05b00ba3ec406d8d9d016a02c424984451c3e0534060802b031e37a408087250e4e12f48ef91e70eca209485881cf09ce150c2ee85870dce22e42c0887a801f016402d8dff084a109c85e8e19036a036c09c812922e21cfc1fb80591c3202d405884931c3e003c04e802f006e374c22f8e76813b1114391805900b637fc06d805d1c82013c6f48dd308be39dc22b809d1d0639441ce8708813b02c4008809d00ba01647208deb052e38b411b8e5c9bd3063c6f44deb8162004414d809c801f11148e6872300b2016c6ff8e190272036c02e8e4101ea013c008801b030e4d6c6f58dd308be115c73b8e83006e0e7407f870900fe003c17b8e5103b609f471692a904311c2603e81df0e1137ae0178de9817a022a6f3c57f26512466223808a90df00bc05e8100884f109c212485f8bc6215635884e2884f0fdc273805910aa3a142a585dd0b0a151402d8dff01ea02d405884930afa42f470c813910c6161c42f84ab0ada1144271442587ee02d4058805928f621bc21284270926387c6f589191ee637a248cc3f71c3e02d405884990926017402d80592232379c71f8dfd1cfe13cc2f982431cb61a5ca37860328ee246429e9478a2330fdc6f580b50162124c70f805907f63dcc6f84f938afa12a42714f8d80ba18026f5c0590032004435f86bd023235326eecdfd07f63812213c3f71bd63774204842710de3e2c05a80b10926522c7b9cdef28dd37ae1fb8e1e9bbb1094213805d2156092488c44958cae5012213c42708060ff4212805b092a05047e74495a17a4102213c42507fa100c213805d215e090486f86970c0652548904427816a02c41fb8498884b520443783f7291a016424a947b00b610942798ddb08063d02212d47b092a0fdc2128403084a111423880b50162017402d8f6f1e82114422f849903863e3475983a1084e4e547c94427817601fc02e8f6f009e006c3d887b70f861c8c8f4842710460aec317828504fa3dca212c059088a11c402e805b009e00646ed8de108b6114422f8deb074237c42f988350f621f0c212854f0aa237740bf90bd0361512e02d8f3b8d62142a24ac86f07ee51ec2c280b50162124ca46845128e6523c24a845b099615b422f805b1e7601646f4944b217a51fc0a08f5aa8e7016405a80b1092652346f4845f00b63cec24a948f0a8a42f4a058f5b28960504a3f4f898fba1e2c1804f878d6a142a437c86f28f616149be83f7016a02c4249845b28e6215402c8ded1f120ff47c3547390de1b941fb80b5016251cc24950e5a1ca090485c512587fe101473b486f80b2526c4378de928fa37b2437d49b10de100c2008f8e90df51ec2c2937d00b63cec7c484ed10dd445e892911708164462892c4072249526ea45949aa23b0ff420184012239526e1fb94999c3e1b9aa4bc2010602518e9e785da892b02d4058845d28c61252a4ac5f510d1524e74483f91cfd520ea418e84a92319fc37a548f803a004435e86bb07c5523626c946f09b2521aa45c01900221afc35e8118a91305e4a1e5487803a) (ReplayFast.packedGroup 6 0xa761f489308147028c32786370ca225043bf881f00f201fc03e86551122080444d8292814718dc3bf807b00fe01e403e82a50eee028c3be8f291e123b44432829d112223f43cc877911760ddc78f86ed0dee252a14ec07900fa01fc784881f0cbe0a744a08ef125f220743e7844d0ba23caa432c0a30efa01e403f865b0cae1dfc43282131de1219632b865b10c91df6051877f0c6e0a9440f84450dca1df447c889111fa1d6c3cc87791176243c4408901111e24a623b843e921f01ec03c819501fa03d44878477124f10fc21e84ab124b0e8c271490180f601e443d88ff08fe09f413f802303e211040bc890891ff10fc21e802307524c5c14048f991f2028c03c807d0efe18dc3be86570426219477648f98efe18dc3be80a310f6195c40f844500f209f401181e303e210f423f88651dde3bd44808eea81471dfc31b82a511f2032c3bb88ff103e1114372807b00fe4e6405180a10082249444888fd0f321fbc3bc88bb121a24a42ac92f5093a138c4874925903e195c22280a1008601fc03e893310ca417a48dc5ad039d24360bc857091ff207c37286e100fe01e403e865f0cb60a9c14f894120be4be440e87cf089a174486948f98efe18dc065881f088a1df405088f7802e22a623b843c911f1b94446c179110f15bc35a838090cb07f40fc888c8efb1ddc40f807f00f2196c32f8941110e4be23bbc81f0dca01fc03c807d128a223c32b893f04020a4c3bb877d233e1f3c22683af077a0edc48688f710ca23e426e84a9095622a247cc5410e06251a3bcc07b00fa4bf21f4c0b306af09f4011843c854b18dc3bf881f0dca01ec03f807900fa16141528945111e195c49f820105261de43bb877d0f0a467c3e78557089a249c1d783bd076e243447b84ab09ba138c2a0886b01ea0d5c4a342a58efe18dc2c2881f11f2239c32b891b07d2084c03f807d00f23c2440f844520be23fc15290d30072095472948ff80fa01fc82f80791e12207c2c288f9088a431449280c511fd249603c807d00fe3c24050803911ff093472943e992361dfc31b881f0b0a23e403f807910f623fc13e81e3124a032479583e9047a3bc2492c07f00f22524062892491ff1dfc40f86370b0a23e443d891b11ce195c49b88ff042638ba47fc07900fe21ec1f486951e563cb413e85f103e223fa717c07900fe252677883e9046e3c5249bc81f12671114498c0a1125b005413e492580fe24944968e2f0482419a496c2370476397a492d053211a0934721491b8efe18dc40f858511f2111403d807900fa11f421e843f0046005c2b4827d268a3b1a484ced91d9e3b14480c5f511ff181446f48fd80f201f43bd81f9052523e6372807b00fe01e432f865b12824be440e87cf0fe211342ab83af077a0edc494890f11f212ac26e854112661c0c4a4488f928a196c44748a980fe246c89989268c6f1dfc31b870510c9222e100829290cb207c372807f00f201f449886550ca2222c496820105261de43bb877d0f0a467c3e7844d075e0edc1de890911fa137427188a901ea24dc432835786ae0c0247ec07b00fe12742558559124923d60bc88b88c6f01fc03e88f50c6e4ffc31c866511be16c42fe48f5903e20743e792fa915324b447a83bd0a822422443c8871039226e3be88878f9e112a40fc81f0cba230a40fc81f11fa19644a087051259207e03c807d113622a444386590ca6251444892f904024c1c40f4887915201e403e8901110e193c10088ff05264c9c97c48a98cb61984480489b91363bf432a8661115223fa44dc07d00f208041498777101a4be444d4efd910e194c44788a9a5f216d440c87ff1145229e175833a914b03ec9da48a383fa4ef244dc8e30ca6230a3bfc8a30efe1c1445448838a7613723bfc64f114e195c45292f9103a1f3c03f80790cb2226c226865b110601f440f877f1dfa17441494efd8cb6220c32b88a50c9e229c97c88190ffe4f0a773c60d273d098630681fb04c24d5c401876a9da7007c00982168007000c000800925b13a3635986009cf716ec32885e49cef3f543234e2d85ca0df21f8c39b07e1387e06580a29c07120437885a283bf077ca114deb896216642814ddd8b324d4a6edc3bd26f1089e1138ee71fc9375e0ab8dda8c4f187430886271a75374e2dc85fc9b0b033c16b4d839c42376470292e51be135b63158629192932fe67183bd197d186e303861d0c363262307cc950c1e32426adc0f12855250e20c941c927b031496a491783c60852485c069143522e6255856e90ff1adc8f1887d8b8a009243dc1e904f921e6078856b030921a6379839290cf11f42b485a290b703a410d485781c20cb40984847908e305c2898c4a908f143c28c8c208e77078411841d784ee0aaa0a3cded028e3cf204ec5150a36148466c400f813a003c1fb873b07fa100c0eb94812932016c22d8fce8e770fdc05a80b10926027402d8059001e0fdc70f873b08b6377239dc05900b6353c37344258b0206c20ebc05b291e360a04ed0bd084a1cec09d8847001e100c1fe8857013a036c07a83f7016a02c402e81d70932124c2738f930a9a177482090af038611c406082410e56437c16186972241212e2be84e28e77215c212800f0e7604e402c90bd10f60fec70b473b90ae0274007842507ee075c39d854d0bba216c2c2944a8e7703d405880590032)))) (q (q (ReplayFast.packedGroup 6 0x2a9e6d88aa6a74b2024405878b0fb64cee99d82fea73f0aac9cac2ad271f010c98f53658cd62c6a99dc6a709894c7e065809ea62f1f6c2634b339bb6500c22647cfa51a1f3c6c493171ae924fe59e870316651f3e139928d25c24cec98b931f1292099c20e8a931b024bdc40e87cf26ca295420e82671b024bdc40c87570f0a03f48cd86dd0a1a24fa767c2eb1d9d4e061d585caa6cb1bfc60883bd08914cee9bd933b251a09cc9b292e1083a099c8f3918b26224e0452f80fd18ba2dcc2db863910324e0e3c2834727954e063818c4514aa2da42db80fd128a2cd431c533b84ce4a34970841d23ce504c988933b26f7318c9bac703188d4cee99d8c0f18aa4bdc1de881d26db1f3c224533b8e06462c6218a5516d2311460292f7077a03f41a5860926762062553caa70dfe2a3a98fd365263e0a542f283ab11514d969b2802111514d962dc85e50bc608341d1916d08794d6625c817b0add4c9e0fe9356a63f1a6c23b868ea62f1ae437b927f0de60dcc2b0941aa6230e3437b53079a46143c67e5303877a461a973c2eb26cd4b862bd8d5182f23542946c579009e223443ac04f10ea423494652d594ae0ee4525528d890a4a3243ac57924fe479c02785790dce1aec357837b110e15ac0b4927f08560e34946805b25aa142c040889711b623a443a88e1115e231c46685b526120b6c362849f0eba20ba674c4a1093e33a296ccc41226630ca96ac0110036085c157528da47e4d9405b52858dfe23ba3a5c74b25e949ee23b8498a4c3163c2a94925804a044c4924d4f9a9e295a924c4dd09be0e8c93052398042110a919c017074634d28d1c57d07ae4c4269ac4e301c6044a027c04f1a69468637386b923cd0dc68d183709a6b34d491c4cd799ae1c143808cd899af335c3818ce499b7336c6114d899a96305a69ad1a11b1235ca532ca650dfa1bec6994a6594ca34d43808d369b1336248e9c98718ce1c1462551a1a342474c8f3d1e7244f1c0c37d8c4ca3cf31ac37f8c4aa3a7114c93f51a98a1a466a8d0d08d256a48c249bc9371641462e59091498e062c5a88ec0212233005c08c5117802e085a245c48b016d423600e908ca1a71ac42fe50c589660092858c3671b21423605a8442a0cf0eac221505f871a1be2829c0d50359407e3ed8808a01721a437c4fcd88fe3f327f2d4150ab13f561d58fd38746178a7e7c28303e2078c2f24fcd8506008c2214fb18d62140a7c4c3cd28093e06074817e9ef320dc3c187d505f63dce35384c29e4344cc8d093549dfb035424c4ef5a6ea130a778c53f0a053bb606b82d69d9f1ae435b496981fa03ec4b44e5f8752008435c850b284e0bac0984d898d721bcc23f844307520eac6c44e43a2c61ada717c02505e637a625a86b69b7b128497a91a1098136c637d8a609b4f12d4097850a9b1b03f407d89529b131adc1b986f68ff316bc8cf87f89af3467c97a474b8e964c22027c04f013635e48e9842b1af248cc9214d8198ae1bfc6214d7d97761bfc5d74d7ba5fa46a49054d798af205e48a4856e9aeb305c37f8c229ae735cc37f86fd189135ce6348705189935be61986ff184d35ae0f185e895272a4c58b4d69877246226abc94b162d013e0278d56929325246234d67988e1c146304d6185ba1b342d9927a9abb0f342f44d578af235462b786ad0dcd252637f8c64928b0d2c9e5493987b2244610685e890e73de47c086ef1ef9013e4a4804f0af20ddc37386b90dee24e435d86b904e60ddc0bd804f08ae10ac2178267083a11141428d51016e009405c80d701aa0344245848d004e0ac434581f5008e24444a2887326b1354e07d80fd12b9354635c89349a9f07244d64d4d9f12131a6a5c7031841336e37d8c20809f013c4a44a958a46143c5f64a938dfe2c8a533c1ef05052996381938092971c1458f49498506007c0be49478a4614942878c7c915b14644e948ab803602da027c4570af210ac2178267083a1114142817b06f20ddc13986e70d721aec37b804f016e009405c802701ae0354068848b091a0ac434581f5008e24449ac894510e622ac4a3818f1159251e6c4825b1aa122ae6a5825b1ad121ce35c80fd10e622ac2da863910321ffc2ec83b914ce18a453449459a9a096c6ba49119b1a36c46de8d6f1b4e35746df81b9056e014423a8740915b29ec3148a7891571aec35c8d6d152921ce35d86b9152629943108a9e809f1ae4222801100b6017408d834308a222ac488805d00b2013c43988ad10e203f40078944915b36046bc8d7b1ae635f46a681c500660b0423880bb0e8121ce02e805b1ad6357c6b08d6701fa0c7443948ab915a1bec45549118e0624424a2c05d00b6016441988731aae354c18e8d4e9273336437d8cda926b24e437d893492831aec373493f89860d1435382fa926f1bec591493380be4e3a498c6e1274903360668074921f5174a1a490d8c2e4fca480c1c325cd0e2e15e838a91fb1acc1be41d78caa075a0dfd11d222d05ce0df817291f31af4a0848f581964db21f9c47307e522ee3049382913700bc970426f857a09ba41fc46b107d20e615f8838906b015c41a4739829a1ce2419c029106522462bd890c910315dc47a4865805e37a2413c60726ad208e2bd937a903f195c981479980a6209a3bfc0bb10451df6172837a8eef194498f463780824a12152c63f2315) (ReplayFast.packedGroup 6 0x4c5c02788fea8bb1b2c66d543585d60e0a49fc6cb127d50ae9d2804f262d3cfe16d8f3ea84b4f649d5541787724f64a06540389420ee49ecd3d910114ea624f8ceea74b195c56d533b94460be2365c01d0d96423423b9230809f196400e908d009e4ad491f46cb8d96007498bd2b5087d4b562898c269ad71c0c6214d5183420e02365c01d0d9619644944c6f877a0ee46374cbb81f6130a659c5bf1ad51b2e8f386b90d96046c8a38cb096ab1bfc52a48758b0221d25a7cca30dfe32325a1c04b07c525161de9338809f21d402793fc8d9725244a2801d0d962b6e21392368d97046c4a292271526114c3654945830e007443a8928823724a400ec01d0dc21b9432c8945023523fe5618c1918362d8c100860905b60d2c479411b823635d2447c6e5111e23fc558c47f0de529de3818ac88237046c00e86e50dc219644a249698262142a4a2c6f7256a1bcc21e9419075215bc1ba86b68fa3099c97b411b803a196432d841d02362514a1a86590dca29dc4b48ab10fa232ca558c6571a7e1bfc68f49698cb62b3a4a2c01d0cb6196408d8a93128a2ac456d8201077a376c404880b0fb61e2c99d89690dfe354a58dd3a9098d2b6e00e86571b012ac600e8adb15612c0624f870c95b71bfc32c8c04956319646084a8981fa4e949bc4a2fa62e20224a2c01d128a1bfc32d8ac8928b007432d8ad482371b94496888e803b046c00e842b118e48c200ec11b0af2250408d85791686354400e894514b615e437986651aa210745178a890b6a18cc40c87ff143e08049bc848925a92a266a88a56945f504c20e8a2f143a500c51849459686046c00e841d156225142bc927f26f525162bc86f30cca4c4493f80fd282625142da863310321e145448ad319762dca4a2cc55189e2dac2db8adb12892ac6988941316362d545808ab1169e084c11981fb0c1a089482c4b1ba8261074379866516322aa458d94038b6a18cc40c87ff1dcd4f0e1a8897ea62b17ac2f283d926292d0e5a18d74a6db0b6c17c5365a79e0c029acc57926b210ac0bc888d0ade1ac435a91810bd20f6413e88ab972a22aa970c6b323012d0e08d857912822d0a7b9d1e71de315148cd456b8ad61ada5a1c11b0af22d0c6a88cb18e622952636c0fb12a92e5604992e096872d0c4a44b7b9ee60bfa5a1c01d02362a4c2bc92270d971b2c6c04b2d8dfe2da2365c0fd0d9608048f38b430f0e201c9bc83b9165a1bfc2448bf09687288c1804b33a03e1752596cc4d0f0e1e2440387db26f24d541dc8d6f0db62ff2365d27f0d952ca69d488a495fb1f743a6816695c304943ee874d02c128e69b28b22945b1884a0643578962140a08dc01d06ae28e4a2e811b149e00741ab945d023628b4988841d18322b0c5ff8b630402021c16d8ae10f0e2be61a382f895c31f342254a2d803a5174588811b803a0d5c51c811b15c2296c51c841d14ae287c52685b50402376c516880095c328a451cc57b111a4ad447f411b86ae504c00e841d1472046c6058acf18a231641de8201010e16cc22694030bb11f461de80870fa1046e00e8357147203f4988841d02362b841de946f0f0e1f6426384c50a1a1a9c24f8deb05fe08045624ae18b6a2d8456082db04021bcc17f866515b7505c3c3411b86ae007451c80fd180e2b2c043818708ee10f40118021002e0864052811b03f23a72544d413278528e6a09841d14722cb45588b4f16aa0ef404385b3089a1f2c3ff87570ba618243058b571652466c36d850d230e2d0a51cc41d163216d458783bd1552021c22687c9145b20349de4a27a8064eaa511c3450db9158602180a486af35d41ab888d0ac250d400e945d003a0d5c4468561145a10745118a89147208041de8ddb26da2022511ca270dfe288a55cc2db06960be2446c57b111915862b08948956f0ea4a124561803a51742b046cb95fa1bfc5794561952603f41ab801d083a51a455b8adb0dfe2ae42b0856306fe0e041c282d90d660bac570808716662e54365834705f61e1c3c088150f1a508c1908d1d043a1802570c6ff196a32c45bd942b0b6a080436587870f021c34403849f26f2329c1dc8ef118d92ae600e8a93156e1074a348ab924fe303a56dcab7083a2a4c6088ab9810e2ccc6c04ab7883a00741ab8a9301fa2b6c570856307020b641758ab90dfe2bc455b834705f61e1c40381fd1bb52ae657c8ab9077a0d1c17d878728df1f342244ae1803a2a4c20e9469003a49fc56947d181fa11343e587d10eae1d7c2629309093a05a42b74adb95c21bfc56d54698e061beca348c11010e3494599c201077a2ccaa34c6fb15a9517645484278046005c21354238b6e19ac319517781ae0b3a496d177125a0a74a11543595421bfc5464a8994e21bfc5364a3995321bfc5444a2d94721bfc5164cb399661bfc661542ba8561bfc5bd8cbb15b550ae5708b811977080416d82fe996332c437f8cbaa84705e4970c119035d4a3624e84c286af007423b8356a2ef007c13e442787560e8c21347cf8086027a00ed28d0f9e45dc93f856306fe0e041758395256a10f400e923f016e032c15651779b124dec970841d23ce1bdc9888385231645dca0dca5f28231c0c52a5177a82603f49e18b7318ba0b6c3678225068e0c848bb93caa7e74f3c17f53c381fa1c0c5b48c45128a16dc3c38815277b18cc6d8c6650de5)) (q (ReplayFast.packedGroup 6 0x54ce33285850de554c6259914aa43303b409a46d785ca54a4a6e86570dae48ac90c85e4aa5f11f421f521982ea48627c6c4b30d6d1fc620f83b529e636f43f78529128e20547c687f0aa5747343d84f8d8b721aec7c686b7096654c2288c5110a562792a25c2e52a5252bca878175289654aca9890238036408ca9749d38a2e14c44e9553187be452c2f3552b896654aaa97c27d2a5b0e543be552b8d76512c35b55298216083c18855278d76526c32b819f26560c4435b85bd2295549685791c91c91548e21e80172a430464063551f8fda1d5c436551d85b607e457c551b8b0a1772a7ec1790af653f2a8cc0c72a2f01140d755158946544e2c3849aaa23107c89e85570d461dcaa73c179069615eca5794d305d6539c767550fa9a644fc8c0801500460f7c2f3550da7f6178aa85d4dd0bc554262dc82eb0dba180443d9507865e0deaa7cd49b0b0252bca7c9507090e1a3aa83c6dd05d6195c9958ef11d9e0a941bd8e030662142aa82c39506f9534600a801f29a1540e1e985e6965303ec59454fd8d6a539e25c913f002a5342a40c17929a652bc35d86b7293e0bcc9fd925726de179a970c2eb071a529c9ac93110dea520415294e6a4ef4b8493b85e4a9f7078430054f98cae4e968bb869a86970d2c9d291d2a4d706b4a0380b323264a8c14e926aa9170e548c953bd8962527a9d2c57b27a9462623e843c96b30ed48c4492d82f215ec496857086970d2c8c547738b0a4ef21a5c34b089b30fc3818c34869752141a5844d23ce53ac62594af1a96474c607937b26822dcc25086d7083e0b6c0b4913d0fde1f343b983af08911dce32b84950ee61b3c62e46d78cae538c97082f105e64fea226c44d0dae1b5438191e726f653aca4291d3180a4e9420f835f220511368f3937b29d652145ac84a10e06474c5b4948b180a195c16d86c5083e1dcc1d7844ca9d71aeca754b598e0654023b9d2e10bc605a42d8919722791c2e0ee870b0ee62d62a77c5b90bcd535632b947496ef195c2f5434ba31653bca42950306961c0c61f8703295e53e45bb94d709421c0ca6a841f29f62feaa6ac2db193a2bec1da84c10fba1e2c0fc82f9069228525bbc4a117422ddca6a94fca9f31c0c607434baa065214a7794af069632d46468d0b1a5e0ed4a7c94d710d953e665a93c3883e53e293bc04b24ed0d2e61a8c0516d20b6c1a593c326f6107c22683b517e111364368dbd0fb21f740b487cd0f16534c22682fb05f2020407a81f5035e1b942f25503a95e352ca80d4af182d53fe250841f0a4653ee1da94faa9fb0ed420f94fb898253e622487cd0fb153de2508554818f06ac0d780c7014153d66a58cd8a9e7128489e54f1802a008c1ef54ef8d7653b68f394eba94e4d648e994e9871a0bac98886f50cfa0a942cf94e78a021adaa72cbef076a300aa71d4d323021792a70c6bb0b721adaa6fccb7076a323aa6ec5bf0b7a52fa411c5991045536e1e385e8a9af535ca6654d98a4a4f0e294852d137d2bfe9e18afea9af149c2958c8ca9ab2e642918b76a89705d40bc85bf0b7a45b4a2594bea9a71acc2df913ea9a3046492b54cf921a3112a66ca03138a148c4ef54cb88fa1692a64d48b1895531600f84bb293d26eea5b837a928f53144a389bb13be027466654c5a9965324a6254cb9992336428e8c74a993144c2948c7aa98f0d54a5854c5991a144467c434182660d02450c8a1297d530e21f8ab188fa2ac2a25c5a328952cfe05880b5092d260e4c189850a422cfa4c1c5330a32260aa60d4b706f926ee29985190a5e26eaa5fd4b7004a52f60ba913ea97751fc0ba8133294d52e6059859ea96f0bc41798024a96b07640d654b381660b4aa58c34716e527264f5841f1391495e0d59257035d48de91b8466a95f15fc9ea91d3290a46ec24854ad86ba4562a55c6c30d8a2e22a54c3ad0049529e175838d262e0d0aa52c59f09021bd282fc2eb20be0e34a51c37b054a1ada9eac6bb27a952861d1843ca93f1aec17885bf0d6d527616c82f8a937195c93f54998996466aa4ac1f905f1523e0b4913ca5c3178c97085eaa91b12a429e84dca9170d2c5b44f898cba3e22a43d16b042149862519260a9030bac1bd837d10f605d44eb547f85d60e341be535985d60e341bd492d8af62234496865d26b151f601282f110fd51e63f687e3093551de3f187ec832307240c854738cb61b9a846c4771a6b3f5421e4925a79e4d5a00ec01d1a6a24a484686bd0cb215f48a384770886008c010801707522492919c1251d7134d600e84ab0aee15bc44092331152007444084ab0aee15bc21584511a6a00449185423a8463112a37cd0b0dfe346aa34c021002e044aa2ec5c50d6d50ae2c7858919f14d960348166a62f21ec1bd513f84fa0e0272fc2eb16e9335617588f8996708ac3024adb8d660dea40ec7850ffe0bfc40e85d8927f44fc36c408d8e52023243ad36526f120761d780f509c51fc669b94231a551b2e07a933c884f15dc255811b8096011c271401d8d96007460e404f8cae109a00ec01d0236196443a8adb10ea013c365801d0fe2504c6ba47f188ee110c20e8cb30cca397c60d85b70c66206440e87ff0fe224fc60a9133182532ce3798d7490eb046c32c804f0d7221d4373493f99aa3b9c57148ff996609f2027c6cb003a24fca2e8c2128561b2c9889413003a) (q (ReplayFast.packedGroup 6 0x16d45b48c35184e312458b8bf109461b4410082db0c3a1c3440093c0aab71504a565559897a30d46028dbd23761fc2a90cb69184e31244d5861f05965482aabd4a50ded555661a87d11809554e2bf810f24ad554635c888f05ca544aa45c6b9096205e49cb82eb1046522a17dc0fb05f51fa616d86d10fd1553e2bf84a90a7a137c08394238262141a9f1c62500d2508c9f147bf8f7e20229b0d361026a007c179913ea32f465c899554d8b0254faaa5c35b0db95526087830caa8f03d40fa8310aa8b011c92e5535aa6a1f4296cc2e5182230cc63289b7291a107c2518587021e4b6418687ed06b61f8c24d8b74a897512c5f7548d9822310463289b71846149c3e848758a7a523499483af01ea21d277ad25707024e5c07a8267093a3bd4a9e4fbf82763efaaa1c3af0bb155062c4858b13c554fe32c927eaa7b16d431a54d1aa7a1ad425594d0a72f4e5c89f553d8af605e498d953ba99615caa68c57b02f24604a68916f06b65412a9cc42f296d549e10093f0aa4304947e04261844a0982a8fc5232a23149c4d0550f98a62fe461e83b909421894a12550b8c6a16d42db8c4e94cb299460a55098f061d1a7d3c1fb024a3e9aa80c5b70d9e199c2fbc2250bed53f637a94f989021bda5cac58129e644fc1c080150036007c0f780b709562e52a79c59b085615c2a68d4d1227d53ae00a801f0231538e2518587237e537ea3b84f68917120c24554dda5ea505431954d3804612eaa62c4bd05ca1ae436d888ea903131480f93aaa8f30b6c1a493aca8df547ca7b5417883e112299cc20126d949ae6038bf329fe31425b0cbe913462b045b0852307723c8607d83491e4131be60c9417186d270663789c117ee26c4935806926721eec208544b876e26a449785310bb201a4312942390121efc20854178aee043c93bc17924ad49ae3128bf69383148c29389c08fe316d417286b925c244642bf810f0622495c0fa81690fe2471440085d9075e0edc27186b10c1a18045fa51198c4a2faa6dec5b505ca15fc087831124ae07d40b485d50fe220023e8c41f077a21b46de87d902d220543e88380a14f15fc08784e50622408e02591e307c13f0e291941691f705e42bd94fd11f64c6c2b9913f0b360bcc21e911924ad3c861008d4c99b70d748534a6596c6269460988e18946238249acc51185a0ef4a8f91be925f07ec563488fa27e0e0400f888e853b0b940bc857b227e0e0400a801b277a0a72491cb61180223862c39479237d23066038c010b6a17548df919f1001223e01184bb03dd1fc68cf880d2a211b5e1de9424869752bca4288c1111e23841a591f505ca49aca94892302d205d453289350dae24bc66d8f210df632d43f88c8c9e4332dc3f88c8e925f343437d946e9247538c8e948fb802a007ca9048e1911e2304a4294af129235cc6ba949b0af630d42508c05083e238447d8169227a1fbc40a8923235236f2491cd73075e537c24a942291f723ec4478d730cae534c93b48fb91c2223ca4294af28963bc2470c88f1ae623ec47094e691f7223c6b9949b0af65424a7c48e1a0461b5a447c88f06960b948e993d529c615ec0cf94eb11a30d94186488f9182540446888e1111e2304a4294af05ca54a4790952729c623ec491892f02d25372790c2e51ace30d46028bf1076a107c8cd950f0a1a05a46de48e18d764b8436e88e106b92cfe0d581ad125b010408c48e1a95e223c36d88e123362304a4282e52a5244fc0b4892d2a4e23ec49194dd125d24b6172913f02d254a428688c1290a359c61a8c05083e24b46de86e5075e2cfca85492d8942359c172913f02d254a4286948529e61fb43ab84c301ea4d148fb81b091c3008ca62488f8d764b84a5781790af63774470888f0a8a52b2447c8e1290a1aec2bd86e7111e16142ee94af29fa5202470d4850d7615ec373888f25c223049ea8d6702f2377471681370de2374c7e148c1a95e23846ba88c1290a23844968f21069554de07d8d4c9e431bfc54989491882304420f94ff17fa1b6c6b78f212a4703ec4db5513a5c2539e1ae86dca9cb268c5b082db27592c6e5b38b151352539416d80fb163552d62f1804b04214fa658694ff161d31ce24f93da91c323041a588d18dba1aec970835c918352bc4608d75118231cc37f9485129235cc62088ed182253fc36b8bfc91831c143819485295e23046108c1f118e549a460c8c118e61c0ca42934126f6474c61f8c0f29fe1b5c5fd48c1a95e52141728c7327d205a4a9487050d764b84a5a952711c22344a6e88c0a96b318460689b3187a2dc4a7f94f309422fe43f686db0fc6544c61753e98e0a44fca71802323a631846068c3d183e53fca6286db17f131ce17295290e0a5214a5786bb02f215ec93594e3018e1b9ca3f8ddd01ea223c5b88c1f185e26cc2c286d1024a4ed4287849f27d1274e4e98c730a3626e29ded34525d206b2288c51118f614544df4fc385a231245648b691356309c62282cb024a199c7e1526b85ca05e41c0913f0af61aec373829d24d607649de83e98166169214ec57b0ae20a741f494b4925b05e42bd94af125a539ca8286b505e615cc23e9522aa6b149c28789a6911f15ec0bc888f0ae131de2988c76aa4f0b94a7181750dae549aa6ed4f30fde205420f8657233614346de83af0bc616c4a6e86332a661772a71c65729c5) (ReplayFast.packedGroup 6 0x1c546ed4ac7958e303c1de8ddb203e21b2563c8e90cb22704532c60d18b9270633c941324a21a6a3e8c7030fa124d63d38720924716d461f8c671cb21bd4607866529b921d62ce86f28fa30b9435f882300c24dec8e98c3f1cb2128460787d1083e0ef42d4892f0aa5211e33286348fe301843f8884726f6474c60b918b0b6a21d4a648c4b29562b246138b690402127c79f4875a8fe05e445548478fe20184460937b23a61c0c8c585b518622b4c423849f040221d44558b7305b61b4435488fb8f1652c417c4875893e05e443a947f181e2dcc1de82db0da24f6a460c0611a9522ae1c693110dea19f42cf48759cb21abc0bc857b29e652f489f801511551fc603086bf05ca1fc443a91d31cb2305c6238c27108e5552447c8030faa4f04aa384c290eb1fc417286bf00c2474c6a587031cb230fc6188c63181e211c3e844218da210823f8c2e500c205e48c0947f0fd30d948b74421824a1082331c49f0b6a4f6a14ec41f1181088616d83491651048680f8dda80c30184090834b1885048635c834b00c23604970870518a65534090948b2a9e0882090c34b00c21ae46c092e116d6048458c82db0e0a314caa68c0718a230a414e8c37083e23042d885b7189e108e33c85fc853b01841a58d810e0a314c14e954d0afe236c0bc84ab110215cc2cd843d002e4ef214ec34b00c2048458c86b91b024b845b58c19053a30dca3c89ac853b0d2c03081210e0a314caa688fb1b010486030834b0e0a314caa68121291646ac110c6db186e49ac60c412180c20d2c4d686b91b024b845b58c290a361b440928121097a554c637816929c504861a580610d7236049708b6b135a30a409286d10a360b943828c532a9a306424f829d186e223c2c38169084101861a587f100c20484110948b0846252461a8a930db607f4331857f10e9198e6028d73129235d41ee84a1077a107c9bc8801233e154c2c2801d077a107c10990768443048403087f10d720d2c110857f0dce198c21194d11292301461a85a11526107c00e8213184e31340fe858f20f91dbe9e793788443048403087f1084653444a48d75180a30d4250841f0ede0bac110476f8b6a2a4c61a8c4d184e2da42c787e88847048435c95128843537c2aa412185ca01843f88c47180a0484a4591ab186a305c110d1a90fa104863f889ab00c2301462382e5184e0484aa9954902d205e45b48c350da20494251913d2ab21fb462687e30b1e46a427b41218fe2018462382e5053a557a030c5812a7e1fc435c8d7325c201846b38c490242208c9db8c17186a128411041218b0254fc0308d570fe22b2410086b91ae64b845b488d71ace309c0908c1714ca556caae42219356336c95b8bf082430b6c2da849f0da21aa43c5933a80cb407c9bc40618d721604a9f8d7325c21fc45648061182e46ac9b082d12a4101863f885812a7e248c61a89ab1892236446a8ac905ca52f435c8d7325c22da46b385b509424adc16582d117e207ec30f834d298a17540b48801101604c48cf876f0ab2097c13284230842087c110806100ca04847e049238fe226ac6248ac905ca1ae46b992e116d205e4a459181184e4d8416582d11f4d1fc635c834b0dfe248c2bf86e71382198c3f894d1188230444a48ad5083e24d45918201158e21d636f834510e92b1e37f8ad5164608046208d6f0b42161c00e821320f924d662091ab25b124be97f844891831b4425191968fe31ae497094e712461ae41a589c123760b94853850d0fe22b3c60589b117ee0edc9f147f19382248c1a591bb2aa605e449782e5021e0c440fa8169235612f446087f11b79230649a88c0925f30ec2da892e9383248c2bf87050d7254fc6b988e51ace4b842da8b7113824edc6ab8c2f05b61b445328c3d0b0e128c41787e5093626ca532c57f02f212ac5ca8573234654e24e0d553235626cc0b48179185e238461e47158e2a2002491c9231dea29946d886ff1382310459189b7291a51e472f49c192463bd453286b925c227045b789b1163a51e461d49c18d724b844918ef514ca36c44e08cdb2a3e2b1c9f48b6129fe2684a3c8b5e958f2d9c4d48b1506922c6a4e0ca651b623bd449186b925c22704aab86dd068a2b1ca9a83752aa12b1ea728b0e9383300c5b38c25158e26a458a83bd0a1e3c82491cef514ca36c437f86b906960b94a4692e112462be436d89c095f316d436d951f125e12843e88af9126b18945f4492fa896300a491c6b9111e05a44918c0b185a30ec2878934924746a449784a10fa2248c4d1492f9806309449783bd093e4f646ed4ef59b62534477a88fa95f33f0c36b8be894cb36c435c8d75183a2ffc56192e116c62994588820105b6446460a8af9083e1e1c3c08807233e4de489983b718261b6c5f5511994ca35d46d888fa94cb1ae46ba92e11b622ffc60e834b05ca3bd460a94c3083e299436d8beb07ba44641db911a94cb29940b4888e9deb0a746d8c7050b0254fc60f89b30a4e36c46b388e50696122ca874db18e0a1604a9f86b91ae64b845b88d670b6a05e4a458c2f1366495c28786d1093e03d49da87d30fbe1c3424d82d90b0a36c477a554986b65522a68d48b29a1537620f94dc8b2702bc3fa8592a62f0bac98b88a6a56f18741dc852b28491fa63f492b6a4c3107c93054bd803e52f2aafcc17184e555428a89aaaabb))))) (q (q (q (ReplayFast.packedGroup 6 0x9290ec5bb0c9648742f252cd86ca0c2a95bc2e705d2009283ec3c920f9464e1769192a3fb01148fe52a3865a1ada935c4fd0d6d46b6059868ea34712c46a5519788f6124a8c9c2ef0049446623c8492a1f738142798e88a1233f0427990e09cc7398c848825b1c8d398e12182491cc543b687689b90a6631d2876c52d0a4a26fa853c49308f61a6a83ec10f20bd41de5dc838716e533be2c58ceea0df0c4c18882e306c931dea6b94cd18ee336282fd40106220b9c0124d0d996e107c6864a3994722c72681cd03162d3fa608783129fa7104c8cd4fc39cd6436c12090a09f5312d417786b69f4f15fc89a8025020e137a5dfc6b5067514a62948bbe9e7f55044f9858f13c9274e54a89d29e4327e477ac58713e1000e02b800296432c841a989b49cbf2dcc1a689b49caf2ea41c38b62979b2f2c2c78bcc84af095c12e8259048e38e26edc0e501ce1ada6dec6550dcd36c6177833a98df31bc84482491cad35fe2c092cc9a9715ec2b64d19aa9a49fc2bd843a9a070d546254cf387d643ea676c4b90add31be121825b1c752ca657f8b28910f16ec32a82770c8e31bc0bc857b110e0dfc37892a298df52142dd865504ee191c325847f1fa610ea601c09105592bfe1aa8afe97431c0489b4b6796ce144c5b3852d134d2d9e609852113492c9e6728a190a2a341a22ac4550dcd270e4e186fd138d2c6ea3182f896032fb45af812513412b5e3808c60958f05e42b949239742340c0928a14915716d431948a18c16351a444c8370db1209e250849f19d9207616d95268fdf0e348de44f78e022b42032c06510d9108624f86d1024a108427b81690fc206ac3ea90ec8ee7472c41347538942128c666434b801e22f214ec57f09bd05b64fd852119e501860b6834b053a01846b58d228dab505489e45558a3215522d4c1e323590a76381829c8aab14cc4f3429d8fde05b6030937b053a1b5417982f105b21ad42aa857f0b5205b428684df09ba03d408683af0ee61d4c4448975004a14d41e08ad68ee7155436a86b50afe05b428684df021a13742d4829d05ca0bc44c288a10a6a0f04593416d80c205b48f3476f8ede0be20b6c5a90ee605b42aa85b5053a1b5417582e505e61abc16c86b500c253248e98ac9186a39641008c0505f222ac20f8787083a201c1b09409220214ec5f8416d8b52155414e86d505d6208ca55877302da2b222d4c5a9053b0a74030937a8ea708049f99378883b54bc4b4429d8e060a721cfc633282a155a14ec555053a1b5417586af05b21ad40308773298e300c2bf82f90f0e201c9bc83af09ba14ec8e98bfb1cb20edc607429d8aaa16d436a82eb0d5e0b64030877323a630c45698b731cb21b44607816d053a30fa0b6c6d50d6a15fc16c85b50402207440c82eb05ca0bcc178806106960da40bc8573083a04d431994c70afe16d40c382f90f0e1e04403870d27824de41cf83af09c61374086854b06c208641fb8fe91f5205b43a987b726c641ba3b9c6d505ca2d9a36ac06126f6155458086d5158e15fc35e80610b6a31bc8f391d3159230d472c8201180a107c45584a916364e5ca648772915730d44558c270946248a637cac70b511dce0b4877298771adc43ec5c310f924fe3e984c291f705e41be46d580c24dec2aa88fb00c224fc8c586d50a1a16d42bf86bd158e043c188933d09be07d424e85d51002467c61d4c4f8a42281261dd18102d201848e98c351cb244f4602493f8b6a155447d806123162b1c030810f062246040bc831103ea0c341a286bd29da2da43628623127e17525a6c3c509c523ee5638061169a23ec8f34c2580960f845cac023042923ee0308555021e0c3435e88fb06c92b1e3818ac69637514c47c84a90afe1af49ac94a711f6417c0f884ff021a13748f194be958f155458d854f0d7a0184a768555172a12a458d857f0d7a0184563918b298e4dec8f391d30b6a39645699397181e08040b4841f0ee7302c3f688190ee5302e3ff878506020be407a86a52a86138a5cacb1b0a9e01845ca88aba3ce22ac8e94b9580c22b1c58d8b9526f5300e1008ad2972b2d9c2aa86bd00c216d48e98e5918622dcc60782db05392d9e030918a96c30e3498b4b29a98e2c8258dc55500c230fc580c1790d7a12ac9cb4ac78aaa1c0c5634af98a764ca2563c06126f601840878311230205e40b481f5061a1afc2da91e723a630fc72c8c0f083e2b1c2ea8801233e20343b9c7730aad2b1e3068c5d237a19e48ec860291f715fca5394bb09524ca427f905e91832c04400455580c215548f347f1877a28bc6ed45558aaa0d2c6b585550fdf0d2c0308c548aab1554564855511f623043f787f1104601849bd91d3231616d461a82010942248c17594a726b24c44a5e89ab29d213fc07d852d1b2a4dbc6bf492396d253243628f3e91f723043f787f11046155417286bf00c24dec8e985b51cb230d4602955509420ef436a94810ba603d44008311233e523c8c048c18aaa305a3f7c5550b53018462545558e0616a43f888c111f6128403088230696318c8e987050dea1bdc8de86650b0a464c0b4855512461fbc357881506f6099ca8548fb80c2208c61f47d18e0a34622d4c06115a601843f8882311821f443828c3f071a2c846318b7318ce080416d85a9278223ec40545a991d2128456385a90a462fec2458c0f083e) (ReplayFast.packedGroup 6 0x56ee32e85eaab7315fc27148838952220aadbc67325b953e60c795b09d8b063c0c48ec4a1d743ac2f99094a0c73404508851519c53f8662f8bb3070e2db212cc68729f21a2211fc2591fc208fc86d823721413f867f0824f047a42227f0d0630486414212ccfe104b2094c123904e9fc308fc11c824b212508fe8369059047e41ca7aec57d09c93b861db85d29d9b3b340c681891dc13b36766818f1fc13d2e7a58eaa9e8b3d1474f4f4d9d5e3d340c58f5c9ea73d240c58f589e973d6c0c58f4a9e8b3d140c58f52ab633b7c0c48ec89e9f3d84759818b1e9d18a631495b0ab6b063c0c68fe696a707e40fd8b528c53185c31186291a7156ce01e9486ab6356c46a086131a7556c6306861f1a8d56be3128d40ab5b090478055ab861220c2ad4c1eb045d04a671a840120f5037e06f8128ab4f376c08955a5a2d64bb2ad1c3772589568623e942c9e8305047a0559f8a9e05faacec1ef04f5566e16087c0ab2f0e8423583eeaa2700a40354f3388ee52826f1c0132b2d053e0a78f32917322e4a898de29e67071c73e8f331d0d0866025802507920862accc07d00f63b1a5bfc9cf195604945bf559780420f82acac02300420bd48f152c381a24b0aac9c65f0bc556460f4822cab1f03a4099558d807645e2ac5c03b023156264d381c914a1561e62689b703922982438c65110e119c623a8670ab0b10cc97855838aee377210cc04b043156061158210aaff170c30055498d6215bc2b983ab231151ee2bd927e95fb2bf4263545588fa10ea571cae312ea14944b8544995ce2bcc293897c95c714cc2968ae2a8830b8caa45439a26a13722c8c591015d19de23b86770c894d2e21c856ca4fb12d42835169a2d2140a822c04b1e793cde22b934a9d8316648d14ebb80b6530407480249b8717d42f890fc929b196433082d0923f06740bf46ad8c82247c7e6894d0d5a1b8c2b7494d8d2a190423f8fcd0506008c8d2843c923f38b400e491d83d608c2483c471287124160688059249d23c623583a107d907c613f827b03e21912463c1c324f922f6320868a917305340a08f36913f3b046e182491d7521c62dd864690bb19d434d484f8cea191a191c5771171003ea2488d70646003c381891c801f0c8c44f800f11e2217446b85dd233625342a0890501f642f42d6945486470c8c8cd90448647231c48f9045112e214409285dd0b0a1bdc1c288d70b0e1b4400782db06461e3c3c187d5288222f418a894d0a82241c9e585dd0b0a1bdc05888712426213c0ec9450a8cb4e9c9aa504591ae51944638125062a017402d805906c637ec7d782491f913e7e0fe876e918f247ca3d88511f3e225c1a588af28a622cc9a0854128b2231a7cfc8d70a36235c05885ad03b2016c7cf84f32089247e46b8703123d55f62e09304929b006400885410231247e48f88d7129a235c2ee858b11d955ee37f88d6a4ef15ec93b55798c8210f2abbc16b237d3edea39806086330f3c915431786320c5c7db5575896216642855573827604e471055718d660cfa9bec2dd0e193e5e29f937c9e6b017402d80591bee3ee47cb8255029a3e941848f34aadf200c40b93572a7a07d413382aaaadb19d43bb556b8da64d02ab4c1251f71559e35e86b7099a0c423bec2770ef95596982827715b54c1632a9304aac7195cab0c3cf28090e2e0de838aa94f04e4a534d7f813635fa563c57b158d4d069a088d69273198449c4fcd8c823f32992c65d2649226e05e889a99db15ec67653198cbe4c629a7c577269d557e0708132a70b008c9c251db80a6476aa53c1b5294d557601e91aeaab701248c28114aab3200c2ed55558cae2702aa9c04907bd463e8dc918f2419554633e80b6885710ac2b647d7894203e426187d72371553e0a38f7b1cd204ec7e25547808a01240d45483837e520aaa1c12f28e155060978506aa7304bc19f5535a32637a2a98c0c5014154862de83c90bc5165e2bd8596a91f523c2f55513829a04e46fc45978b2e02da83ec3db20f9543e25584af0309512e2bf944b0049542e32b8581128153fe0d881ad01c64dbaa79c049023150ae177818499df50ac6778d0aa9db16fca5d54e9804a05d4a6054e589660eb2a71d0811d2208ec85c4b2186aa2c82a04c20f2811537e1ac89b6851f09a414754dda0e63c7414590ca9d0f39f47098e871bc9535e20f9102a9a309a49f18b35966a18d287bc36720c520f63c5883d0db143ce1e484ad09c543a687490f30dde43daa66c4790b4933b60bb8ceca99312c435b54c78a9a140aa62c26906d952fe01f8072a97b46b4853521d8b761794a55921ca977195c2f254b583c60a02a58c6b303ca52d2700c2e50619051e0a38153027a3802979c01f25e552ae02585e29e7b0e8c0124e1d8d6617926f6ce1d1eba37b40a08f3ca94f036c0944e1d9c3a38040a68f9e9c3b04e409d8e1ca91f0f7c2de85e496af2d5c55a42718c6209c2a46c3a90875522e099833ea8f31aeca3186bb1bd254c21aac35506b225fa872d0e51d214c5e32581e3262d518e17186b6a75346242b947538ea64ea4669544b820e05d492b5409a2964adca045415a3261adaa04c10506194fce015806aa7d30d5458953e383f2482a9ecc33f277b03b435b4b57961209a45ab536189f645aa99dc5e50d660c2a98bc27b0c954b862f286b30b7a16fc18892d9820a)) (q (ReplayFast.packedGroup 6 0x4200dc6b90d7e0d9c5908d908023004406080bb1b0e28cc6b140118d2e1aac2fe8b550d2e1aec35c801100ba470c6cb8d990e4a364c2f789308023054c5aa86970efe0a543b487250036004496f47699aca36dc5948dbf1b3e368c6dc8315073611cc41c85f50ed1359635d86b91b3a24c664c862319211c96243923e82a71a5c35d86ab0d7e054c2fe8725045e57f43bfcd970492363a392c6bb0d7a005492f415396aa356435e86bf0cb60a14222848908be24c414a8d971aca00a43bf87250e36054ca798d709ab3356435f86b916420d9c35d8ed31b22368635f86b916420d9c12a8dae9aef1ae435f8367164235da6acc013059a35626cecd9d0be217cc6dd4d9d9b4217bc6ce4d59a2ba31ba0a9c6b90d7e01ac0a9825521612d565aa8dab1b6e36cc1ff84031b6a4b0c6ac4dab8d721afc03783671b5524c635d86bd055e24c45a14dab8d721afc5908dab1b5e100c6aa4b558d721afc1b38b5508121ae435f8b211b5d2d565aa8c6f8d721afc1b38b211aa92ca635c86bf06be2ca46d749318046005c4984b5587ee0b3403a400b80160fb253aca7520e6428411d8e6a94eb29d4124823d1c5129d682882551c750946128905904ba388a128c25104a6392218bc345062e0c6a518c96114ea03ec518489f913e2d546e782431b952d56124825b1df1227e78b95ad1bb1095e12b8c6f1f8518fea8d864f0d7239f4373919b0dba517c2a284e709f613fc8da962f1c6e1a6ca2b96372c764d84961890f1c9a0bdcaa58303061248a435b85bb0c7e0deca988215004e3da46f095871d0e227c0c78b54913f227c75b80db0272529c0c487369ed3157c0c04e87932603e451d4e4d8c9e1a6c33986dd022e0d7418a8d83050a58f4b204d839bc2243c7268d831d0e09047b44e879d0e3c02726ce4d0492096c7d692e51df1393672682431bee4b946e54e4d917239346e7818f12c1243e48794611c415906aa583432c7f52c4109563daa360e541c9954b1d9e16ec109563b8c9e466c71b869b28ae58e69618894ac6f032c23091189c6f193ca8d86b90dce11e406b91190af2168a707c23d049238da706ce0f202609247064e0f84aa08f4707562faa3639f46ba545f88f251ec2d15457a33639f433994570d7256a2a2bc4fb0a893786a2b8de11be209047b74f699e2e4b947e04e87a5ca3ee26f9c0ef02f937867b482431bc12256a2f8df3209e225273ed51b08f258bc8cd4df3a8be093c12a823d1c71302625184f4829f30240438a58827b39f4743814f1bbe04f46f9563597fa1bfc5f84077819e01dab19c0cf00e958c69a183dcab4311642ae95a0ac5f14f42d2562d802a008c1f1551b8cea57d4a8d86f288471ac42114f4d894203e42614227844e3d32b15c3cf11054eb616e93acac531a243794f698492096c7b456278cc2451a9e3c6b30bf93d0e9e38f42ac4b3b6c7ed818d1ea1413e124825b04aa413a9efc46b27bd49be9f1926f051d588e26c85eaac431a3c34d4f4b8be63a2a76ec18d1db93b8e7718f4a9c9b39742f98e389c4f39347138dc9050e373a713c2890516389ab0ec5b92c39587e32b869a9c7b16e430091c528e938ae71e823d1c55225644a8e22a4830e8423583fb088e49041f7524b89b20f8a41ac835249605ca726cdcd1c4a0a3472655e18b825782b0ec22d0c01586e2588574a62b197498a56198046008417a56178cba178ab0ac65b24fd21562be83d510aa4c92978c021096e05f49785613812a198406b82b0ac23584413989baac2300940bd94c0ac1f16ec010827705e64c14947838108fe05ec21d49118cbe0f6c48841d784ee075cb06c2af0192027ab05c5bf040a4c92b04c5990de5581e8b78e01008e57dab02c703184d580e3818701172d58063818b68a3d70a5c8f555fd8096085a5a4c5690b3d2abe5a481fb155d204e409831e95e307f40fc8af09b531a9417c48138e26204a6c5c7af0fcd055e6d4815502a2055c35c86bf06ce362c92a8d549b531ae435f960116421ae450195fd0d721af44ef84bf0d7e263c35d8a0b03fa0d9c35d86bd0d7e36a46c8804b042e008c1f2848907c55806aff86bd0e062752affc525135557f63828a18a49b493447855fb8b66472e8e585d2a5df106c8a0c0cb08be4bba7f2c59d25693cfe53d80fb146d3c8679f8f2114090e7e1cf841f22821a8c7f2439f883e0e7aafcc6550b82191aafbc27704f208522fbc6cf0bed57d632786752be157ce32b95f1ab7e1a6aaf7cab11a6957b62e095eb8cfe191aaf4c09105614aee35e92baabcf07f41a382db27e157961d485650885578e33293e4866b07ac19a55e18cfe17f2941c01525050cd619a822cabbf010405255dd88461aac3588679237a1b74aedc6032bb30cbca1455d785ce0c2aaeac65f041651d2ae9c65f0bc954d6a9a8024aba319fc379489188662242ae7c67f0bfd5736258948cab97089416f8320ab932b3462c82691765517eae3945f1c69571eae38241047641b2ae3d059049a424aae2d06f06cd37fe028805300ae37faae1c6e50359570635e85770dcd56fe92886f2aa631b9415654398afe50e201cc0392a6156f6021934485330a641684715894216d41de85d3083e1c52ad8c04909b946568c3849f23294ee625193b88ad715ac1c047278caa09dc1bf837b0d6603bc393864aa9f353e4ad8818d1fbd) (q (ReplayFast.packedGroup 6 0x3a5c05788c70e8a1ee48ef80071d3e070c279805303d205bc8fd8db3001105be0068e9901e2357cad485ed02e502be003816f1d3d001e0558e97000e0c740e58ea6800f3aac0578eb50bea02ac74b81c309e607a406c8173000e47ea0e5c0af0b0a0c543798394815f363c75180ab1d2e070c75584f3001a3a640f480d9039602bc8fd8229062a0c7474d8ea701a60e3c0ba81d0815f003474c8021003e01f403f8ea1015e3ab2114cd8f1d46072c0558e9703863aac27981e901b21cac8fd8141062a0c746e08e871d4d076e3208282815f11fc320828302f6110a006c0af1d3e076c00c9243001a11ec75a400d9d5602bc74f85f501563a5c06c80190576003405c8173016e0c7423c84771d4e3ac47569213106900360578e9f001a076e6c78ea2801b02ac74b80af1d3e003418e8ea71d5611cc0dd81e900f6014c39987f7057617d41ca86e90cde1a44776400d9d5611cc0558e97037607a403d80530e6a1ee4399870f015e3a7c2fa80d923b608a46c7800d03b63a8c1f78e9d07ee01a48aa8dc085773aac23980af1d3e17d40558e97037601ec0f480d900320c540b991fb09e6363c7588299a4a23a8a0b9ceab01563a5c06c8019017202dc23c84771d62240475640af99d63acc00c80af08d20a62057c0ab02d205cc0e58e97037601ec755805303d2036400c80af22e205bc4638eb109020a6614c80b682e74f1c2fe86b101e505be00f874281570fc405980ab1d4e0aec74f8e771b824aac75282471d6502ae15d8e9f00aa03a474c807b01d607a406c801f070a06f405581cb07121d541f88469090211fc39a8eab1d623ab43e3855102e60e841b5816f08510fc615d8e9f1d66090c1248ea31b6a37021c4c0ab01d23a640de807b03d20aec74f8055039602bc00c8469016e388c758925101a23a8c1208dc083bf18f435b41cb803202e490340ab81d23a640de838505763a7c07581e901b2006400f8eb503be02e405b847908ee3aac7588ead0bea1bbc2a880ab10421f14338883f02df18bc1618ea0815711e475884771d5a154405587550fea05bc2ca8187039645d474d41df9d6a03a474c81bd05763a7c02a807b03d2373c8f487b703be139c7558d5907e63aa41fb94bf1b6e37020efcdcf1d5604dc15d8e9f0bea01540748e9900f607a40de87330e1e0e1407680eb0026007c6af831503be08a435b8ea103b6363ca1f8e9d1d4616ecafb938885870df414142bb81d23a6403d80ed01d607a46af9267062a0ce419986b71d4e3a940de8eab00ae33ac6d685c11d6a0fc48eb84731d420aec39987a307110aee00980b922ba36ac6e041e9803e0b0c0f4822c8533035c0688d971d4507a614c8eb51d5607a416180d91abe0c541778d930bda17ec33f86811b5a37a407684b91d2e169c75889011d5a190415d8ea09b270b0c675c01f045d0a660f482c3003e199415f82b91d423a8c675822f25ba193c14c4ceb83d20afc75086430cca0b0c00f85fd045d07a6161801f045a3aac010801900260b0c0f48eb5057e3a848eb94b7058a3a9c1bb833901e612e415c8ea310f60a541888ceb1d5a110c6c9923a99d7008400c8013058607a475a82bf1d42475ca5b82c51d4e0ddc19c80f3096a12e474b838d062a3a6406c8ceb0b423ac2096cdbb025933ae2a884f3120219b467541e988f607a26ddd17311e10fc617780e906720df20f4c2c30032007c05b83f105063a8415982bd1d463a9c6da8dc11b763acc74e81e923890fc600c82c30042004c00f8d5f296e0fc41178dad8bf61ada1f8c0210032004ca5b83690586036400f80ed097203c425a8e9708863a6475683f10bda3aac1be883524ea3ac21f8c2310d1e0e34a1f94348587006474f82c31d6a11ec6d642bb87e20aec74f4ef988fe18f49c94eb79d46096c7594eaf85de4ef2743c059019e0b5caa8839484e30afc1384e7d81a201d273bc2491d6539362f98eaa9c6f170432085fe9c4711c47554dcf88e63aaa6dfc5ef1d5500260048ea107ea17b49cd4d9784b637023a1c3150459094e2b28e772bc907a6197825d1d4904ae0f4959104a604aa1f8c2b3057e3a8c75a80d708f648f2095c0cf045e457474b803f1d5217b43a18e9b1d660c549618eaf080a051475584ef025645cc1f842539d660ccc752917d007a094c74e47439d66457c6cb8e9c800f001400387429b7736ec0688dc09b7709547594db981d64ef26dbc4031d6536d602c80cf016d36ce03e82bd23d136b615a92431d4536ae12e8eb29b47478c9b44da19d4a0ccc74b4d9f89fe563a6cece9d1b33093c7514d97849e262c7514d9384ee00746c8c47d2bc9363e1218eb29b0f11447994d77a3ee3a6a6b2c98b1d35358e759823d24a63a726acc5f5073611cc1fa436fa6460dba65fc2a123f931de32c940698df02dc5aac479256914be63b90ed29b214d429789d49653011c08a4ae38e0626aa555cd6b18a928cea7c8f4694432dac1c38bb0943b41dc635497196d20e1c5d7496b95c651224a7c94f12d6288407d8a1c92d703dc07c8aaa929f25c44a780fd12d524c64ae870312cd1dfe1cd936280231dfc96180108eff356400886bd0d7e562c3bf4839997e34ea3bfc6b90d7e0d9c5908d7702ae36b2095c1b509de04aa008c01118dd1da635f86b906cd1c9635c86bf164100466d0801082a7012c1f24011a3ee) (ReplayFast.packedGroup 6 0x384a1147cb824a1f2a5adc6132a012d2616e82fe967705e489f4b37a37a19e436e832f0bfd2cc6ad4833e963740747d781411c75215e1ad92b2874f12a499484dd00920f841d3850710ae23e2552c2e328f12a86329914682e719440b9472f870a1cba54ec2df10552a66258931c9523080440187831b521752543c50f26052a0e2bf81b0848f08ec12a90ae8473091c11c4a79821a1364a544a758d2a1b9a538c4ff026d29ae35982ef05da4fec9154a3581ee03ec5274a31a8d2172c8c680150225289e16e8b1a8d0b1a143794a1b879a56ea479c60911e5285e024911d07c5284e00a801f0229283600f802329e24c541f149f98216041443e49d980924a4a4e8c30926dd262651889d101f203f44c449d193b203dc59b492f81fa3532485c4710b5613ac1f68d8b0a6d22861c786f6905f0e1c5fe47fd88da4dc23fdc047008606ba3fcc07f27bd1f9607390c4889f0edc3058a27089d1f8e32d95c08f7f4c3c10583f08c4f082c82f460f9dd2111c82045af80824c7a24dc0e302fd1126020809e881f15dc2be92271142103c224849b083e346c29e8cf0893715f4913840f0c4e15dc24d8d090a761efc4948d3714360724651890b2586386a24dc40f0a7a30ca224ccc70a7a32b2207d2270c4e135c2be85770a1a139c2d0840f195e331c65b84a30b0e27440e484491702126c3f187fd0b5d112665b89d103921ef459880f703aa3d7a207c40f23ce1504b1a440f9142139c3138577099215f428683f70892183c2a5840f18811f2e07b834902c254249e547bfa2ea210a3dec35b2361103e20f84a30f7e161c69685b707d61b34207855902d205ac5ee87bd1736049427c87e10fca205c31c826707020b6441747bd9d9e561c0ea883f2085103e1f587ed0f7a01a430c840e8f7f128c9dc87ed0fd61f8c3fd91b31a5a07242d7460f8a1a139c4fc8f211426128c9dc94772365112627388a10c4e13542be85770dca1124a0289f91e4228341db860e88931434a0287bf1a1a34941db84490b6a1f2c3ff86251dc11efe0e487f91a2216d41db80690c4a10443df85d28ff3107c2c387f922652286913862709aa15f42bb86e50a1a34c46618d171a92150429e8c9f142e168468281c90b0e128c2d787fd0fc646cc6a294051a7e07541db903e8bfb082c2fe462795422a9c2be8a710aee2a1c20f8a9109aa14342a0853d14d62a0c25185872266183c38287ed076e2a943f18a99092a46cc54e45fd8dca17f499f831083971afc0e586dc8c4312e425b914a8c2b1afc95b86b684a333bc69b424794ea091c128412b8256189c45086210c2a34e2450c6271142350211cca7504a2091411c8e349143173431388a0923f008c13d45d783fa175c180490188664a9a47bc65b18ed231e1bb8d5a9177007c0098214915b195413b82ae907f0eac22048358afa54fa410c64f103e012c95447f78fee42fc842823b1d291fde7078e4b04aa416a3fad057049238ca387c10b0e1d1f1e1de8f9e8f8b19d437a47a3a56e0c423b8c5e70d660c423a1c3bd0ba51cd61eb884a8e6716e4a81472f84ce0db22ebd3cf0bad1cae0fe93f08e1f082402e46718ce203e407d8a348ce329e407b8b3a813b0274338852d0a6633220f4c1e91e2e3bcc1438f0c8d032a8c07b8b5a8ce3027467c809d0a4e3332292c5251406277c28789ee8cdf0baca154147aa9e051c3378f3902aa37ea337c149027e3792292c52525aa2752292c5251159186e35d91288c1f107c49793b88bfb0f241ed84db20bd17ee2bc85958d7e1b9a239c3cb1eb90fce1e784e10d6248aa1f8c65f0bd10fbe2899302871307d49bc42bb8026041406342998caa09dc325427188664aba0afc20902220c420a3c1470296057c6eb425d81c6247a114c993136e0e1c4cc41e983d2431c145906c83d30a34144906083bf1a5c16a415988ae23dc9a2412b8c1e22ec30d8ca0800704ac6e080031d6d02bea1d818480bb0b94188400381ae000a003c55f02fd000e001812b000d000e7518eb3000602bc74f805d1d5617bc0068eb4815f3934001c12b1b82000c02e82491d3d000e0958dc10006357c124825504ba3a7c74e8ea5247a47140f08469065602bc6d18ea91d563f440ac8d64825703440958eb500b2481a0e8c03f22b904ae7598dbf02563a7c6c78d631d4504ae095939b23860742095c66500b2000c301812b007a078401285c30bf904ae33286031d663a740e8812b1b310746759806f1d3a39f475584731d520fec1cd83ef0f621dc40688ea11b3a077491e8477090e3ab4169828504e1072e18186b6838700f40394159828205646d041738b7617a20b7c133026213f495140af818235da055c40326c500660dc9390801b035c90340079b2e3aca001cd5f00423aac0068e9901de03c4001846908e611c42358eb51d623ab42b481df0885000e0018e9f000e3ac400c8d8f0531002623e8b488007001c7588009001a3a640558e9703d2036400c801f25d211e474d80b7036a03446e081410006139c2cf85691d5a01fc3974003800e3ac40068e991d5602ac74b81e901b21cac001807f07fa3ab47548569229d002600c80b9249d001e00f80071d3e1d0c0038e9f001202ac74b81c31d5613cc0068e9901e203bc0f480d91abe05bc8fd807d00fe3a84756837723ae014e32186b680133a9c75580d90156)))) (q (q (ReplayFast.packedGroup 6 0x2172446c5990a091ca6007888d263609cc25b426f878a2ff2018c03105160774044872904dd36e6007810b25b131ce007865520b609dc006864891db003c05882cd090a02da474cdb9026523961cd83be91bb082c32f933a91b7082c15848d78cb240fa466c49f15390d2e1a583109167043c98586b52b7122be087930b0d6a137a451c2411f71225e9a6806090a316cc63941238c1a048a409c577266d1eb67df8f748bbb383480c8e21047640921e6c90f031e227a1a5c6b509c502d632f92ba8163026c33082b080b7043cadc86b50619016632d8594801f55ac47486dd11ae0164472957b11da4afc46e805b119a42f438188e910a2003c1ad88af024a089479a405b86961b6c9a0405980b21c0447440598bba016446e86130d2202c41a5957b11da161437980b500b21a2402d88db079a125a02dc05911ba16cc2e68585068a0d2c38088e91f2e2334abd88ed0de6199437b838500b6225c7d088a31002202c3d6878b0bee482c45794531165016e1a2835b115e214409285f7044a204a02cc58506961c044748f97119a1a44058805b00b2511446d90bd10a2003c1ad82d7115e187c848812521f6090479a4607849a39122e9c5b30c0e174a8fdc279070134ee024951699331bec2074c95992a34ec3128c98992b18643068c94a3e31acc35a94290c01476eace864a97cf1c145f351b9a736229a8dbc67f1ba5217e32e83d50afa217a7a1c0f1018d13962bf84e49d8735b41184e2f8d76527c7174d6d8b7e07842f24af1871a1f12557caf1155d32867a19625031e06247614c939942188c6b6862d192532868db95af194146de30f8d6ca36706a40308184a35f45f499494670dca51d41f0517d87c60f7c32e9474872f1bcc1cb51759b4257da8b9cc3d1892161c617515f996e03f417f514797f21c045fd4ed180f201fc76845658aca11f4a464d218e06348289bc6dd0a8d183e3079048a25344d42715121870e2eda292cf8d2a69027604e85248f3f2d941a78c308ea312fc485438b837a0e2c1b5879f0ea205c25e3c701178d446e35b84b7897212dc01250ed94760d3c52f4a198d622862866c5830dcd431e0f0830d042d04b60dd812c85ab314c3118c66820304043d8412d89de04b2069c0d305a9431614c847f26092c9e89b8b26a163136408b5077a1f63a4a830c6550b9209d4323505b84ee47c282cc47f2af1415e0bd904f897203ca63fc5890b0e31fa821d1b70db140fe35e92649fef00746da498da2424334318911a92cb19c44b280fd13193f0e2779098815f02bc0d44fb780fa0acc8f44f9f81ae12627afc4e72262323428d89c49ebb01f403c8f0684cb483c1324bd38cbe2f4c98c93fa8e870ef4517874298fb44c44f78c7d0a6233e2492c60d12493d1e0c08ea89e7f0d4c4d54f398b6607f45a4c60d16913c360e483531e1916b60b591b90b5a53da79bc1c90a4e1f5a799cb1712fe07245144f178e0a307a786c0f7241a542477cc53126c920f641e920c9dc3321c8e94ed78e062eba1e6c3cd1b413ade8c980250b9223e275ad5b51dd2062476b4eb3949603dc4d0472f8cfe1bd439795f89d6316c44154ead88fe10ea755d14105612f4e5e985e29d531acc3588ea7825e03ca5e9d30f041a17aa585d3192a1929265858a4901fa2f4a59eca4114c20e1c51d498f931e3cfc07c80f71679263e4ef896701fa263a50cc0f310f91a063408a189d4b1bfc6084ddf9ec2377c12d8f549d473d84ab98fa29d4326dc74fc6ff135537ce6f9919102f93a7616e872a9d370b749f84e998d660bbca864e099fee3fbc1208e089d2f0cb42834b07979e291c07e8b069bbb12c42cc8ddd259e1412743c09902253a162cc88a085830b0415e90869a93352462342ffa74e0bfa73bd40b09fe4b3c9a94a219442315a726c6752c11388e35786b514cd383e0be857289eb128c2c784f49bf71c146624d1b99de346a651c5c1194534de5508d36881f15fc2074de587563be26ebc42f25e1373e82795c68cef193c33b4933848224ca657c0d7195d17ee33085fa8b530a6c2d441df81ae077a5a6c57d169937062e095ce9b7f02eca894dbb88ee3cda45ec47f1179241e2758906909f193c4274db78a764cba6dac577261936ae20c940e9b53065c24d4da18ca24aa26cec64f2b6d366603c9598884314542104d9780b255726c9c2ef27b1363e32d8b389a334b6c68c4c87a57e2702499c2c71265320635f946298f331e4643858b190135de02391ae9acb044c08b8049269d037e0dd80de800f038c0cf80068eff0fec3bf4d63838a1bbc9e44d5f821a041c43e4cc98b6618242898cc89ab30e3c8de4d499362072452d43a78a7a0e9c36f4d458af63eda69fc65b257534deb1380609a631b3cae54d2d8b364ad2692c57f11053326664918684c7185c112826283e708ac0f9482d85be20b268bd41d027934461f58e849a1b09cc1c04d058952140a678c6610dcd33ae1de930319934e843ec4cc78c32089485a4cc38956109c9404cb781fa131a5a4c5d5279e2d22657c47b258132b619d81308b2f02dc2cd92ac886f165c21b80b696a307e40fd8b50994719fc96e864d0caa450a64fc6b92b9a1ada63bc5c10b8a0a0a63ac0eb05e92756105906e93a70f34915451193a6144463a89d50a3e33225fec57d09b9285e26c8a1697bb01249254b818a0e) (q (ReplayFast.packedGroup 6 0x4d5e5f68b0d17e21f2c4d050218b3e228219acd3f00b215f45d283350f7a135c9ae43359ab24d4c5f794c314961af45fa8335095224740ea8b5f044a2fa45fb8bf11342107c0e49020866b2d7c19a84a317d94d4e1c787c4a697161c2519198a6931c0c4df46d582d6128c36a4c9185b623ca2acc61719210dc620f84a302d60dc42ac48979a7e1af42bf8896a68b15dc02c46d58daa4ec29a0c5990ded451e8a38e0c8f97072428d87ca84b3096437a533f90022034a9e5337895230ea997c0f30e6a0092994c3031b454c8e4938e0e8697138c1a5931d895e12b4104820300494c6e6f18da2a62b19fc37c530f831a20ca986d16b042d06be0c281ae89cb138c98684e491f70bac1c688fb2aad4c36254854aa60b043c70052f1ab2a0f82974c67f04fd4b8606482d6a253043c894515f83fa2c32894c6b511a131b64c08c6ca1f7127c3b94d4594260c425bdc17f093622ec02e42ff97d6481c17f8bf317e2326c35c951121f62c346a28be90cb234dc6438a4b17ea03f40fe860d26ae202440587db0f162dea6a2c3bd1a8a292c65b87d9100e07f42ec86a522bd43ee9038bf317e2326ca8882ff1a8a292c89490fb0cb254fc643857917ea2fbc30691a70fb2201c9ab81f522de0d6c5af82331342075411281c9204943ee64d82ff240e2fcc5f895111a8a292c8948be921f62afc0fd951b0fe22fda894c0f9134143ee5f482ff240e2fcc64d8d450cb644a46438bed00122fd424f89c117ed351635c8d3721f63514a3d50fba1f62fa296ec67525b935163278d44a5bb1bcc96dcb550b3d44a617286b90cb6585464385830b32393425893110d6e46344b4400f801e44a288dc00f223512de00784b6a5b3003caf84a19801e2862292c00f0a4938be0078e2e9d6f003c75b4d77801e35da5e9c00f17a52c2e0078b0a9d33003c74c4d5f801e357a21bc00f086d29e60078a788c4f003c31345fd801e17f2535c00f14d51e8e00787a28c43003c31047bf801e1efa506c00f14191f9600787e490fb003c43e4c3b801e30ea4fcc00f13f118560078614a537003c94d51e1801e47826d1c00f1b4541160079044801b003c0064c6f801e31ba96ac00f2c214b060079414a57f003c98752b7801e5552956c00f2be508660078218a557003ca1c49bb801e26ea954c00f2aa14a8e00794e8a523003c970528b801e512a79ec00f1e7949d60079408954b003c5524fa7801e3e9a939c00f256d41f6007907ca0bf003c82f5193801e464a245c00f091549c600794b6a4cf003ca60487f801e21fa932c00f28f9497e0079314a493003c9245251801e4fea927c00f270948fe007923ea497003c928514b801e452a05bc00f016d00960078024a26b003c89a5139801e44e26b0c67504ee3582004c675260a09dc35992a70702002437945638ac64a9a73bc65b190d37ce40785f69bcb205c4074d619c1a1bca64fc64f190d260607e80f913012a562e38f8c908f19842ca48299f424c1217fc829240e0bfc64d8d2d0d7235842bc8a950962166472696090dee504c42385751bca10f464f850b00424e326b0c82905fe377454acef11935270630686d6908f05f425c8df290532fac9038c9b05fe15ecb0a8ba517e62a5473b865928da20a42cc86f71142502c19886dc9053003c32c8abf17da2fdc58689c1093e16d413482dd17ea3584366838510521bd440a88469cef1ae477884b10b32582476086f711425064948940a952b003c17f8ba5240e326c2bd8bf317e258543278e4d248624044e08be9161a2fb45fa8a95077a0b7424f86cd0b664f6a6eec5991bb9165e007848d0b2d240632c8675086607c44804ddd9cee3772921c6bf26991dce2d986cd0ee53226198813696934b142b84889928a222217fcbeb05fe2e945f78bf114963cdc4d043358b660b7c36782250c1a4664a99924485ff326c35c8335240e1964a369627174a2fcc5f7800f161a2afc10089c105ba2d244d0852705fd2d2664489bf0b6603ec5a442ff894203ec17f8cbaa4631acc173827b109d484e2db93d68cef589c00880b127fa078c141800f2c4e1aac33b9230a41f194caf5520797f21c145f851658cc2026c1574335866a2fa28a3c1f10c0a567219acbeb19360cd45f990fbaa362fbc2a98bf69c1b4a9c706884e994747441564c9b97f61c0c5f84c97801e57d2645c00f2b7d0cd619a8be8927f03d449f433597de2fcc8a3833517d6154e20f83bd0942466c286886d0fb21f4c40a919f115654cc2a94335866a326c3828c8a8ba7107c1de87152a664d2219ac3350d6218142e9867f194617fa2e9cbe917d60cd48a3849d17e60ef42e98c972336143487d84c08ba7174c5f74c83803e534a302d48d0aca4ab219ad1470c0a170419a460597d22fac8a38bf3077a18148b28c828c0b2fbc8a38bf30ba70ef42e943358d721adc33f8605066a1bd28b2cc972336143443690fb8fb2201c09145d3a336143443687d9100e174c5fa464d8b8219fc3264d61974a2c345fa8d6117d942f60079585263a10cc32783770c9212348b24adb84ee2b6c14c427184e20ddcac242718ca610cc13886490b824a2a448d31d11221ac42bc843304e2568c2b85091801e12dc9a580249f7f1adc7d0c00f24e53e5e33f957c9eeb15e49384f5f877a2faa79ac0090c8938362e3945498fb3d7c63e485d8c9e) (ReplayFast.packedGroup 6 0x7d4966906f0fd20b9c6c781a700b12aa60fe81fb15512ae630b86c515fe1b6441b87830da6462c6b581fd15712776a1d811492cb2ffc20f8c148ce3259433889dc85f7462c17d89aaac830b7c582563d8df63042b1dc54722094a4632f85e50d664a42636c98118da28aa1c1c091016d0b0e161838285f70b6c17d5291aa524a426a7c54b22091efea0087bf07e21acc0af46278cbe548498c85eb07b6189a64acd4f188515662ac8c9489eb1b2427a425388fa094a92fd50324bd41f683e9554ac5f171465953cd86924f32999c57b2665540e2de95029da301ec7684b4d895a2d3253cc4cd14f11fe602b87f899871af46614a0d802a2832129c3a904a5075e32a81d6a43b194490e5275a4ea5652b12c0492541379e0878de6ac23005c04c8049246d57e688f912707fa3a4aafad1131cea0ff488755cb8d6a0c14ae553fda7be10f408e93fcabe7478cad6c04907c9417e2be884690ff0f441e094010d7e56b482f84d310fd2de61dc8b78a7b321f49ec55f182763f5aaf5c5c31f19579689d9504ab972d34ae555cf89462a72ae5c2e726ba1cd4939528d89522e049964f438dca1adc6ed8f428aab4a3435b416d8aaa05b2ae3c2071a89555608788b32b72083caaa4359869e0d624cbc02322710d661ac8996ab7f14ec68242d58e020b52743d2cb0d6d1e4e3808b1e872f11e423d839688e70f2c2be86610f2611cc9a884ad095e3a1c91b51f18a764cb27eec3cf16ed3d16104808f056123761b288dc93cf1abc8f846098c12279a76ecf3b24553b167a28ec51dba3f72adbc1e31a892e2e3608b8aab6b1acc17382e92b634944915505785e6415aad7c30d2b5b0f441e09272ab4714ec2548b8115f125a62588ced12d1566635a82e9284556561858313021649caac2cdb9062155f66dc9273061955ee1b28e00932b0d3c5ba496d92da26526b1c4751ac517fe33c85fe96530c2c18688bb165155e65ea8521133935161738d44a9f753ec89c556b8e0628f2aaec3bd18212e2e36186c51715544e04395129a4f1c0c6934a8b8e062a2aa2bd457055555561039134915f15fc08790f3115e137c257914aaaa34f7c99e554f8cc240faa9fc5b9293d54d61e482e726b94cde35e9336aa6743e42018e68aa2f107c13480871e11544e07c8002aa2312d48a5550d809204525cdc6fb0e062e6aa30c6bb0bbe51825a0c6c30d822d0201cd255007206c2a84c6c30d8230aaa81c3c72c2d54060648448a9ef21c494794e98d0610ea9c6c38d26b24e6c9c654d99bb604529dcc043008e06c230bc987244e4ee495b8616a9a7009495f8f8ca9830cc437b46178e06185c62254b7a5a25064b0454b1896a5502a54ca3328214ef61e493bca93f0f54b0b52d18b324b42a44c4b70ad94606071918091b7197c46d4b0b8cbe2c2aa3ec6b30d621aecaaf8b30a8f3035c16953bd8b720f6c9de4627a6ba189aa3bceab0bd5519e35d85bb1f51518e92892bf0bc5518626586b6a8bf462400e54578f9e0ab2a29c3db257d50fe359943ea8971aec95f8da3245551260e194bf0bd551168a585bd154950fea5885e4890b123424280b6a87746346ed5439a3fa06c2a1ac6330cca1bd2a15d18d1f5150561e08fa6a81712dc2ba54098046005c10a54078952142a9fec32308fa4f7a9fdca312b4d18b626f841309c51566311862d0ab107c60f88648a7bf12ac2bb8e0f01c615ca9ecd1350d6d4f5e3818aaea7971af425586b6a7934d9401253bd8d7a44d496053b98da6188c5554487890e123c05b53a1802a082418893938082363a9c8d41323cd493e00b924ea71b0b8c1a19385ab1e38b2924d36524914d76088935ca6e30aac19a82aca6d336e40d85365ab62137a67dc6e50d35313e6278cfb0a6627c2627c519189d47ce25591f299ef038c0c14a018e0634a24f6c9ed19ee148450049ed8a6614644f6535d821200929abd58f06854b761c69488a46b08ac300504f82ee413a8f9c6bd084e48d2690c7011a41364e6c9948aa2bf12cc61d514781c604527d9c2411c093e56172870f264205d44144c7b97e60bfc5a74bf798f216242c78c7a97e71bec17f91f2974b026c2c081ac96bf1964a36482f96be20bc5d2437185be09a41b84be98b0e46621a9c2ad22d60cd60218216850307bc14042ff9936481c17f833506a60e348de87c5276e0bac1c686bd2aae12ac767918d02662c06ad48342957f3e041a1435399360bfc55f94ad0a7a0bfc903833506a62afe17f9207066a326c5f488970d7a15dca3982e5198620d418881d5074e4a5c55f8bf317e22c044d08a4b03f607247ca4be999360bfc9db8335240e0bfc5f48353912e0d4a5f4cbe9066a326c90382ff0d7a0b9444b8b7b25ba46049cb805d099a466a5f4cc9b05fe4edc903833505fe196c64382330d7a51cc2be8d61298604dc5f78bf516be2fdc5808be9044a107c7d9435396be4d5c5254335a40e326c19a954b17e6546c1a94b0d9bc6003a1a9d147174a2c345fa915f17ee268416e860d06a64fc28a3c679237a1b747d2c32f0c050cd65f98335240e0bfc35e914709563a1466181371ab224745fa8b5f16022afc11281fb1f49451e79c8c9b276e0bfa79cc8a1071e5292759c6750c9e451a19ac2ff240e326c32d8d3f17e6321c19a857700b23aca19ac65b1a7e0cd46438eb3974a2c345fa8eb31e71))) (q (ReplayFast.packedGroup 6 0x282c4e786d512f91dce3828cf917b62e646918d0b1a560b7c251877290eb1a0c43a44318d6649cc21892ae99cb54ec2b74ca7877a3392128ccef04a2346c2c38d088287050c82549c78a4214cc65349bfab2a080c104957c937b26f44e38589137d3e3e10592909d233e3caf88e90a1e7508c0109168883b10740108440a19f1a647cf508fa66a082c35995d2994332846e24f418482437a751cea3029a3d027adc6bf0d6e3e34a8841bfa90606fc89290ce879b0f346f04aa7954e3d267718dc507fa3b340018f5b03163d226f4cde922be00927adcf5907fa3d6a834c5c111f1113e043844ea0ab16e4a3e4fe38bce1dc42df85bd1b713f1e2bf858107b9271607989c5033637b27dacc8901e53db6ab98e049d8b195c2df85e8878b0f142484ca1994208ec7624247848e41e218ece05063a39227a5cfe322092e8e5cc8705174531f602583e08a2f145c63e43598e020d6276fd27321e5145e89885169d1715f42334e799cf217c42f990fe9cf342642f790a29c9739e472085ef1c952df6644938496f32de45be4e839f42191a718c2251d8924568258e9102823f5a303c607122a38c412090688c0f423c30390549d030124a6c43e380920f8a3d6ce8104821eb2740cf6d02763ed24e2d349138939e62f88f4a9cab0ff485a451f8812147a728c04722d61adc6bb85bd0429393e05d80c11dbd0c6e22988a8862f0c5c18d8fc7063a427a5cacb9507c5323e010801702292bae8c38aea8aab1afc07a83050aa931fe35f82e52235263672a898d0a3f0ff428f4c79852a45fa5fbcbf718f231fc64746319caa18c41fd8e508c63393c74086311cf139467418e8b0c62394272ace8f1caa18c474a50cf837e524a7f1cfe31cd5280e35894fa8a3f44ac8918631219d145e28f85310a2e27ba28fca030a3e33e2894d40f03860c4a884c3d509210eb635983aca1e74d7418650cb999a04945c34a2f877228bca0650c9a6aa127c36882df2425419e185830d008e456a82fd0ff214617cc8844f5f845e0cfa795d44d041658941894855a57e464c47c400f90aa0f542be865d21e648dc021800f2c16491a1a8c4ab06a20e8c2b94deba6ce21f49604de7980a0ef460b4bf3a542454a5e5c8231d092236258888c977b1a8c2624acd841619841888acd0d66536a566c20b06221e8c359893895730edc7af48ab8cbe1aeca2d481da47e57a405b470ba5f222ac97b82bf0e1514765de851d17951efe10187a28bfb0f54409452d8bfa082c3df933521e60f6c939447385e209cc1b0c49b07010d4625593a90645027e1a889b1013e14cc623835186a2264c04f83510a662da21a8c36106a2454c04f436186a24a8404f435195c60d4404f85330a6a14841b086170da62b245f88c2720be4a7c2bf8577180a295461a8087083e261c8f383191fca387c8338f2a86a3027c29a8bf30a42261c29983510d7a0d8428686170da62b248f38d6b184e3f94254929f180a37ac61a843f083e11cc40e8b170a5a2b245d7828104d20d94864452d9bd612a435e82e516f64e5a239cac900c2379c8659527162d0d86571809f0a5a1b4c6c4809f0a6614d4290835106c21afc28686d3184e2fc4254929f180a479c8e98deb0cb6321c7f28c35188a10fc20f8365123a2ae21b0cae3013e14b43698d89013e14cc29a85210da60d8457f8acd0a1a185c3698c2717e211cc60291e723a637ac7f28c35087e535a566c09f159a4b1c369850d2252454a963c6d3013e14345669129254314b42998c16a25315fc087912909bd2b365668ae2a2a757fc4d24acd813e14b42998c17013e14cc29a85210afe417c56650cb85b65902566c09f0a662b3282fcc272c562fc2566c617162e579c62149d5808e245a362c6c52899027e04f937485cf016c173490d83fa4db204fc09f2c01237617c86a10db122260e48ac88edb16e447c46c5aa6a0c2a131c54d2845053e1658ac481634d6c8a980b080b7016c1e49274813f261c0a7809f0c2e098a2fbc2df06490beeae382e522de3804486913e84c70d3c57186c50db2195c41d88110eda1b4c3818bf100d2479c95b8c450b6e17dc1318665058e1a6a0a7c09f0da60d9417d88dd11120d3c30b814f28222b8c1a786d306ca075481b81c9182e03e47bf91e714264adc11894ce921b083c8a3414f9fba558c244820f0e7602944868f1d029e2b32444c20b13aa51348b7830b2a6a22227f4c3c924e5237617d861711b928d66c68a3513492376369834f23161b1436c88370f0650449e68ae285f70d3c3698365013e0bec46e80611fd252d410386172196587439d90a1044a57227f4c6570da60d9499d4965821a041c95f42fb85f6018430b86c515fe1b6441b87830da61c0c8c58ac927c62eba17dc6d3013e305430b8aff06ca4f542bd858105f6153488242fb8c2e1b1457f86d9106e1e0c04f86d306ca2f4c01084412206259438182fa982b15fc9ea4ab9844a426a444d06f1a8a4e4c95042e79fd2043c02d804b258d027e6b5809f0d8a185c1a786d9106e200c9e0870303f62b2204fcab911121b1436983650c2e0d3c36c883710064f040fa906f061645bc1738d8f00824a8460a905f013d305632d82cd1c460aaa444cab90d8a1b4c1b28617069e1b6460a883710064f040fa8fe916be07ec56188891581305630b86d30d8a1b6441b88032782) (q (ReplayFast.packedGroup 6 0x4664a3785b30b9e1dcc6a3432585be34ac67c82250b6617e419284f323311f463e88d0a8fd70eb43f594310b662a745c78b932aee2e623afc3ad0ea6338c66c8a7b170e33345f48cd28e272f9c5ed4359992e10c45d082e90862325c366862922b634841ac8b8b0db220dc66b8713151616cc3af8a9d2ad51d7e250849f14f91c4e5c586d9106e1fac38088270e262a745cb8b912aee2e32389c5b314011b3e1b2963a8d9b082c73d45d3844a55a2276cc3f14be0eb42e9443185d21954ae082e9086213b4354c97317722dcc52f83ad189630fc2e9cc5d186216cc9a544ed89da174a2fec5330a32266a276d6010e060d3c5c585fd175e0b7c61a8c4514aa309c2d9822509461aa48cc871309da0c922fec34f0c461b6441b8baf186a311461385b32b9d174e1748431155516b61b285171a9d10c610583650b5a0c2a1d6c3ad171e1b345cf43ad8d9e1b4468043718c1a174a174c3ad05d2474c46b90ec85d30eb41b88901013e474c54b8d2d1182027c17486b50aee383c3af8926875b0dc417483ad11a20c0c183820f0862003c8e993d50af2060c7ff400f8bfa003a468c65d1c390eb635f83710d6a247446885611202027c8e983ad060e0c0cada89470a86397c5ea43ad8cae0ba4ae0892922963fa41d6490186e248c48e948d186e239ec468890119eb03d467a490186ca0c4a468c6b323a6195c7f485e88b5b3fa40b9437186e216b446891d31182027c480901091a316b446880f523a6350c67ac09f18962dcc62e8c31177230848648c6295d3194476145ad91a2474c2d688d70ebf4a5caef8eb9136916b6468837102220424888809e86e3474c1b890ed06e2474c46880f5152e2ba404f8489128e30fc6c491a70fa61f748cf875f1896297c2d68bb895d316ec4278a1304f52a5e67a91d286e3474c35f88d706e1282e30b86d9106e200c0fd8ee72782349a4bac48f108a106a4b9ca0b1a1e2f840b58a968a4305b40fd85210a6614644b9452192ea148457452f7a0323eac0a08e34a1db34bc876483983f620e497b5347a68e4ec241ccee7107143b604f88c09fff12244a38543296a1ceca6d90ed013e30fc5698bb918c605ac7ff54db813e4274a6bcb73044a3172a67c50f173123066c48ad315562dcc62e8c3117720b7c36785b311823b9a7bdc0d7092537ee95f95b09a8719d4438938729da09ea655c50f19552fa62d98be8998f0fac6634d2fa2ee217267ac6bf06e344ac04f837099cf143c5404bd583aa3c6c84e8f7b206a063c51d822514b12a8e5518705151d2bce6fd8cb4938f18346a146d58daa2bca4cec16d0e0627fc9e08801101a271c4ce897513964ec44f949c7938e14845748bd52762339a4ffccf50a4227fa36accf917b6342c6978a8f0daa32d2a49c111266d51f60c295189e9b01648e946638da2198a43fd33d102621fc2a54bb190fa559a599cc351356295460b8c4316663d323ebcc95135a30dc52b8bb10fae3062865c7051365277e86589dea1f734ac87d8cf89baf323c5098dd6a89b0ec42f454319536340468a95771a55508e52f89b501f23082a06d34d23a54f7e29d84a92b5e1382653cca719894f76621870518a54f369fe8ab727bd4ea6a7b83a3251d4e4e38289aa9d073a0ca74864aa70b284c24d536d98aa26d45b98c5d181e30845dc8c3f18960ef42d986cf05be128429393daa6ab0bfc2a681bea69312d48c852afa55e26d27a9ca7111413b367668f5300054cee2bd817907025524139911aa52339ec9488060a5f3303c1de8d88a5ef17649bc85b31a8548ce2d9849f27b93ae60ea8ad314be2dcc6078c3119de021c9194dc78006371c09d8eb886e32b4c52f8b73181e30c45dc8c3f06e2318a963cee308063712957cad314be303ca898c20a543016432d81a7056149ee94191e30b9533f61c78258973b49ecaad4a0b9a46343c67e8a0b11c22e7294dc6470c92171c21d4f99896a140410d86f69c23075c02088ac917322e47aa8e1102763e6293dc3c926b9484e26d86e68763478c1d8516997e61b4c381937b1b122aac60285b50e85412e2a3841aa0231b4c3818d891556309c6f38cc999923112805c41b1c8706fc17f4dd78b96390a0a1d105228e419c0ea90110286412c0c5895299ff4a6c323455d8aba1bca670d455201532f66eb85cb29910fbe65e8cff07de33828afc59f2c51456e3808bb6a2a70e3c37a4ddd8aee3772759c6751c9a3aca895c6751d673acc37951258ca640fa4b8c971189919ce3399430a247182c737449b893644fa888cfa1279533be4da8cef14bd31c664e8c71083e3212886c1792a09442e9699504a1ff45fc7b650098dca137c35a83109edb0e541bd4ea387824d721f1c4d907c539ce4938db49cdf3a8c7b68df08e732fdc39c499fabea267c73684032215267e20483fb1cdd0f8e64783e28e733e1481d90090e7239ca203d0ff080e267a87fd10b1cda10048864fe987b63fa2684d2d314e20c8a203c40707f239ba0aeca21077234220a5d27b08cd050e0a1814b02ba3e8a48fce13123e40ba852d159013917c62f885ef21490eb635a83aca063127cafd4e57855e069c2ca4b83876e2e0a68dd60d0555342672b8c22863715bc18d857499df072462541439fae050c882491f87fa40c2218c2e524e6247c218499f9ce20ff4888497d942a259c4f789f7133e) (ReplayFast.packedGroup 6 0x48c1b282e50d7e45bc700804703c61f9448b86b71ca216ec8c0449ba2763e04282431d86c255ea17dc31d1ce9050e09182e50d7e050c17d92cd02f215ec1c091830ff6446c25b8ac70c8634dc99d8b3a85f7158c8e98e7723a60bec24d85590ad7123c637449b8ad6126c04f86ce8ad7158c0a1857700b2203c101849b013e0bec09183651c02209c72f81d50c5233bc81b456385f6158c09182e506ca2ca22b1c14305f6330c407449b85f6050c09182e50d7e126c990865502f63dd42b182090ad5158e708805c8937050c35f8f750936193c8e9449b8246050c17d880f117615848e282e50d7e57042b5804723a64d343e28c8710ba4674808849b0ac60e0224dc377093515ae09182e50d7e57dc7d0856b0c9510c62bc926c85f70bec32b91d285f7048c0a1880f041610c4ae0836505f510c609182e50d7e050c40786210b761ada192c62718cd050e09182e50d7e050c96681f508620c942d6809f23a6396469f892906ca04dc2a3809d1cbe44047008fc50fd203d45bf89230fe2277a3f4ccb91a1e107c69e45ad8406048c38782e50d7e4c840ba80251f422adc14c432582460c940a14473883611ca218c12305ca050c966820b064b474c697806082871ddc091832523a6235c21882e506c216b442887e9008e0c242d48295013e0b941b095910a8e027472f90d9213a3c6c121814290ff36249bd9481155510c619291d311ae10c4428c12323a60c9446b82e50eee4e1441ccd2f23a51b3e72f86ce8b5b048c1b2960688e7070c1f7c2ff128e150ca41432582460fbc2d6877708e6209c192858300b10c9609182e50eee16b4407830907de3e5c04f8473104e1afc19295f31cbe1b3c2a3809d18aa43c430f8ca6904f0b9435f815f02124f62192c6bf0cbe082c2dc83251bb6513240fd33f278116b61f7812305ca1ddc1b085ad13aa203e3f481228b5b048c2d687e88eef55ec09145ad8246471417286bf0b72081c35b8dc1227644fa276c48f25510b5e16b945685d3027c62e82e918cd126e52f8c5d1c622dca174cc6316e60ba46078c63083e30fa1f7c12305ca0d948b78e0106c20fbc24d820b04ee027c72f84870ab216b2003c37d000e1bda24dc12306ca45bc1728e0106c2078c0238917093619d43bb914f22e90fbe09183651c020b941b083ef22de13b410582770c52027c72f94d7214113b6091836522de38041728361008e245c0f1849b09da194435f91751d464332276c1e3008e2e748ba412389da048c3f5cb5f23a51efe1e395ba857745ac95e40c78ff6031a0bbc57b02ee0aea341c683016d198e16f83bd0cc51d7e35f820304120c0c88d44ed82461d7c276857b1e991b5e3df80248cff1954a2d44ed8ebe048c5e587eb09da1b5c33f8547013a0d9404f8e5f29ea31546078ad3077a07ec87890712812054a33fc75f0cfe048a36bc75f02461afc2bd940c8cff043c661887e89db1b5c3f5809f0cfe13b23f5c1230ebe0d9417387eb0dae2f2c46046d782460d94173875f0af64f545e586d68fd7048c3af857b0d7e503404f47d1938e34f23b9d3471071028605093990ee51e7e32d881c8ee7010c459437197922f8c5e88bd917c20dc45f2405ba0fa016c4579555060651823afd1d31ab21c4c091809f23a62d7c3b983650ebe4db23b9c12306ca474c3af8713013e4adc93a83ef0046008400b8dfb0a5e15348948e5f06ca39a484e824922091d7e69f82e68d9f027436746d78a8e027472f8c6706ca0b4456982cb21b1048e0918e850dad1d4eadb82828e274d4c8e946d7a3a606041b29353013e397c5dc8a5f03aa33bc7ef816b187d1b3665a8ca50a4e273a362d5ad02a60c42354cd151422338c54d8f371a55189e1658ad28bfb082c31345cf8bfa55e2296c6b3143113b643887772b2238da091c1231ab2474a1d6cdad0de90ba69ff8de516b5048e09182e9013e2dca174c2e902460eb404f852d0bf6312c2e7897309da2ee22e7c2e902460eb42968cf5159914b604f843118aa30846078c4b18ba30c42968c628b2f127c28786d68a5b127c28789c088630d9479543598c1a0d621d6c2e923a601642bb83ad064a1aa21f7c2310e76575a1d6c123013d0d662da956f1be50c96296820b06ca1b12091c2e908620c941ac859707de1f141c285cf17722dcc1d682df155653d43898753077a418c2d9812310021e34698860d0d9a472a3a9ccab19691c4e53283ad29ea303c97c89450f1e317416f85b31a624f6c366c49f0f3d173e1748359064a10c42cb901107df082c40f435985d20c9421886cd0c520d641d683ef0e261d4c3af85cf170d1d7e2fd82df164e335c3828af31a5633e41de90308ea74c1c66f471387de0d641d682e9064a10c43668ba30bf60b7c66b87130ea6351c6838ca710a11d4e3828af31a5648cc67c47139a461c146a043ef8e260d662188ba12c060d3c8ad8b8b05d210c419286cd0c52335c2fd86d9106e1f543808d21128a0fbc65485b311990c9621882e9192e1b3431483590e2625cc3af83250ea6339c54747538ebe173c59383ad0ea61fac40787d10e0a34ac67c85b3044a466427585f88b9f533c5c743258e261d7c3a98325068a2a8c5d183ad05be173c6998d2b21f616cc0fa870d127e0c4a192caa30fd61e3c4078ba3075a18a43e883250b9f173c3828d068b9f0eb43e8816b0b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa21b0c599111a53048d8433d8b325824a0c817d2c350ba6a228f47154907ae0a9812305c61afc47c8ddd03d646c418881e71e8e0ba402c88d7067a368c996433d9fca23e40f384a90a760f94198850b09261bc41668cfa85d3048c0a982e311f20c440f386bf067a0ba46d18f92867b0b8c188815f266a12a46ee88f90d7e4cb48f182bb03023aa475b41eb82a612a46ee812305c623e435f81eb03023aa483781e7067a0854a0482bb0e6a3aca19ed445024507ae0a984a902460b8c47c906f03ce07ac10a873500964cb4174c53b092107ae0a993311b6e12420a9c6bf0246054c0f582e3271a493c1c6947f2b1e0d0c115935d067a0c249ac82e904fa181c0718025009200ec167c547013a106c3bb41eb82a6048c17186bf23a607ac0238309059e0454a6c906701ce41541318e7716610b3e184804705c61afc08488d7291616548e181e1279a504c92787e483d7048c8e9815305c607ac50982cf045e46f4197830a859f054c0f58a1323a60d842ff85c1023a0b3c2908058859f054c35f85ff28260b3ca5c84d10a0b15e494c44d18b82552416bc6e5190d0b3e2a382cf108a0b5a1b0c1eb02a6048c8e982e30d7e0d8426885fb0a0a325c6eb450586c2474c0a981eb00b2284c35f85050a4318dc6c744d180b2048c17185831a5a1344269d23f10b9134632d87532742346a1b0c1eb23a60d84244854702a6503c269436182a607ac509827b23a61afc1b084d102a6151c35f89dd0076134e8bb82d689a344ac2ae934c86c3474c32b81eb02460b8c0a986bf0bd6012424392b883d7474c46b81530222042409191d305c61afc2ca93cd03d6504c927836104561f921b0d1d303d6054c088810910fa17fa0f5c1530d7e048c17191d30b2a4f341b0822f03d613342698ec525b64ad491e80d120150d8609182e302a6474c2ca86bf279a33dc26883610a2e3f743af85210ff50d86091815323a60b8c2ca8109291613441a286bf279a33dc36a836089a3044435f80590cb6346c2688a6686c30d843afcaab03aa2ee45698a5f19de30fc0fd816b1fb51b5635f812305c6044408493d509a24afc35b45958222042435f864f1f42165426886b68ac717042b186b68c0f197c2dc8e810bd114162dd8e8102e5098e35f928082a7048c131935902a5108e57189b482a7474c242850523a6108c0a9450582a61ac409182e30a0a46c4188931d23a601643af85828a0b181c28290111c3e4aba282c607024614140a986b104c60b8c35f84ab095e474c427864d03ea15848e18d93068a1fa43fd897d15561b5428d8c308ff7185c4ce47e983060754113836114bd193609182e30621181e0a986070c42474c0a986b12975181e303858327aa474a303c50502a612b4257914b0d6240242f24563aba2159432645058a96121c8e944738d620b8c35f822f1b250f9611786ce86c329dc6b595091415054e09182e30d7e054c239945d26ce41bc1f291b10412474c33c85fb06c10f9609185050ac611cc35f82e328ba41bc10a804b07c911ce2b18153250e141435f812305c61adc837916b08e646c410491d30bf6181c15d91e309120fba303c5c70cea0d82239c2150e6a00f4025847285af027430341538d7e048c17186b702a641bc8e99413237a0b5c8d8820900b232247b48a1885af048c0a982630a0a158c83782d7013a075435f82e328ba158445d8215026605f401e8ded044e24c23bbd48305fd0f9617186bf28ba1ddc10a42d78d7e0b8c9b3945d23624cf427084df00960f84372821506c216b433c92ef05ae035c15641538ac6141435f812305c61adc131906f22d61fa40a9820923a6016432d85830b5a15741f2904b07dd157633a855d254d1fa609186bf20de45ac2b1850505c61adc131933d09c2137c8f1804b07c21b942e582150b5a189c97787e88b5b1d842d643ef80e60fba1f2d1e307ca00542e54153a81208540a98777807a402a2b1c5630a8d16b692982ac8ac741bc2b184e310961b943bb85ac8fd33bb415643618de60d843f2d16d0b3d1dde2a58263271e0ab42438eec8d9f0d0c91186f68c4f171c33a8ce1254d16b62b184e30dca41bc2828ee102461afca0482e310720aea2b1c6bf20de45ac2a5850509aa0f447a682148a0b1afc09182e30d6e53842df822f02461afc17186b70a0a158c2ef820f2402106c2b5c1bf1935158e3b8806f02460b8c99a9177112914162a5856b23a50eb64fb841f139d098e091826328fe0e341d692cb0ded0eb609182e304c60e348d88b7d06864e3435f83ac84c7048c171831103c60a0c131812305c60c4414a885d23a50d8637a81811f69098e09182e30d7e098c9c6838d28fe563c1a1887b05d31704743931484c720e413f414383520ddc37a41238286048c18e882305ca1afc3bb810504c60e049668365033e0d8410189bf00b2368caf58a95284e35fc174436182460c7417282630eee0e040cf86bf281a0182131c505063a048c0a18777021609cc3f282e50d7e36e4082810f04c6509c8f18d7f2bd609dc411848705d10c760a1812305ca0c74258859906c20e04969850a863b048c172831d06c31ddc091836104e609dc0a186bf242e474c7f280590cb648fc05b8f4506ca1f948b7820b190e277426b850686c3048c17286bf0a0a0e041b2916f1c02011c1b080e3228e12ac72845058286) (ReplayFast.packedGroup 6 0x11ec34745af81fa1a7c7bc86d88b2b197ca3a456b819e0ac22b1c67510e1152632f82b089a351a49fe447383ae011445643ef8506346a1f2cabf06f90d8635985bd0b7e5612187d39b2a0d0b5e1ed83c910a90b3e369803929bd07ae369811c834f39ec04f41238fea095411e8e46823b00e48f3406d86ca0c3a01cc6bf02460b8c08e803900da0e34a3f935902ea069c3878273254621f49ec8de923c6151caea900b24124b741718311108a52e498841a7871a5244030406d823a1fac036803902ef39dc8e940c78122414a036c039024604740368177034e474c0f580c7021627e492e85fe818f15ec69680b72826031c2b3826301aa4ee20f5d1bd05c60c2c188832f13f217fa0d3c2e30d7e54a4a7085b902a618840f992e92c5d050e985805b198501b601c811d02460b8c35f806d2bd6474c33c814313f232cc6dc4143807201b40a191d3023a41bc16b83708287048c01c811d05c6004c08284b503d641ba036c03923a64b6ca0940398246047417186bf00da050c01c838d28fe4d649c681752736078ca228da309421b3c24384d0807304743f5814300da048c08e82e323a6470c01c81050612522c7f282cf0406016414181a7247e54c2167c039023a043c167806d23a6042c07a814304c61274303916906c10b3e091806d0072047408284728073048c08e806d0286474c35f85490072004ca1588bb1a7e498c24383ee80731524091811d00da050c8e982e30d7e00e4372857f059e082410182830b5a0f947f2923f180602da1f2c547090e4a4c80542cf823a00e42bf857b0a92048c036814323a60b8ca0486c507ca1d8492a91b280731524091811d00da050c8e982e30d7e01641b8940919860aec362803909620b3a2a4c11d0246474c35f805b0a92158c7d4812f28e2121c2a6456382460b8c08e806d23a6016c904854927aa15ec8d892db0dee0cc404e85470cae121c8c2932b037e27122a4c12300da474c08e820700b60b8ca9486bf1b4637eca228549038615aa239c309040e082c17186bf288a11cc728414380da048c08e82e30d7e158ca3f9359271a09dc13c817527362a54a228db90b5247dc9ac838d028615e4a51456380da04748e98b5f248619d42bd86f310ba4e247064371830a031a036c123023a0b8c188806d28fe4d649c6819f032e06741b8806100b2048c171811d062201b4a3f8197033e06749ac938d06e212861c6825886e31afc13c8a9526d101b608e812305c60c4498586bf06e201b48e992a100b2196c72b82cd0af60a0c5338c8307633f9405b406d823a1afc1b8867f023a048c1718311020a042c1b88fa10b2a1afc32a806d152a149413a91651d050dc608e812305c60c4408580f526161afc1d891d316be16bc2b195f30c9a1ac4ad483710af634b4a5b80b7091e0fba1b8c83f094225ac366837126f630fc3b98aaa894312843e88d89187e2aac60792f90fe2107c11e90ac89430d846c484a1187d193635f812305c61adc24e91d30b5e158c08e930b16be0ec418880f50c0e0d822b1c11d0ac6048a2d7c12323a604745af82e3062203d498585950b5e16c430b8bf30e0635ac6c48743180916be35f812305c61adc24e811d23a62d7c1d88595062203d498586170e0635ac6f3887e8b2b048c8e9811d0ac70b8c188810b020a4afca5d43b1823a1afc8e98b5f248615ec895406d82460474171930b0a8e0c4408581050d7e0ec41f7806d083515768f182ba86c32aac97c887e867b1704907856283d753841314153a57e446a08ec12305c6054c08e838d28fe4d648e991bd0dee4e6c2cc8abe823b04748e98e770246054c08e81eb06c20cf4aa2811d024607ac8e991bd065e4aca1b0c123023a07ac8e991bd065e46c219ec2e30d7e16e43b694d91d02083ca7741ed8dea1bdc27d8dac83d7047442691d2823b04748e181eb023a1934509822e83d704740a9812305c623e40f6822e823b054c09182e303d6474c7f2811d06120cfc097906711f212a446b81e70b2a0a0c19e865b247e16bc156433d8d7e394208ec1eb06c20cf48e986bf023a277401d804907cb121c9aa411d83d60d84091815323a6047450d854d29762ddcaa1950c823b07ac1b08c8f067a054c8e9811d1fca10f49ea939d0b050d8619e91d303d6054c35f84a90222299c1b0865b2a9e346a1b0c15323a63f9405b80d702a6474c0f5833d06c2235caef81d50d7e12a453383e519de1574303c4870ab115768159025046e40621f2c61703d229da1b0c12302a607ac088810905c64afc47c433d992e474a174c5c926b907ae0a9812305c61afc0f582e9266a0c44104820323a6016419e8361090a160a19ec3e526921574a648cbd067915762a685218912160a1f2ca951c9a0f92268c1c31c850f960128f470a490ba60f5812302a60b8c35f91d320de07d4268836105d2502429082bb093a157462a83e50c0e312c6c485271369181e63193c1101236243ed94230985157630b8bf30ab915e65df8f99068514860a986bf090a3aca174c153024613441b082e920dd134609191d320de07d40a981eb05c61afc28685212812325c15d84b109f61bcc33284d10aba31546318bb9103e09a4569455d8fae1c0c9bd85b516651486837815323a6048c17186bf0cae1484a648599234a369c19e452182460ba40a944d18c2e31541f2cbb90c1a)) (q (ReplayFast.packedGroup 6 0x2b1e89a84e0957f466c1b241df86ca08cc0ef919a87e34cd410586b307e1077e56381df12db0c24add8b770921077e5638abf026e1dc4105820f0a8a016c42f81d5248e124495681df159a227c1e6896d12aa25864b08cc712b52b360ea8ab2958f2afc2a285fd1fd20f54a308491255a077c44a4abfa81e070ca5f8770956722e47378de1121e096c12181391bed292e52581c917e12ab635f9328825704ac81b4aa5995e322a551d16122be2a7623d86f295370bbc8c84a9787aa56ea289c513131d2a466de82ba95174264238909e94fb552c01c4a7ba362011c1038a19154923065fd8c211896317461888c118d507ce13981f294f30f3c34f85e294cb4fa461842279d9a089c1fc8ee29447464c2924a198d761ac42de86c094234c64012820d24bd1b068c986c10049282e32f820d07b617aa500c65f0b7e08142f449ff8d62244489a49eb8d72589a42ec2ef10b9277e24a94d52886012cac049dda3265182145c28b21852756a29869e938f178c2f2804b0a4927161178c832b510f1e1e383d923252706038823882130424a4949bf944604744ca47ef87ba41e2367c7ef0d9d26763ca866527ca4a224cdcae701fa28924caca23164125f637f8c328cff07ec33f497383fa07ec556487f934a21fca0189a88a4714c429189a492d73cfc58b414b82961242338c7050ce125960b58b46928b0bbca9c493fa8d22d32491cab70881214629d892310a124c62bf810d1a7656e2491c10d07a256e2486c113102524069c989b291a31ac435a8d92919b0bac98044a191221282460c5230d8e0fac2c59194915f07bc68d48a78aee12ac696932291230bac1c69300911b12ac672487f92de3b9c4d7485d896a3a9a0d7c097035d21561c688a690a35054955484f813e0c742c08987109e026c428905b002251ca428c84f130e19dc18e484f930e027c3698d2f23cd20f60ba8380907315ec6769090885712ac2cd842a904f48e40c248238b0206aca87884a8d0b166c34247539aee1cbe011911688674b4c09882f306f90c7639786fb08661b4c18e89948e5f2bfc219c6d308660c748f347159e0217d47924529a22617d485444338866261a269c2672bd910ce294809f0866489c38a8277254e10b42694715813e4d4c913470f84ee3db2219c529013e489c3298c8714ee1b4c8c5870304022da46488c4484e310cc14c8adb0d6209c2365d4cd1b6914a6369811d15fe027c16781f50da64524381922716d2474c16d88f3193e3112167c173059e35aa1a7c75316710b3e37d834f0da60b3c59044c5877a13121a7c76d0da604741a7861702e61b4c29482eb244e0e3438786bd0e064c4437a84810e2a462c8e99411237a1b2c2cf8cd5269205fc47e46cb8d7a15dc25593cb0b3251ccaa48ac902d2021c5488201106e302c35487590a1a1b2c0ca4715869e0e3436987c523a5001e1c682eb1106001c996470f8a520d3c913838d0c2e05cc3698703262216144c391bd0f8a36249bd90110e2a166461a4529a29214a430b870326ea3a745d746238b824b02294c6d30a521c0c380918b03fa489c76b82dd241623cc3c087950c461cbc62d46239cee3112294c6170da614a435e8ed7231607f49058a270f0e0ebc40385d50d3a410c286934f0e1e479a294c6170da61c0c8c581fd0a52379c513452997520ef45828abb0a5229021a7c6d30c462bfc1a7831d1735188e31186d3103a0bdc0fe835f20e520763699227102f00e48c546278c4e213a407c6b91f190d462bb83508ff70d1c48647f585c656620f9c5c503e5094e358825284df12b413747eb969a4cba3f4c10714f11f9632f94768faf2dec0c047d1858a358a138d0bd04e222423bbc2ed1d311c9e39386f688e7075c2398e110026005c409875f0d6605fc990475f8532431421d453393fe146429989ea8dab196c34d467f83fa2aca294c0fd292d14760fe88f28a271c0433842798a3a144c294417382e653544c341738a6a05ca0d3cf3d291105ce36991d3090e261c91382790cae05cc5aa881c82e7195c13c8173034e1a7c2f441a7834e05cc36a850d0cfe44c236ac6d303d60d9c1ed83c9034e185c8c98d4f0d7612a416b86c1825e2cc20b9c17304f201840f586170da614bc3698703231629dc6228baf03f21b048214173a44e069c0b989870b76194435d85630cea1f1432286f3071a56842b2861b2b391aa6a8486d88c9b0bac9ab837c84f309e429ac1eb06a909e64c382790a6a1aa47ee913084f31b4c8e982790a6a489c35481a703d6185c3698fdd0ebe152c2558577267a19349a793650daa044a3b9c367220909e60d392270d521aec36981730b760f6c1e491930d6e4f2c89a93a904f209d4387d12b23a514d636991d30e1e1aa43698fdd15c614d464d475380820fba387c6d323a6069c35492270e1e07ac30b87530ebf1d7c3b6c70318091d7e369870315c64dec8c59411188a30d407b86c10b6e107c41e86d9175e20dc1c6881728691d4e6ee85991fed1c3e0b9946705ad1b562bb817b06a11b3e1c691b926b11b363358d488d5307ac3698b2103d6185c5f986d3231650442d78d888c0b1adc30286448d3f1ac44b295b88cff12a4aa082d68c9b554499e934f07464ff20d7c57f002604340d744d189a2204a0f9c2ed03e509367b38f77049a37c21a0cdb10681181e1e794ee8bff) (q (ReplayFast.packedGroup 6 0x229c32b8e7b10e21a5c156963e914f4164446d3890d3521fe73d81e103c6081c438869706c6095a41cc3a30b761aec6ed914b26dd1f3e02593990f9e081441c48238cae42346d084770d7616ec73d942d2c6212ac37c882306452096412887f1d12090c720487f84b6090485a4825a1c23974124908a90471adc8b580ef20891be624386f90c7e479a37cc6570df249a433a87d7a4961a6a37cc6571faa10f48c4847f0df11eb6ad48dad0656279a3b8c05700fe11ac8f4473d836206b4071958a8d8b2aa458c81f915951abe961919a8cf708cc85445c394b20724622440994ba072462441df8096011459c414985f2462a050c487014105160a281491c410286050938700c2325c8f340a18d72028432b93871cb2018495d85bb1b4220849958ecf26860f7c6ce91c105ca203c0ef86dc81430284109412382460fec2048e188a133114219c6ff18bd028605088b703c609ec35c80611cb2193c85340a1922e011c3de9591008600f406b80d522fe4e1c0d4864f2c0e209495d933306ee028421987c524b614242868ab3134221fc4d64511a6421acc14c447182f2516c357838088ab19746ae4453a19e0ac2203c043271e23d4a2d421580860a9c10a437186ea4daa005c73d0f5e13cc238800b03810d2e641916a8397114c22a41558d7e478c362411192de0b2c4d9405b86ca028408881550696016c2dc81cb06e10d2e088836502aa02844b684070a22012c1a5821524ba079c3004511ab721ac40e5440793ce4c2a151c2a305a1098e1dc8e7e82ab0d94050840703961ac42dc85c312da055402583e12a9e098a0aac11106ca028420381cb0d6225b427186e5109605540d3cc870921055608883650142101c0e586b10b7225b442588130b8212440ea81c301424714301867b02aa32bc09b85a115663c8473195f882ab47140ea830303860bdc0aa8b7d21fe069c91f89548397280c0e54407822202841f4c9e706210dc63b89443141a08b2113c6fd2b0d053e0a78c2e828756447b6411186120c140508abf0a8a50040888bb0824740f42018e1681430d940ef814301420c24091954d12da34fc2bf8c251176204c44b837082470284184830306ca050c0ef812316fa25b41f4822705fe075441a81c30e764e3c4e18ab312a10fa69a28cc2844f20d40d386bf2a0a57940bf87d722d6072c01085cb229a31ca0d3c5a91ed9048e05083090606050c0ef83650d7e048c0d381c305ee151441a881303aa25340aac1d505fe20bc0aa8bf7072216844d092d31f963e1409c903a8247028418183650286077c35f8123034f4ddc41a90228247028418481c306ca050c0ef82f7024620d499e84e1095e07540c18155271e169c11388a107222cf4203415585fe20bc1c881548247028418481c303be14440df81d505fe20bc1c890391ce23e0c0a689a081430d940a181df0d7e25b4091954d1166043c69f857f28024d34941805d28fa02846968843287102862bf810f0f5a06c4050804507d2069a3d6c7b30b4a39ca091ce7d12da2bcc1b2814303be1afc55f87ad00ba208c26a91410996016448e888d2b9611442468c6f026e1b2c35f891d02461f5c07941238b4201741c8817d024522368a08de3026a05f4446951b114e169c450488d872222342d0812382460e440ea8e6f258e2cf457148238f5a01740ea896d15e6050c0ef8813129a212c11984af026a208c548c89513871a5c645482380ba0754411494d8b4e04dc45088238722267c1148fe1224628823d6cabf12da050c35f84d7099a1a6448e88948e732adc454412384523c8409145a7a97244621f1c545037d05560ea85a10e71050e0ef836507c6050c0aa804b06962e5410a81e7164e466a1a5c3030d7e080cb13931a82ab0f8c0ef814306ca0554188919b160a15120aac6bf060a043c4ec414387c61afc4a681c30612050c0df8545092234dc8fb882282870f8c4a68309028625b42bf834a8287077c17f83e3129a0c2418181c30e760b4445d89c315fe04d40aa85450f66050c2d38bf71cc6439c86e8e9282ab378454887ad027e05546fc82431bed1eb63d68e4504863982548ce91027e0554702494d916625b21f1c1df0d7e25341f1804b06064a4c1f18303129a012c0ef95ab0d7e2a8c101913515224a1c2484aa386ca1afc5514b278996072a551c04b29324a021f1c1df15e62a8c4a694bf07c62c9c50682310a221514a714b2786222c16ae5849087c70d941f1919a952313548f18a9095ff1cec17f82d11176270c09a8ab295e7077c573c2ff2c69253655f894d0a892b3655b843a954718ac30c86251a71048e0919114929b077c4a695ab102635cc2489125154525364a6881300ba3ce46b9494d957e1afc26684d70dce1afc48e940f0922253444a49618ec215ac03a41df86ca2b3432b81df24fe15fc77843f18f66210a0efc3f103be2afc91789610a892b8e0348e2b1cdd258635f84d51fd20f241ed83d50996518435b8e7b00ba4afc4548137299a4b140794951879a25844a84acd87e252fc5668f8f290a016c16894f1230a08c4556889495b71ecc77e4acd87e22afc5668e7b060651842a24acd87e22afc9178acd0a8925561e68ab312a90fc61f8955512db151455f43f192da0fc40ef8abf1b421dc410783031ae648ac35892bf0a8a204c09b80f321fe0602566c00f0921) (ReplayFast.packedGroup 6 0x32fc12b439989ce44da160c6dd05810c1e47b927e85a700c491290a085830b04055854c8583427405591590a5d04064228e3a815700c449981010156425c0ed82c10922124c88c847b213e36d41698dab27f20c1c3798bf6860f3f944de42d3a13e426484e83f909d634145f642c18156076c84d82d3060e4d3c84e9097020200c4160915907320e8c77d8447139614644e743a3806204040ed909b01560c1c9a782d305820e6484e8d9b0c6e137446892191f863eba1ccc9c913c50b4e1fb9097073a12f427388830c6e3bec0198447077e1ea43d788f121310b0684e82c122b200c449990a11b42325c6e0849705a611e484f838b89d64262183c0ab212e076c0808dab0a76150471d90a104aa414418383991b420e2a1ccd09b0062366c30b89cf142a111c20f8efb13ee36d42cd84068717428464b8dc10c510c1e36582c180621684790909e8157076c08089332132426c1d083072142105471d83f709b2427425e80310c2e0b0424b847908f6427c85184eb0156362c29c42c185821a5c12b4307820224cc26c849308f60b0685091590c0639e430b8c5c82034264160909d097a00c4080901d0716425c5fe934f07f20e6c254890b060e427c241859e8717040480e82c1213a12f4018845f079611441ea8efb21360e840378e3b08020e2c17f890b09ce533484f438b88020cda1b5c0df1fe10cde9268dbe8583111425e80311b56136471d9097005a0b0484c93f911ca1e9438f8dbf0f423bea160d0971b5638ec80e93f505810c1e84c83f917da13ac8b0909e85a727a430489ee85830304016803100d6426438c87ab11c90a862a6857f09c900c6018825da03a040649981d8806324cc0188e3b02023ebc09c88451ed504060188e3b02023dac0a88171a13a10644998074820300c471d8933100900c6080805f038e056c84e8b8b151600c484f81b9029a3dac58d80e1018201444998d9b0266139c27e926b04ba3bec02092bf02e224b429d8753138105c684c8d9b061645ac2d492810542368c8439089212e4fe40b88fb684bb366c070813324d613f47f8909f018200a40c582c11fe2097418542c1805203844998b01212e24d48f0909a84bb366c8b58d771b460eac84b89352135040602f81c702b642745c58a8b0062427c0dc814d1ed62c6c07080c100a224ccac78cad09ce097477d80790202061c0e48f812716153c8438593057e0ade94a90a284bb067412e80b7283e1122080d58f09fa139c969909901c2017c01481db2136040458082d3212e23c4223912e8203139c84c8d9b061645ac02394451b464a0484b93f9050a040494e41db92664782018c05f038e056c84e8b8b029a3dac58d80e112660dac77d82b7062a0cdc17582ed05c62c0484b82d321322a2c0188ff1238e4b3cac791e1234500c6014909f037203040c589350062426a0b8c7b7253900c60b490950052427c028803103b6421c160817083b701e413d81db050a428c04482c523d90b4e0708b0127ed0ade02f81c7170d00c67f89095213e0adc84b804909b2046418382e524e641441cc83a300620fb484d90870f62154471187c30c5e10a215bcff1212a00a403c909f00a224cc49a929d21361ec43db87231b6647a40449087056e0b14142908921461ab4169436b80be071c0ad909d1716427c0dc814d1ed6030402887e882e30dac03d858d06d601ec0b8838b0eaa16423f4c0410d662e2c58d80e11b362e1c474833705d60bb41718b3109ce4254a10811302320e6484c8a8b1fe213643f4807b27f20fb43db8db323d2421c16281db21452e2e80e8b8b1c752e4671d9099080642825c5cb1b029a13fc5c54b8d86ee421a5c5d55f1ed524ce0688e3b01ae24cc8444b87a03a38ec58d814d242e3daa5bfcd6d04590d861b094ba96f71ae469b4b5b82f20b946868c7e96a7442c285494d8fee253444a4b3b8cbe56ec431c6bb10c52cd67b38df104763dba599c4091365170e2e189ae9663464c19d468d8d1a1a0c34447678d76589a324ce030ece1922592c7611129298e2ec8a2b8fb62ef24dcc451092126064dc8a2b13022c924dccc6d14c603dc4dc4a3f947e03f45c34b29ac720c24559491b817a246a49ac39d088e1ff449a808a964f11e405b4b058d621acc0794b0189b253ca57fc65b05552bde00a92b095e7153c2d04ae383163c72554c99b15692a8e9dc82109407280c5a981fd156929762a583190a8d280e5a98af68f7f1efc0b9496d93ce37a24aac6bb29a525468d5944100b64c121d3c57f074d253691d8688922f0d6c02d48b78dba00e2459c0f70392463a453c269166a4832326c83703ea4f12187c2eb061e193243fd319045e19323e7c2cb0f9d20e635d93bd05d64ae2411c5b92a0654fcb0b83d90c0256048be47cf83f249ba37ccc5305962b2a310d0831c66096c8354615841a4b5225bc3eb1049123e106820500490d5e3598b0083cb195c8468da108ee50b441181e51b4239ec02586bb0b7629ac24786572236078c67f41e58cae42346d08823082611dca1686f906ae11dc32b908d0b7639ec6d0942d0746012c30a84b71b4239ec02585bb03c91856310861483cb1f3c93881e48f9f1aec90c86b683cb079463a44b79046195c8468da10826466c73d86f908ee50b424787cf0b760c6420a804b07461aec41c887f208a12dc88d90570c2a)))) (q (q (ReplayFast.packedGroup 6 0xeae8038ae3206d0e8e11e8dca873b3bcc780823b1bb10e2e17583e486c716dca688bb8867f2f0464e8ad916560cee2db94d0866f29a45e08b2b2406321216ac64f111a21c2169cef106cd0b0691487d6857f563c6cf92c884df09bc9e442b986ce0cea15bc48d016d0976b0d858280eb02cc03a423fa83a1cf20edc0bd017e40aa0e8c6ff1309073e57e874304aa1fc20e0d5cd0a0506e6b0a8d728347321c1194119824a04dc7dc40d381a61c040698d2106ce2c8408c867f042641ca08cc2d501a70b44192821314062c8487b406da7ae280a018c031023226fc00586db2886185c62e85f300da09247334031890e00c408c806d04ae034c98c94b301ae4a92069c119128a510c05580d3041a286458540d3823201b41688256806304644df806d04ae510c0558a7b128a1b6cab8833f161629ac17687770422034c3728047154658ac01841198d7604642dc80ab03c258747d486db24a212548e94119a38602ae05586db23cd02ae08c94bb0b7e535403686db007208bc055417180720d7208cc6db23a504069609428819f56a444a40ab86ce08e2036c41500da482473d86db0d76179c2f594ef288e1ac435985bd0b7e1b94b1595c506ce0d9401d8db90072255409791472b5244fc054c393068501b64df920900da10542f394ef0b7e08ba036c06d2412286c0b98e7b0db6510c05481d1288e0b4411f40a998ba02cc34480a880db482436d86bb16ee52eca6a83d3082e1ac43599471257e550c070806d123a0d8c8ae80cf047d022e62e8a1d011502a60058dc320bd022e87590ee80d7287481640318a263dfa005c00b04b900b6240942e80330ddc141400b874606e40ed909b005a3dac0188019212e00dc005808b01520fdc20c8e3b21320304035871b0ee102a600c909703b6426c0168f6b01523bec22388650e4602ac84c40a98116006484c80a912864fe2054c00b005a3dac00c9097006e0e8c0dc81db213600c41d587710f6e1c6c03588f1015238ea055c00b03b6426c1d1846d037201fc02b83ab0e59022e84e808b0fce00b47b583a30032425c25f85ab00620e2c05585368117006484b83a30f5e0cda005c08b001638ec84c80a9874613ac0b8400b8032425c9fa8019212e0e8c84c8031005a3dac01b80a900d61c5c0ed909b08da24cc7e8800b0bda3ebc0e09089034611ec34b868c811702a40168f6b0032425c01b81db213600c40458e3b21324fe4160408b83b6426c00c9097073a0e8c0168f6b0062022c1fb841921321d4484e408b82323ebc1d1858503b600b47b5810101b203747f8808b238e4b3c8d18132820304647d781c12112040484382bf195e428a080c1191f5e07048448019212e0e8c0ed909b005a3dac0188caf214642640e78101213a250c77d844721422194975877e839f00b47b58187031e47ac77d41c192660ae415b411983b6426c00c9097005a3dac1d194a7039e38ec08c8efb283a00b47b580db03b6426c236803107ee070484c41cfa2e21c74054801905a6425a00cc01900de2e42045c933016e11ec85182c5057e2e3484a4019877e022c0ed909b074611b40dc802d1ed600c449980510056030403587170e3a1ebc3d380190eca073c05b847b214642641d088f12b2e161c3368428877f00b47b58187031e450477d43a38746427a1d5c0bd01823beca0e8e3a874724cc59343998c8209fa1b5c54f088507060e084f30e8a1ee494e4337920e4262160d24d00d5074e0068644834739e48504197884a3e0208cc1b5005a3dac0c780311266529c39f91df0e461d8c4328445088e425c20a91191236427a08ac54f229d0406483952b24f102ae20290a0811701bc71d402d9b3600b40e5808a813b36fc05d92108117428401684771266125c0808efb0116061c08c909705820fdc01890990736027484e8dab1c7636fc4198717050a1ebc9b190a30d2e4224146828920a20284843409d82320b0401684771266143420d9159100a0274ae68506813b02ac04e4101805a11dc0cb408b805a24cc04584570891022e499808b0201037e615860d1851022e77d80df05820fdc0188dbf0e2e42843d7805f0232425c12b808b0d2e428c3bf90988117038c7f882c107ee00c46df87190e4602ec08c9097006600b423b8933092e1114045818b03a6407206fc05f01560452016c0ab1266037c0708805005a045619b8114805b046484b893301be201471d802d21360b041fb8031030e068c77d8dbf0176111c90841a381be0dac84e80e12446427c84d909908d6428449988051c76046484b80310c6e068c0ce901d1fe215c406085511fa239e430982570d2e27d21b5c93301be201408c850d08360b020cbc04111ea18dc6cd86e681bf3ebc84d8197213a037c01d8337808e08e20cbc2c107ee00c46d58e3b2132065c19b88f11df61ed412b823922e20dac4ed419781560e6206fc0df09ce143405590a481bf3ebc84d8119212e0b041fb8031213223c43d887b50e4645c406f8ff10746061c0cb819d203a3bec01980bd12310e8e01882c107ee426447887b522e2037c7f880ab228d046616083f70062104c20a909d1c76426408c8faf09de076c84d833711e23bec3da914122e20dae0ce836a823324cc08c84772549046684d82c1082a02ac0708413213a01241fb8119214a426471d803109ce1fd419b830b1df6) (q (ReplayFast.packedGroup 6 0x311c2da81b703ea0c0c9e0880110121f6c0fb8c270a7e0bfc9bb81c300d2098a0fbc1231892187c5b480390da2127c67593e70e1a301452a82df16f62eba0dbc0391b82311c5b4834d02463124621861f07d203d41829217145e0bfc36d8c27024a127c7dc8fab111e08ec3a3816282c300e436e9591043a00e45b4834d02463124621861f11aa143416086a3182e0fa407a8305242e0cf462385b5145e0bfc36d8c27024a1b4424f93b51f563ef4a12888f0fb21f4c0ff81fb03ee0ecc3a3878f0fc22054386816102c60c7c27c82df05c203040db82bd0ff21c2a309c60f0a1a00e453e89ab16d20d3430986dd0b720b0460b8639043a471411694ef07d2283450985550db64a443e98c27175e1e342fbc1250da217da31cd4430c2729f43338123046631245b48c450c26089431c909305962b22333c1230d9629f433346cbabaa0b42333c60f024608cc168820b188a0b4462494471cf64724623866712991ab609191c91b4233f2351c03906b6471234ac30900720d6c09181b1114210942bd84910db64582346c1231b091a26341889483db00e41ad83e9060a183c35f83f700b61a0c44a838f03d91a0e0918eec8cdb184c30f8d1c8c73236c1058b248c6b08b444a46299dda225219ec6bf0679183e8cd80388bcf048c48041a38e0a2cca091c1a3024600e445b835b23360b042f386791a8a08b430145e78072466c45b835b0466048c4e196388baf1224aef425d84ba25ba1acc3590bae406c12790248baf08f411b902a86b34054809824320310b061ad91bb0a7a016a12ec889143d068e0d1825d0072193c8cd80612586048c1608895007222dc1ad8d5904650b0601c88b706b61a548a941a3858200e445b835b0346048c8cd963902460c4402e803928f609749b5898b243606a2160c039116e0d6c0d18123233636ac548425d824609744e192a084bb00e4091865b116e0d6c02e831126a6388c0c6c9c30555048e01c88b706b60c240918b5f04ba121c02d81c31fca270c2498843019647140d881a90dca4b4c643818d0bae082c2f382ff0cca06fc5948358831b121c0918b5f007222dc1ad805b1fca124c065884317960c24050818d281222ec68c92a7236506360918039116e0c242438b5f06b6016c7f284930196210c0d886e503524b4c8e280b913862f2c18181c304ba061c17b919b041e178c0c692bf00c203641c78b291342267c4878de1036e00bc0e6425d82462d7c45b830300721afc12e4123916e00e435f81230582116c94c42c18d7e0c0c12ed1e31fa6012c21583de82471afc0ea8123271e118494c41238246121c01c88b706b64b4c02d9575276e1afc242817f2276160c009805927aa4a02091c1230072121445b8e2d06060d6c8c1848700b61afca8d842b227e1ce432d805905820972091c03923364b0c01c88b706b6466c7a983090c6a00e4091951b0d7e22dc18184890e720d6c8cd8f5323760c2430789c30c5232544d688b90cda18e4539466d94ae03e46ef4629807222dc184812306b6466c7a984892a361afc18187390c1e270c28686db0c5222e433686390d062ebc51e8a7f151a198c5364683949a0ef4341958904b628ec0928dfc8d073e7470b813b1eb119b601c91bb149e18e612d8dc48c5312248dd89a3134a0ef476689528c1f546c36d91bb1cde26c43148ecd1346183c4d283bd192918a64ad895f12ba25642cb8956824722dc1848039038618a47a4919b116e0c2401c835b1ea618d431c8625192a048a31cce6f12a518d632b820f0bc618ce58292be8c5300e445b830306120d6c17f919b0cae081c1078f530bc62c14a25460980964a021acc9ad132626c41ac89ae8c0b2c7430b93c08567540c39741dd856607749b945ff8b661fec0fe860d27a1179e35c94730dca4b622ebc6db1fca19d4379923f2c6e416c9a945b781fa07f418085d714561e222d5c705182d164e0fe9558867b3704ac8833c8b17162c89344838246120a2c8c1f502e516367c489288af31214a2f409d805202722abc76d181d00be015802e894f171491a41538d76054a252c6b50af111d629d928c832303dc0c8446f8b721aec32f9319077e37a4175896c88570d6c9db805a85ab52f467d428f85ca1c3a136c2d51cf509ae14a85ff0d3509a626a83dc837b15f42159613016d063635d85bb0cea18120b5c64f274902fe1e19404810b12a44284083883e05ac8c7836f241a06dc3c387810f1220548cf87950eba44f42ab92fd032a1a8c25284a704d609b404280830c6611d48e74037840216d416e8269241635ec3b787870f0200dc3bd88150f2a222c14786350c724a2405f818d088e0b1423781bd23dd15c613489bf241a229c4ce87808a73586454a4537a776578ca6242a185420752297cfc11cca04ec7bb4519aa062842132c2652415144e16581f904ca5252277c0fb0e8513ae32b8e3c89cb1c5479844bf86ce3d7a017c02f006e3742246ca351451120e823904107fa3882236c6831051115e243854123a5112607b8a8e88874c940b944298cae29e220bc5bb063110561b38854872f125c1cb94fc880f27ec3828a08880b1b741178233065e35b4328825887f34c441c682eb07da0d0c6cf88fc87db3b3c1c682eb0af21c2407689d683a307444c843e5930237821e5ca9f150a107c53743ad875a28521dfd4ab0bc9) (ReplayFast.packedGroup 6 0x614760817c85ff0ec406b80d105fe04bc10d825685ff0b842b192b7255a00b476e42fd8d6648aa170c3b10196035c95b86572736368447f85491402083414182eb071a4c44a3f89550686367ca5842bd867e3172131c9bf0c2e317430c833684c30f4c1e191930d7616e42538de884431b6c01783670061087e0f08334843b0e7410e8dc904923baa10ec2550745085611987f6841f289c4cc4207822e1d843ba873c83ff045c9b7962725e507de3e58221182d056e702815b1f45015602a959a83db12c489d41b783923be20d1c1fd077a0bf43c38789100e298a0b6c7051a39058676989d082ab3b4c9b74153844a0d1c005412388ba124208cc013002e10f4707411181f225fa085c6ff162d041669f91d2813b02745b3850d226205b41e7870113da25d41f9409d8a66027c04e86170df6313c0178983137e02f474e85ce817b0e34a529310813b2d9c36985170a1a4d3c1e7816d0a1a4d3c99e809d06a2038c1d780f50a66185c9d589bf10161e2c37d8c4f005e35944c18179241a173a04ec50d0da62d9c9a88516807348345d7402f824600e453e81610db604dc04e85e702160414119802f1f1e314c6178b7118b618342e9402f94fa0414119810b02460274017860f116e0d1416888951b9e47247f180bc820b042c2f38123013a00bc3078039116e058436d82c1068a29f428683e9020a4a4436585b90232225410e8c1f0aaa1f4c3c68c2f16e217dc5db410b8246027401780390c1e22dc1608a7d03aa054c59985dd0d1a0442082c1230072183c45b82c1013a29f401783e9060a0cf40b086db0a1a04140308c1f13f215543ec87d3102a1e549ee8d6716e22b445db82df0a6d04161f4810502160c1419e803902461afc4f589f91876265c8b18b5b183e30bc6068c5316e231843318bb682a708cc1f48a13045904668e494ef0d59044644a925506b100be08c8705007229f445b81610db604dc184802f0222048c10582d10d46054c0e38ab31365054e09189b3007222dc0b086db0222048c017820b05a21a8c48781d914fa04dc1848303040e083c0aa8153297230bc5b881250345054e82781528347048c0aa8111007222dc017820b05a21a8c1848a7d02c21b6c09b88a124ee45cc7318fd882ab044445b8123005e082c16886a303aa0274599890e822300bc1078207116e1a8c1818309007229f430781610db604dc09191c922ba3684a2180b319fa457c82b8152805f183c961802e817b316c6298b7104c22b42017c8b706060c24307803902c21b6c1608a7d0d7e00bc8f18155009602f44f585811a6e22ec94092570976159c45040bd822200e430788b705820c0c0178155017a17ec0ea8a7d02c21b6c09b83090bce1a8c08c8123156648ec14a9021070205a43828cd1170a23846654111805e00e430788b705820c0c0aa80bd0bf6075453e81610db604dc18485e71cde0ebc35181190a1a048c559923b0b3e044430f8b3322e618ea088cce909821f4c3ef8b6b186e545461440bd807222dc53e81610db6048c16886a3061204dc0ea8ab3120102763828118805f00e445b812303460b44307816123ee29f436d81370d460c241fb82f7165237844878111013a56f444f83cd005e02f40db8df901b606d40e641b7a7e61c648e680ff01b63eb41248fc0813b00e445b81230c1e47dc16886a314fa058436d81371652044418483f7013a010c923846328d90276222890f084a227c1e68b33192a027430f8e64834700e445b816123ee1a8c1848a7d0db604dc1fb8285034606dc0fb884708c200346ff81ed104907de01c88b714fa058436d8137061247dc0d181b704060a146ff86a306060fdc09186bf1dda20940f685a9042a032c9c78d51072d07b64878de1113e0f3401780791066226c6fc8e5b1c721c8497280db0736087c38341b7917200360068c8a834747dc16388b70d4600e453e860f02c21b6c09b811902462ca486541618072183c45b8a7d0232048c0b082c703461a8c0e181b709222b6c0f689eb03fd07b635182c70246044445d8131165106de45b81f7034729f445b81a3060a0fa4119860f02c20b1cb1c41a3836e0bfc30781a302c20b1c96188b714fa22540f68232836f048c13188b70c1e00e416086bf23c60c440db955283470174a07860f14fa22dc0b082c700720b0409182bd0921058653e88b70072183c160812302c2068c02e940f09223bb415ecb7b1a8a18d2131d5bb0921068e0b08a7d116e016c30786bf0d06228427d94292c71058653e88b70232048c35181c302c22b6c77688a122ae032c48786950345058613182ff116e070c35181610072048c2488adb1dda2dec412890f166618ac86f83fd1cc9098e45b81f783861a8c181830902c2046409193351b420b440fb806103aa07fe0d1890e83ef22dc09183030c1e05846d08a7d00b607dc2dc8cfc83ef1afc0fb86b682c329f445b805b0072183c16086bf02c20c0c9bb85df1eb507de27d88a0836f197443141618c1e29f445b805b02c208cc8e4868882c300e416086bf13ce57ac0b0944329c21a8c506913882c32d0c5ee83e8823300e4aa5803902c208cc309860f0246312462189ab16d23114336834d044a002c1608c17036e0bfc36d8119184d06de03483b92a490586309860f0a1a048c01c86bf13563124621861f02c222dc1608dc1182e))) (q (ReplayFast.packedGroup 6 0x1b942bb84db0436001c8a8850285df4544adf426f8a764a7c16b81d3009a12a435e8af9068e47c447c829d0dca0f4419a933704e106f69db81d705ae4edc0de89bf095209bcadc932d1f260a841678cef18aa571481790370ba2405a137c26f03a606f49db89bf09521af49e9857d0afe13549b381d5059e46bc677803f2b8a0afe81a8bfb206e102c709426faa9e074c0de82d7276e013425486bd0922196c13795b9059e31ec47c8271002e46d41d5839a84df0b5c0e9804d0d7a49ec47c41bd837a19841cb41bd837a074c47c86bd1bde51c20f7c4a90d7a23e46f58d5f060506f616b81d309521af409781bd0092478c1f0802503de45948a082ae837b4aec02684a90d7a06f4aa7821b84de0d3a0ded2bb025e4edc4df81bd256656340898041056247749e9857d059e33bc709901704aa40da0dec1d311f204bc16b804d09521af4199821b071650f41bd8577269e0afc0f78ab727024d742bc860320b206f445e42e98afa584216bc2e90cbe0bbc09782d70bd50bbe0e988f928e20bbc26a861a85df511c174c20b060a074c47c85bf095253842de86bd14161b02171c34d17f509c62e582bb04df005445741d383a609bc359959283a70ba413782ef05da0bac171804d06a2074c29d91f11a4a09c4089435185d209bc17782ed05d60b8c02684a90a7a09c4a1b932c83a70ba41d182ed05d60b8c02684a906a207d410b827102361b940e9839d19320e9e17682eb05c60ec414182cd26e10e7630b82e305b226fc3c98ad727e234820e9c35105c6013417581c304de13440e989bf07390d46175804d04de0bb4254835109c60d3c1cbc65b09210d464df82e305d6013413784d1059e0d440e982ed0dca2ce4a0e839685d309bc0e982ef05da0bac17186b3009a0ba47c98025022653945d2842f0cdd0e8e69f849084df1af41d1865b24260e8c32d95c103a619bc137857f035509be8a0826e87470f948e9426f87460e9c17682ef004a0f3413783c109210f3617782d705da01341758d8f05c60e9c10b426f895215f413743a38d7a13541d3853b05da0bac02683a30dce0bb417193be87470e8c59c43a785da0bac026804b07a201140ef83a39b1e048a174c4a90cc2026439a8047167109c625493650dca15fc0ef932d22f60d3a0e9c2ed2a9e074c32d865f03aa02141d391d283af196c8e941d3a5760752026c1d303ae0bbc32a82e9009a4aec08941d3809a195435e8049008e01040e9929f0afa3a2c216845283a701340eb80470caa1acc02083cd0562005c8a681d2809b075c13883a30d6624442548735002e19541f283cd0766013414d804b007a47c48a686b30c8a31ec17582ef0306124423d867510862a9a026c65503ae1acc138801709521cd41e6804d011e01148f8914d232e19121d9c6471d5a192a026c2710caa0ac41d983e923e258cc02643e9895213549258502876709c425484e30e6a075c1d183cd15f21acc00b8655229a0ecc32243cd8caa57021d1c655257509c632a92bb03ae0bb4177865504e200941d186b31e7a19141a383cc87cb12a429e8e970dbd0f3632a83b3995e3aaa1d5d41d0ad601c21d1c1d705da0bbc1388025068e2d3417582e9137e12a44098ac72b7214f4167835100e607541cbc367069b33bc48f4347878247c2138c1d70d660ba432a82710bc60bb410b427183ae0bb417782e905ae085a0ebc4a911f217242e3834703ae0d349908891119a0d8c01282711b4d0d8e009804b084e56e40bf434d83ae0d3429e853b068e23e42dd906905d226fc1b1857d0afe15dc26a81d503020e5c021803d06ce15641d58f7f21ea39ac81b814d192a26841db8956872f16ec2e4821686c71af46de41d7869a0d1c25486bd072e3efc42e83630952204c7c995b903ae06021cbc34d0a7a14ec1a382e90caa12a439a8397102656e4150847312c226fc167839d86a20e6e6778482872f1af41b1c4d51b790d361a388f90b8e16ec2e4906905d21954254829d265a4cf4943834d025e3e0499095fd004a0f4402282b1092248fc117887507264edc15c434da8e223e21a3c8f920d20ba41a683630a7a171c2e48655004a011c01d8041068e0aba1b1c2e911f217241a685bb20d226fc25486bd0ea608bc7df8049007604345fe919b059e07541b38cef0016405c11d8e1286a332144d08b2b178232344598a68869b04bc47c94710d7a135c6de42718caa12a435e8393264209dc324817902f609c44098fbf009611ca174c34d095232042e382e8869b00bc3de91e6868f0d9c9cd8238867f19fc57a433d931e3d5a19ac41329610c7e0108013003e1aec2ef8a22860704bc181927c844f089c5994303860614ec29f811d022d0c0e010830317ba52c2182d3b706cd056e64a861f1665051648a814502b50c0e25a82ef0d760c0c4a294e12b510c0e0978303216249f2181c12f24fa0d6c91642fd8d760f1c2ef852485c32c5c9058bae8443121411082e10cae0bf41d880d701960c0c18280d1256e1aec188d4bb0d62033a182c02f0096470497982d707bd0c0e35d85490c360814a9885df138e0bac14142ffa3164dec1b18ad285fb3f94726942d2ad90b8695b82e1045e470c76242e185c24d6411083b101aa032c06b80d10cae00bc35d82fd05fe1bdc9a083430a0213fc09791c7245617ac0df85bd1aee06a499683e482fb) (q (ReplayFast.packedGroup 6 0x73603c807d087e10eca4688ad20b6008c44382770b8e3b3c8e292531b9a3bdc12292ed1e05066603d807900fa36a43d98ec704ee10fa04dc6b9013600bc0e0409b8af606e2000c6b9015a00bc0e08199015a00bc000809b0d7201ec03f807d033a15fc95d8dbd053e530c7fe419d9192234c03d807f25ea22643f9879d0ef222d20ccc0ad0002024404b809b00f601fc03e947f039a07bca618ffd05360a5c0cc8feb0b2a400c11a82371fe5066600080ad03de06640ce93dc83df024404b87290b3602da0cec0970122073404d807b00fe01f4a618ffd053e4aec0ce41cda6420bcc236419d9186234c464855311c506660488c6e829b4a1449d40ada50a2362053c07b00fe24ec4958903014e4bec9db87c91af2244a053c07b00fe01e4495892108964bfc8df4005a38e21e42854001833206740d0809701361ae40c38dbd2c2a1b9c153829f000a0004051802f10ae1e8c18988670752245c4b4841c800301fc03e9027014601fc03e8f71000250740a68e52800b0a7c03f807d000a14fcac780a31b763dc48138fbb02720002002c29f1b7601fc03e8f71204e43440a880a3000301fc03e8f71014e001400080ad05ee07320ebc0fb0a4e4c4a0e9c0a32b810706051945a835f1ac425784ab095a008c3af81af0049041642781770da60704082870314ee479c6c491d31bce39dc6644105863a05dc369810514ed0706b0286d30382479a0a1c2e502850706427809f0da6069c8e981bd9c9a1f146b0838e834f29dc0bbc6d323ce1c0c0a5c6d323a600bc58b82010da6340c0a5809f0c9e2da416d88f3190e31120a5c02f162e08043698d03029650440bb87c50c9e2bc41c28baf24160b743c088f30f2a3114269836c82ef235446c802f162e0a140308c47175e16d401b857082970a142e686d3030e489c0178213059e1214069413f8c2e26fc36c88dd0d3a4f42098c5f321f100e601c8b1681331bfcac3406b81860264003806b0e2504be017853880d7026489280990caa4aec04c806b000e04bc0988d61092104c66849574825f1af4254809908e645ac09785772b064924968412f8132001c13b865510ea1c9c94d922909360704288412b86a60aaa075c3a108d60fd2061c53d22b200bc003835c8133001c047853d005e52b2047c007013e0414035800709520d940ea808f25a6026407584910cb6030cae080e3083a069c039813c81d7001c1b2808f013201ac35e857d253203ac9699575030103ae017893f137e0754677927101d6038c7ab86810e0a2c5c22489aa81d71af425486b7266e4afc095409980d612a400980c3092215f433083d70132046cb09814a8187196cae0817e811f560c061808f00d6011c02080eb01c21242075c66105d1038632d8fe5247e0ac2047c0c32b0633bc0ea800706ca26fc03584a90e6a10742489033079631bc0478a328187560c67781d5000e0d944df802f00d612a435e80c30d66569c070927105e624fc20e81a720660f2c0988d1714650386017800706ca030cac18cef137e07547ef806b1eae0384a0e80eb025e03dc4da412f92ca2c22075c36512ce04f4075813081c328cc52f40c38d7a12a435b958319de07540038365137e00bc0358177018615f449f929902561af42be92990cc201ac00792bf07aa038491b9407012a167424c40c399de07541b289bf083a069c8198c7100e6513a035c00700d6568c37286db1dc2001c29d84a917024cf41774085a4420ac2035c0c3025e0f3c55581bd1a7e4a7c06181bd010a1f8c09783cf0cb6001c1b289bf07a20f0429d84a90d7a0754677903503a6136c7ab81d700d64d4c8798a67034e346c09f916b0aba3e6c075802483af33bc0ea865b24e2075c6b082710d6d075e1b289bf22163e6c09f89b483a7196c9e9406b872201aa042c65b253e001c35e831d013e15fc042827520c2008c53a8c03086d06f68e980c38186001c66d40c38186001c101812f07824d740de93de8187030c00381bd8a762afa0d3c365137e075404f83ad19de40ca097c00708e9030e29d87f50615008e01186550b92030a084c655042e079c061c2750765013637283ee800f001c35e804d03a60b5c08480c3095245ac29d8507025e368a061c53b09521af48f88d25269e011c47c916b018628c4281802f22a1030e29d84a90d7a141cadf9367025e45b4089802f0b45030606080c31cc9042635e84a9009a074c16b800702124edc15d811d0e5d042600382d7276e074c02684a90d7a23e408481a7004e08240258047084e00f4021932d0e6a56e449189bf06ce0754ab884ff1f0228cc9c88c9303de43d20d3d3b7023a12a435e82d7261a001a084c4a903a61af49b3800705ae04242be8c7d0952013416b800703a61af49b388f9021215f42bf8577037a11043728dad22d6075c01382090086069c2bf81d5276e0d9c9968577000e482402689bf081e4544a0383391f0221cc87494f903de185c17141ef9cd63c748839103200e393c49a41d7842e431c01783331e76496c88c41bd8d7a45ac02395a51dbe20c2084c1d30d7a001c254916b05ae046c10b81bd0212138a0dec6bd000e12a48b582d70236085c0e99367108e0f82003d3b7020a06f4137853b03a612a400384dd26ca0f040f793b7009a4a7c16b81d309521af447c81d704e1001e0de826f0a764a7c02684a90d7a) (ReplayFast.packedGroup 6 0x434caed40e1a782344c7738aec815f032424286e90192196c0a783f70b9a064c1ee819101ae032c0be80e1055a06648e886dd02be02bc3e2419983261ba4064814f07ee17341ee81910cb6321c0be80cb01c2035c01786b920b61b740af91c3015e0e9c39784a5057505f6068817c832b299c641828283271b740a780c9005e17341ae83f70cb6321c0358d3f005e458495a86f31086124c8cd80cb0dee0fdc6578e7d062a0a14198832f03263b4c8b38d8283270fdc6579638815f0fdc05783f707ba39f40be41918926446495a417d87ee0f8a057c38d0cb600bc7f288432c2a124c7bd858301960ac47698161015d057e620815d805e539a0acce89281e3e2a064c0c91879054603486250822164c3dd414f8192053c61e412182422a1a0a7c48717dd053632b8fce827319d4136412fa6b20bac1c6802f1cee4e6c15c41099da605fa064c705186903160af913481870a24146905c815b09247d640a39c923a242fa8e9481375194180407f971e054c5a2407d88aa05ca03dc02f06b901e6306932680a7045c0ea8cef0679013e58e8b2f146e2d1c58495171569008606081db1dd10016027857880032364381805310a6000407b8899005e02b2000c8d9000a2324429805300022214475807b00f201f40ca87590eb61d243bd80210526092c8dd81b7117d0086000888500f201f4148400590a6014c475807b00f203e40ca87590eae4f9c46780050db622fa002c05300f601e442980f9032a1d643ab88d90a4e131c1da8705118612144734001800221dc00288d3015a23ac01080c300f601e446c88cf0b0e128c0c981c910a50086056802f1132001402988c911a601ec03f80790e950016002814d004200bc44c402180f601e417b80530042074c464930901fa4e0c3ac4021800a053401088b505ee028c47586b90dce22c4049d47f0abe4c42029c00110ed0086002800100f6236443b88ef005e22643bc879b0eba064442940058dd202b2000c00111d5000e17295048003000c35c80050002234c0e0802f05ca4432000c005116223640008885004200bc942402180f601fc44c80a32576232497a87ed0f0a5472002c6dd11b2000c1ad88531132001446981d701464aec464400591b24b749424003815a00040018ab1000a008437b86f307320e3c05b89bf00f601f46cc8ff9018a03241978e088043001400180010042366404981590f8a014a049c0050002000c0108d991562026c08485990126530a084c0050002000c0108d9901361bc4558859f0af60424aa48093812602da084c2530d7201ec03e86b7071e26fc1948ff88137000c000800500421bc403e807b200200bc04d80a30c8d026e03d807d0b82172446f8ffb0bea08bc7f7402195621ae403d8079228609fc32186412b3a02dc2b280931211001600180010d72001413f86410de61bd4463959c800b000c0108ab10d72001404d856926d6209c5508acc81372ac435c807900fa1bdc379838f10f226fc78183290d6e18f4a2d8826800b00bc0514003805e000435c8003000a0004017807b00fe01f47fe827f0136028c0f8409b80fe01ec03e8ffd0002450c7f992e911be01ec03f900d0be6403a029c8e70e0a2362010c02f0d7200160d081ee80071ae403f807900fa3c24768827f00061bdc37a8d5b228a0a948ed400380f201fc03e8f0904fe3b4435c827b2b3a007c46389bf10d205f47948f190cea216c79182d11d7e13cc0a78f148003026c0018001000a3b448e3802100a6142c25a818480a7000403c807f000a000c768809b238e3afc0108f29119e13cc79140058042000c04d800100a601f403c8d99238e3af478580051eba13cc46740538042000c04d8fcd0de61ae41c9810926d621e402991e482130084379800100f601e476a8ed91d961bbc47740a782ba20ba010c09b0006000435c807b00f201f44f580a708fa54bca2a859f0b46008455b812f030a26fc7638ec91f9a0ca437a40a78d723b440c2936b1ab6007c35b80a70b3e168c061802f0339029e03c807f00fa3c242408c77039a237a001cb7b0136000435c8003014e2ac4a618acd04ee04e41ba8d98814f000c053809b00021ae408481511b320dc423b8acc82a30ddc13b81a90f6610fa084c0010136000c08480a70d7204e421f847f0f6605340d4815106f2248a0a8c07900fa3c3c78586ef1e0904e645688872aca1df4a0c872f0ebd042603d807900fa54bc43382771d8d000e0008079014e000c04d807f00fa3c24768837704ee3c7c084814d0dda3ca490286eb1e59042676886b900f601fc03c807d005e555c37b86f50b0a199405186e703363b94084886110b20e7c435410980fe01e409c81511d7e13fc79340a78136000435c807f00f201f40848f091da20de41bb8277033e3c7cb0a81990436029caab95eb04b1029e03c807f0d16168c7968f290dde029a10dc10900023b440cf807f00f201f478482730d72086a0ccc0011da2067cb0a807f00f2026c03e8f0906ee05d4139827706f21ae405994fd0332086e6dc81ef81461b9a0ccc07900fe005c0cc887d11be1a1c0e6d2d7045e3bfa0ccc07f00f23b446d48ee5101e04cc2d08ebf1e523c840a088451ba9042604d8001033207345588109107e11041d48ecf072a07bc0d68e2d0afe44720f7c19f0371042623f88ad110e10d47ca80470211))))) (q (q (q (ReplayFast.packedGroup 6 0x4cb41af8b21297e075467782be83df00bc05e822106be049c04f88d709521aec95b891d027a06ec96181ef14e21bdc1c7806103aa33bc2ee41ef87e203b20ddc127017a088404f84a9005e1aec8b592f3029656cc10c932d2b7214f415089bf06ca0b8a09ec0bd09521aec6db814b1fb902f632b813d1fba049c18c86b30d62558405e802f0d7610a40ea92f32386052cad983672916027c09a80ec827b195cae089c30cae235c85380d10d3619e435d83110d7604f41ed812f099e4f5209ec65713861a6c33c802f2c7e4bcc05e81f511ae169c37b8385214e03440658b551086049c35d85e30d6216fc34f814b02fe326c89f8f4904c65044afc8c4b1502161c5424077a2aa01dc2f540bd982a466c32b8c8711ae049c35d927f2b82135426b84c90bc617ac2df822f0ac2270c34d86650dba555c64491bb038607541a2802f29ce04bc09e80bd06c6120c7a4825d1a923ccc52c8ab3067626620a5c047025d04fe8578e551c9104f655989a0825f00bca43412da292410c76b41278cea4ab205fc0bf050a049c17b89df130d02fe05f812705ee277c27b40bf825a1b4c05f819d23cd02fe2dc80bf025a1aec175813d223604ba09ec20503e504be36980bd26fd04b609686d3027a251c09f865d0b72049c4df80a5106e1e0c76b920b03ea17a41d782f7025e1d9c4ef813d0faa07e43808aeb15c904fe09e8127014a20dc3ea8783137e05cc0fa920b027e2f0c5e29187075e05cc0fa920b092a2f1a09fc127137e029441b878302e607d417c8127137e029441b878302e607d4905813d025a1f5416c813f0e022f3c5eb8b5917f104fe2dc86bb0cae12541df92b8825f04f40968127014a20dc3ea87830c2e26fc09f817303ea482c13c814b05f21a9c09785af09820ed4521414b978616bc522413f827a04b436989470da604fc0fa94d5029604f466b414b8cba16e409f81f50bd20f641d787bf014a20dc3ea85b90d76130424e92c0827f052c09f82050b7202fc09e812d024e26fc05288370f06482c13c82f70d761f5430b86d305f20c0435382d922361c0458392b7092a29242a185a1075e44b42608bcc827f04f409389bf014a20dc3c1920b05ee535409f414b827a049c17b89bf014a20dc3c1920b13be04fe1808701160d04f609382f70b72110c09e813f13be029441b878303ea26fc180920b0e02291c07b8998827f049c4df80a5106e1e0c2dc844303ea1aec10289ff293a1ada09ec57f027e16e42218205024e029441b878303ea27fc2dc86bb137e4ef409e86b6827f029441b8783024e16e422189bf03ea482c17b89df22b504f635a82d927de138a097c703182d04b6093803105ee4852093c1c1229104065628891175502fe106893902e5029630b89bf0df61c0c4c38c4d005e2c5c05282211fca310c0a58ac900d6305c05f813f0b5e07d43cf9410817f1c0c1108c4302962b240358bf2814b029476b87030c2e26fc37d8c4d005e2c5c16e8987184e1b0c36c8b67013a44c43278417190e310c28e8c44814b1b4c8e99227071a1c0c30b86d3137e2bc48de80a5044235ac0bb812f1591029604e86a880ab4614a7882f48003000402a4037800200da041c001010501f600087d0809f00043e04031a88616e403e85e3006202fc017804f2b26368405294b50dba48ac30b8f89137e08ac8e083250546084486a90c100862d5c788810121ae1634342843c8203111c5608cc1198a1f3c5e440bf80fa02fa076c13d136902fe6d085b9245649646e940a58b7201f491595931b422d8436e937e80fb1b741e1803107a6464c35d85b9094e185c027920904c253842f0946300fa0f3c2a3404f800200c4a77947507861aec2dc87332582464c73d95d32566181c36e86171f1226fc253860124a2446c43d80f11bb63d0c491913f014a013c05f889315be2bec5128aa915de020c55e40bf937e263c0fc8f6480633e242dc86bb137e00c42538601017e03b436e94ef28ea1ccc30392b32ba60f0c43d925123264b040788ddb1e8612e489f8f7f014a248c02794dd133503b64df90fd07ee17b46e9847b017e3e2401880ed2942440cacb87b522e20f4c1e185b9241239ac25386bb24a2040496040ed8b7226fcac9922b28f21b7419290da817f02fc73d407d81da376c0a389b48063374c2dc807d1f1226fc3008031220a02fc2099593245643d4a3c95bd10f649649f58f1d005e470445491030e02111c56e4101937e0c5406c80ed01e2376c7e490071efe06ec09d8126817f26fc2dc8601241239ac2538f8907ee1aec3288da128660efc05f87770202494488d80ed01e2376c21d83b31f92401c1868f7f243a487c09d8285261e3c72018c5b90c0200c403e9209137e43f42538f8907ee1aec18a850d013a106c32883c307a61ddc08092512236036407680f1229a3f24803812d2205076e63482cb15a9075e01791f483a7152c003854c839b082c2f541c1aa9604720d1c65528b61aac79a86f283430ef40fe89bf03461a9435385d9203e13120ced3d5012602f203fc07f18b9066e25894e083334484634419398ae5574611417d805e0e520afc3b516f1053e2c4858f1711038662086ff186902be0178b150dba0d14064951b029e05f4305815f015e00bc4b980e110161e2c9058bad00c20c0452980f7135105f661c815f8dba032435c91bd0cf2) (ReplayFast.packedGroup 6 0x1c01685b91696066c2d1402d801600040039319005a466c36e822f09fe02a41ae402da3ce002e9ea800b090e58da005c65f0002053415682cd18dd001e00080070d66564c0058487044201ac24280548017001c95b865f25b200b498c86b3045e000471183bf0bca1aec00585ad090e00c48c983412a420b4a018c6b3013e0d7417a815d136a039452e8146800f001ca66400b8d6623a2003d1e70cbe1acc1df959329361b6c36e835d23260f1c195957f05aa0b3488c40018002001c0a9865f08de11e491f9620800f054ca668001a632197c35d800b00620bac4e385bd0002369c2474001a6321aec32f803105d6002c4e385b9045e1ac400389bf02a602ac2f583af017e0b3403b807f008a0f6402481ef1f62142ca6381d9247e143408f86dd0662177423d87f7000203a451c4001934200044d740e981f642ec59a87dd0e9a058c12482551ec501fe32f800b00621aec98c82eb00fe271a05fc65f0bd60ac4022807f9b4e4afa018c00b02a600c4ae986b10d662d4a018c00b02a601fc237865f04d6002c237820d02a6197c7b6803105e60acc5e982d5234101fe14a8f6d0d6a142c1ca92d306fd00c61ca89ba801701fc01880bf288601fc01880bf0cbe054c074809f01e204f4a9094e716420d7c2a1894718ba002c0989104827b197c1df85e504d626ea078c0e902a60e52074c07f2b26054c07483a51d9e479a074c2eb0cbe0efc2f286bb091e03a41c080f1258103a632f826b0bc902fe98c822f263208b432f85e5077e564c98c86bb137e0bac05f94e1277a20e46d180f10ece0df48ec813c8063197c03f83bf2b26179498c83c301d200c493389bb17a649c407894e1273500c611791c523b200c2074c07f0c0201fcac983c30cbe0efc2f2815301d22f4c938817504d60e02074c07f0632274c32f83bf003a4c645e9817b037e03a20bdc17b281503a60a991e680ff054c32f86b30b7207dc1bd826b0b7a07dc10c86bb0b721ac4359807f2b5208dc1be8bd302f60e2c07180e902a63f7450d81bf164209441af8937062e28fc7be407f84321acc0fb85b90b7a1ac40a986bb2b5208dc03f887f29cd000610e861903e62cd40c78000846f027c1c584850c2a05ca03fd3190cbe01fc10685eb075e0f6c460407f98ba2c8475d92d5068609441af807f19e62d3a10cc6b303ee0df40a9817517a627547b941f782a607dc44b821900262f4c7b9421982a607dc44b950b0b721acc32f92bf02ea0e041358487291d07de00e815303ee0e5410c80b30d7651cc2dc86b30d624c6432f95a904560d9c25f948b1f02004c1c0915d04d608e2115c5b90cbe466c11b8ef109aa2ddc106826b045508de8dd8520845702cc8ae919b0d7616e435895a903b23bc426a821b090611ec6a48631131a147c12484032155086e5fb89a1149618ea10cc6b30b721ac498c865f2b8215d40bd958f17a63bc425f41f78b72054c347865f247e1a6a0a9c19d263208b4426819d263208b40ae809f16420d7c62e800b03ee054c5b942118f0608620fbc225160507166158bb3188a07dc0e28b6d0f96305452c41f798562ecc0e281f70cae1e0c90680f714b215fc4a041f7988a2ecc41b80a518ba46ec37f8bf518be3c34002808914b10716a2c81508177262408b93b2813b4b0c48740899a7e0272027c65f0b76583c13b928f16164d0a014c38d061d000634b91771ef642cc27280a3050a11a40e28051005202ec0448721009e000416290be83e717c429441f1852a02820f7cd75033b08840ce41bf8b0658520a8c1510b56307a0a8cd75037e306c24381511b1106fe0df802f1ae906fe5888d75256e46f460c81bf137e0e345d481ef1842029441b87831c0d07be8de838d175226fc95b8c19118a19cc6438b37183a196c2d88ac3006e15c20dfcd7516c619cc6438c1d0cb2196c0df41518bda05442428bfe82a32fac60b8523134a00bc588806902a23064357815d044207ba0a8cab902a107be60b8beb0a46306c60985451a2106fe60b8f17134a00bc588834905b618bc18a809f18422ffc561812d18324ce410087870f021dbc40a8795157214dc36d8ba9182601840fb8a4e825b0014093809f005e0d7436e8211256e31744ca800b044a2dca03fc35f00fd001605e8221000a02762438ef0800b07cc5aa80b701a2195c04e802f017a001400992f3090a523a002c657013a00bc05e81ef238200142f183bf090a0f7a002c02f013a00140f781f50cae4e9411089df017a251c4df81270bbe06fc0f88bed0c2e1b0c09641ef8cae4e943328127005e00144ef89bf24be05cc17f8c5c837729dc569400584420274093802f000a4c441c686f5255219f4a5c8485037502760178211082a195c9d28127013a00bc95b8c5d137e199417f409d844226fc093802f0c2e027405280bf106e1e0c244817303ea07ba10cc70305c1084632b8d6d256e08ba0f9c0bd0442151a0ddc02f132a06ec05e8543128e07cc30b877283e7195c05e81bb26564adc01781270d7631740f986f5255256a47bd80d11936251c2a1861921c907ce8bb869b005a352c02941f18cca06fc15e405396420d9c02941ef825a1a8417c8b408377049c05e82211796027c017899506ba04f636e8052817b02f42548221027a06ec9db81ef1702195cb1141ef827a02f4093802f0442027c0f784a9053a)) (q (ReplayFast.packedGroup 6 0x676008939683370044a39418f802249920c5c01125cd05ee008942882ef004434c41738022478a0b1c01122d5055e00886e6829b004435b414786563a3209ed55f026612bc27140898112489a09cc01102364a02098cf4b2a660ffc2058e66823f225c24840f387920f6c8c940f18c2202ea070c5310175034e0088d3680b7070402d40c9824e479a063c3b9017502f607b81fd036e51ac3a340af819211340018c37015e0382035c127017a2a5c018401b805e022400d838d0dee1bd433e8485059e031c2cf8cd500d60a949ac40c7802215dca3991f2817f01ac004401b863a35aa008c0c70d761b8435f8011007a084c96f81e30b59004606980c7083202fc0ab801b018e004435d86b90dc21afc6ca8a030ec20ac205fc0c70dc61af435f82070dc2004407882b100361aec35c86bf017d034e079801b018e004437186bb0d721af437086bf0386507411f82b1131e034c05f40f3819a031a078c761018d03a660b8d53162d0396a5392e310c9034e35e86bf022d031e3b487251aaa36bc008825b1b49006e35c86bf16421da430b8dae80233bb400886bb0d7e084c362801a817f280c6b840bb99362b9c0019206815705449bd80ab0dba466c0ea8d49005e258c08b8d670a1a0d1435c8b1d0b9a07f41808f510f12084c3978ed30fb639dc26191c3093a18346cb80ba815700bc58e8a5b01fa352408b81d51ec10226369808926f60224055809f014a20dc40186170da600bc9e080b583fa462a055cd6b0112015636991d3013e00bc002848500a9022605a8d6b015600bc1aa80b501120c7405288370f0602fc38181fd05c102fe369802f11222bc406940b58da6049c8e940ab8da6205a044c6d30112474a045c2f123f502260448105013e049c6b540898da600bc05288370f2e022c4c387c515e20e140448677016a189c133918b0e0602aa05ac6751c9a15ec69681a3018e02da055d289175d02264c3808b15e204e404440a3a47e024632d8c0318dd01fe32d807e8117029441b88030c2e1b4c3818d8926f6474c0458d6b145a4eac64d84891bcd022e36991d30e06029441b8783137e00bc0ce950b0b220b82044ca7702ee35aa03fc3b11fca0b340488ca30f3d01de005812c80b3378409d88a30a5d013e55782e0800f392c0514003800e000c8bb402d86121b7200bcc6516de0e1c5da4007a336000c09686570d3611ec0038413092a00b2003c6570006013c096869b08f601640038077005a11ec228801680ef000c41140078006277c32b8003000e50fc096869b08f61aec3478e7b1b4220844ee92b880b3539c027d3d50cae1a6caa58003025a013c29f853d0dba38f423d8657005a116c16a918529e22ab473d404f8cae1a6caa58b7f2586000c096847b09d6095c02d8413005b36843474017a43a1a3a003c01723825484a81948e8007022c2dd802d1f1e001c36e835d000601646d38088805b01dc045919b0dba000c2dd814d005a122402780070a8a0d7459d8da7041a4afa016c077005a160c32f927e80ef022c8cd86dd00064b0c2dd814d068a4c6432f85b9045e1ac403f85fd276e46ec05a800703aa20d403b80ab0bbe4e3c05f82cd0d3654c4412889f121e46b42718f332b121bdc07a838506de062c52c83eb1496268205fc02d01161acc35d85bb0bfa001c41a8923016a46ec9db8493032208ac9ea40ab811602d40168003237616ec41a818123360754961814d2632197c2dc822f0bd6450426c82a9059a1a5c0c88ca10bba1fdcac386cd14b1000e04585bb000601362fe8000805b022c32f85bb0d7622ac9ea84312b82000c01693190cbe17ac0ef804c805b197c455808b0d7610c42dd95c1000605349cf86970dba16e4358820b000e00b437992cf07260d5c1ae40a988261512045c65f0bca082ca7380a92b26466c04584131de1022e054865f0bca564c18f8519011502a632f927f2b2613548cd408b8cbe1794ac9820b077e4c6435d86db23364cac8c286dd06ba022c003816f0a15022e292863f065a3e1a03fc65f00fe305c0018baf01161794ac981f504160ebc58b899524161e248cd87db0a1a32dc85d886d12ba51ec4f9408b80fe000c32f85bb029a022c1058361039a45049f6408b80fe000ca7385bb000e466c02c8da70107121c2a240598b7a16ec98c865f091e00940ef85ea809f197c0e6805908ca4fb2001c65f0d7651cc02785bb000200bc105954b06c2423c0e68049228e000a027c65f0bca564c1058001009e116414c407f8cbe17f4a90807f0002570441a85bb0ebd01fe9db8c270bfa26fc5d78b170cbe02a42dd80b5000e20d403f808b01ea311c61a8c0514aa2354041408b8cbe16ec2fe8007106a01fca7386dd016a1acc35891bb137e2c5c9db95212632022c37b8181191203cca29848f16ed02a68cd959309aa5852045c18128921acc2dc822f011602a41c983430266004c98f40a983aa086c1f58ee31961022e0e289fc80ff36d40f295ef072501de0008077059a31bc6be40778002053432f93950fc901560008355013e02940b9883703ea0842018d1e70002002c59080072632197ca0982210dee4ad4141822f18ba0e1469a848718de48fc06880cb0fca54c40fa8b49066e12dc618402d86363f542ba400b9642001c000931900160e3c1af8231013e1bdc045400ba722001e00594cd0016) (q (ReplayFast.packedGroup 6 0x48fc2c184b1025500260de8008813f0bcc41e4015823a073400a408982120e02040c081059a31bc8f3408181021ba48f34081890a155c09f80bb04ee027c0008aab076e02049bd837704ce47dc04491e7020b032c63740898cb60ac40fa937910022034a9e866527c24de440487db23ce462cae096091b1235a45448088810309dc9bd813f013e000455585b50176099c32d80af0aae4ebc1db8149103202043ff8104829316d420f93af076e0f9a04fc02f013d04fe32d91e709da1a6a00cc29b042e011c00c40a5814a05442ab802903fa0482094c4af047d04161c482b080a722040574015802a014a018c015006103b600a80ec8193005462e40c5802a2ee2052c0151895027e00a8c6a812700545ae4089802a2a02035c60b0175003e1c686f7237a0bac017837d02a6066c9658093047e05fa005c015005e01ac018800b256e081410682b3001e464c8bc84be804712ac0574015802a008c36980c9130d015633a92d880471b4c8f38055002b00546b5401b953202ba00ac535034e1b4c0948089020a1ad404f8617014a20dc401878300360b3c0fa85db0baa0ebc3528023002a03140a44023813e185c0528837100604a400d82cf03ea175435287830046027c30b80a5106e200c094801b059e07d49e086d303ad008e17c86048037008c08286b5011207d498581a7025212ac0d7824b0c2e02bc00d86d3027e107c1b39102827f041404481a7027e196c09481af15ad04fe95d80888047041404481a7025206bc011809f8112041409481a7013e06bc18e4105820a07ac09f80230da602d209fc089025204fc167857f04b2069a09fc0a5106e200c30b80890252069c2e686d303ea3b4c39785d50bb616c41d78023027e005410b8043084e011c0ea83670ebe060ca54413f9da608dcadc40238c2e029441b880327824dd200ac015003e008c101890c80371c0400d411b8236085a098c813015d006e094963d011204a40d3802f161e303469f801b02622e9a00dc1a70b9a34fc00d413182520c74167864d014904a640e82f70da60d9c24580bb109e069c73e81d3026103ce2b680ae817b0c8c05740b987f6100c71f82431cb5015e0799460806704a47328e49056a209405d82571cfe124423c91191086032c001863f0172243c44f8033005e0d6c160839514e20bec05e40338066015c44a82130e5e0a144548e8f08d6111c4208741020206d46cf8e048253095c41280bb112a100c1fe8491000604a47a0813e8253012c9418de3155a085a080cff5200a090470540f782ba14f418a951b000600bc37b93110de60cbc64491f725861a5cb1c82131da647441428091090a459c9c78d8281cb34740018d2881bf0ed405d4019855a00640d440dd81f24f9c28a8ae081af19640ab407d803e2c32033d451015d01460fe80bb0c4a01448fb901880a3035c0fe80bb0c4a01f4840806f1c6a01a402885cd01be0f7426c8f6709aa132c25e80dd10de3bcc065806681bf0bdc2e6845f1de6285c2a28f67097a21bc06ec0db01ba3eacac78fec81af07f405d862500fa42044df907300a20bdc2e684e701ae116c228845f20fe3bcc50b8f6723ee406443280e50e423eac3d384fd09fe15b483d9083032e0e843fe8fec81af0f7429e836680fb143405d862503fa466c4df907305ee0d9a028c0bb0c4a07f41db805120f201bc71a405183fa02ec3128445076e037c2e6806901ee014483c906d07ba035c26584d500cf124488c819123c2420c2b68f2080a303dc0fe80bb0c4a0edc4df806700a2017c22280df0b9a0b1c8399079112a0f7494184cb092208bc3488253210a17b40ef9075237a01f4a66862081ef02ec07b840103fa189484040f7817607f4312907a81bf02ec31281fd076e41e40fe80bb0c4a0edc2ed88071076202c3c584450b9a01bc71a80bb137e01a406f812911ba26d206fd3b70fdd02f65bc815f1705021e37282b0805326fc1398c2f090a09cc6178029185a19cc615814b1626021c6138275185207f42ff807916ca202c3c586ff24160404619402982962c4c0438ac5184e09d46148273185e02f461580df0bfe3a745b286ff175630cc01486ce817b196c643897c810f309c04382791625021e17b827518522c4c1398c2f04e219cc61685b5050a309c4658213010e01845d580370dfe15c46194087934e09d4614820104e630bc1428c27180229440ea9589010e03dc05e8f511db6175c05d4271850a309c13a8c2904e230ac13f8b652a962c4c3628ee710161e2c37f920b060230cc5d588fb14a203dc4d3427f84ea30a461585b301be309c13a8c2904f22c4c10093d1267109e6017897c84eb09c40018c2f04e71c146134271ac0a30c20a5c02f1add0046008814a825f0044097426f802214120cac011032909b6008860884d700449fd4263802250ea130c01125e107fe00881fe825700440954259802236f2067c011019d094e00887ac839700440e5425180220d2a125c011124509160089376847f004454d42398022271211bc0110ea508b600886228457004453342218022516a10ec0111d5d086e0088280843300444744211802233c2105c01113b1081e008934c83ef004453a416f802205ba0f7c0111b45079600895a483c70044ad441df802257620e6c0112c4d07160089360837f00447d441b780224ae20d1c0111bb5) (ReplayFast.packedGroup 6 0x1bc0ea84d929324504009803f026e14b40a682f3025900fe0c5848507c1004e00580c900260f441eb803f0092011424893b7000219cca6694991b0e03cc1f8812d2a8e225c05c412dab3e32c4095cdc5020a3b8a079c09d01e5047602d82e681930474064812b079e1834555412b823a0404064411d8256047437f860d18890476095811d0002183462f412b823a000c094c0011b01047608e81271fa6040407b8d38824f0f3c884411d8d223f4c07880c509220f540b6411b8046027426f411988f2212205dc40d017504261fe80ba80c7018c05d4105880602ea034c0690175040630c80ba81ef189405d40ef87f602ea076c3bb0175039629580ba81ab0fac05d40cf8c5602ea062c61d0175030e2a784ba817f153c2d140b98a9e0612057c56f015d02d62b980ae816310e405740ab8b3602ba052c55b015d028e0bc80ae813f15ec057409d8aee02ba049c4b1015d02464df872a811f0c240b04089937e0992043c0e5019102164df8e9c81070004250407f800258a203bc02f02850156017952c808f26fc698403d937e097a019c9bf0f8d00c64df85128033000c202400f91da02c2005d1e70002474a004c04700123c1c1438f128013030c14540058e6a138c37290a6800300240178001137e002c0578c97000a000c0078b1d007a00cc01880ab003100c60048001137e325c0028003001e00f401989c30062466c96181d51a9246ec05d848322821354265808f055100f60178b1d18a22b3c62c8bb500f24f3c9f1401980323372019cc970016000402a400f800200148cd80031386325c004802f006600f48e882132386003c0ea8c95013900f68fb803300ee024c000803d000a1b748cd80031386325c0058009005e22540f1939b065e0ccc00786f709f608e48dd84cd017626b4737807f0c32572203fc0690d8a389203bc093000a466c00189c3001200bc64a835903c608bc57b8ddf113a46ec265806d890602ea019d1f7000200f40028033000600bc10986dd2336270c0049639065e078c03684fb0ded01b6002919b258600cc001802f0426270c005800900ee115c05d8005000200f48cd80090dba03dc2c28625000600bc10989c32c720ccc961850d192e26fc067849d099a39bc4cc806d134d01de11c88948067000464b800b0066015669f807f032a003a019c001000a1b748cd89c323ee4b0c001800b001200bc0c080331da6470c8b389bf121e37842e18f330c1a3a740808189148100ce4e18031020a0aa2018c001000a466c96189c3192e475c8e88894801f000400289c30cb6000c64b800b005e34fc03f8aff04a24dc2002c02f231600044df8c9726f60014555802f0012032424380bb0c1607f40074005800200f464b8005005e195c7e789c3090a0244018401997be281c9d68d1e801f031474d918a801700040078c9700aa002c34b8018801700f400180051156002a00cc001007a003c64b8009025212142bb84ab1a5a00bc00c8d3f1c1e04641358926803300bc00791f3003212ac004803280ab003c2558019001200bc96c865b0cae47cc645803381a2033a007c02f001e193c32b865900664dec55580550b3202948c5405580aa003a019c00f0066015634986f28067466c2cc8082803334b405b400f800200f4696802f00aa003c001800511560adc018400f8032003c00080552c1212c434b826f044208ac9cf4019801200bc007960909621a5c63780d10426033a007c485090e31bc06880bb07ba0f8a000c0090002003c00c8005071a0bac64b931106fa0184044856703c5006600080090465003e00c865b0002002402a92d9001e1a5c11a873b05550066000800916aa470c3cf4001801200bc24384850176325c04f865b02a6066c4e190a70d36035406580d10cca4e8c043826703ea000400c80c926f62aac305881e803307d405d800923361b7437b801904d201dc051855f011100668cd86f71f8e00ca000c19b0cb6429c065808703ea4e8c13380850d36199406880d5005e054c05d8009071a00049af837323361b7405180b5003201de03b8a5a816b378c0f7407794ae01dc40f40a38176061c05183dd1e92098c8b340a389ae13547a4409f8126027c4e18003005e084c44a408982fe44ec0778088813f018424380bb090a0024064937b025a2aac0dd941b089e155a049c485090e03440c8403d805e539c01e408f805e0202036c02f12fe0b743a7897900da283a044d18d029902060b1811a806702ec019807781722092036c20124161e1c3c088150f2a0b7429b404d8b3202ba01ec02f007a049c03b403d805e2aac05a8aab00120324492802f23162aac4df87fb2416024a004c6790012587c36a803c808f4174777828920c900f6243803d2826241401786dd00da084c0178b211c5202ec0348422807b46f433c95dd1f4a05c200ac0ab18a100269259412800347dc32d8081000200249bd804d23ce0e3469f808f2a9e155c00a82ab055e346c49e9501002605c409a80ec802b196cae080af083e00bc69f8aab03ea022435a82d905e600541d783b70176115c11b84e0802b4de48c588010ede467c681913314c9002600080bf23cd00068f3865b0102063408e8015010247dc32d91e703360e340048001014600f42c18d2d247e4e7a01ec65b013e11c409a8251042e0d7c023803d01d9028e32d8fe50146)))) (q (q (ReplayFast.packedGroup 6 0xcac8e195e103c20b0c6c885ed0d620ccc00095930e5e3b4c10f80c30916005401988b91cde096c0ad8e191c2e386c9208dc680670704000897f1332054420382dd006602144e64043a3ee002c22b81c12c72243c6f081f5012a010c51a8f32808758e48fb800b038223ec05994fd0086017c04f94fe808700040658043092e073409740b3829226fc0b181f503820e141948331029a2acc4bf899923f205a40d480430c66085a04ac9bf0016378400081c10d62043410c8ab30e1225fc4cc838523f205a451a81a90916032c24b8b27153900460a4800103820c542a2800b23ee1244776857d027a0044098884b10be017c08c86b1065e1bcc300963908f6084c24c8285039a02546c1401182920004776849123ee1514266809b2c72243c00881e5039a54fc014882501aa170a04dc149065e094c37a406188ae305a02fc0c90ded00c608881510062254c4d589bf12fe07e404d8029016a26fc0fc83010f121f6ca8f8135135a000c8654031937e0544088811700be07e418087890e221f6c4528029016a01a403081671a9a32ec06386a7192a000c018840880bf0a144df81d5162e3ccc2938f61016602d401493b50dfe1f74591874d0002059c168805f1bbd052e05c80d32b3d050e2ce8a9c827f034ca4b820101f6083a095d41d019a503c54140ed825603b209cc09f033504d60638cb6822328d4246811102a104b65a8833e81d319c4074404f92d6013a08ec5870b1e3132087c6f70652053206fc151018e037c603400b8d5e002a001c0030015006600c800a821b0fb4005410387f2002a072c63f0015038629f800a8183539c005407b80f6052205ac6db001502ce00580cf163e03dc0018b1880ef070403b4089a352002a030c0e501c2305a009c01300c101ce059847901810186077809d004601cc03084dc80e7002c2a081d52b0e040c036800b0a820186081958703aa003c0448e2080b7016c0a44013801602d4039811b0a8204740098131239226dc03480608027002c0098130816b002c04e81b880e701cc00580490a820274b0a81cd0921022603489b680e7043c086803f136e03bc005807300d22c8c56a8bbb03f2018400181db18d2033c044406196462b540fc821318ae03dc71a403f807e0182029c57f0162008c0518053299602d208fc0691ce9040ea5f940f026103fe6ab8001152503e6058802881df46ec00540ed9d6a3d3a057c09f015d031607c81c9018903ae00595c30196118c18384908183478407940bf8466434c0bd40a181a6047a02ec02f004e0e42015c02b1dea2812015c58f0269009e172802b00ba030401381c1005e3bb40bb819f2a0900ae0e0802700aa03040a581f105a1009e00580c102720b940e0802f221625440c3807705ee095c44a882500b60c24273802700563ee4724806323ee378406d890f15661cdca53402b820a03bc0158e3e804f002c0608139038201dc44a82570612378402d84e7104a0b94017910b12a20bdc05081d9121e2acc0138243049203bc72d802b848a17840b9804b01a6177c9958e2e804f061c0ae80db294e1cfc8e6810301fe009c076802b1cfe034c0db40a1818204e40e08077112a095c184805b05ca00bc88580b31eda54140ba80a301a602fc28584b3027e028424840c1801604b40e0807705ca00bc0168e01221604e402d842b03aa0304001824501d6243c0a88c9501ee031c86f8e7f048242ba075c00b038205f402a8e2d18f207b431f850a81830b94096802d1c02016c2738139038200bc88580770286142ca8288670182052c16840c183aa243c6f088251666033c060815302ba529c3a291df0f72057c0758223036a1dc20afce8f0482438a0aecfb31f81054e7dc9093216e06d4a5382c923be1dc20a1c2e5025a00b4700805b038200bc0a1402d805a002a096c00b038201dc172802f00ba45bca07805b112a02c40ea85dd02a2054c0018e7b288648ec345812c82a7082c64a80f7018e091c73f414b83820a5402a41498dba002a0a1c1ed2a0904fe10486d68273503c0e1805c826b16244f2412d83aa177410a95870d9a170a094c00b2376000c248411d81620472093c0d5181103ce01180f28063033c01840d78b02035a042c61f0109038e06f951f10d9032642494fd15e503162da83bd039d02be05180ae81634edc005408b82524f7201fc57f0146008c05a808b126202c4945402581c6567a007c00b001e004e0018126801f002c0648013018a003c36e91bb028e12140b983e0801f032400580c5007e5104009857f025a04d425380251f4e085c0838541001e01f209ac0c90026048c062800b025a08b48c9803f288215fc03791fd04260184168814d0436357c9db862d15b600240d4813f2b1e22e407b86f8818b048c06480c508f605ec30140c5801600fc00981230afe032403781350d66171443e8d5f276e18b403e845f090a04dc77e8f9f0fd64d6c062817504f503162bf862d0272002456880c5159504fe4bd80c512ed04d609180c902f61802004ce27020a0022096c3c10789048ea4c800a807f002c7e9803e8093466c005403f807e1244091903e807f002c0648001276e19cca4c8d87007e5334079403f807e567c2428de2808b002c36e919b05820d7201fc00b0192466c36e82c1002600fc24283e104c2051c0b9403f801603249db80012336) (q (ReplayFast.packedGroup 6 0x1e043ef80490a1a02c402e8af3189a39f40e080f9023a13d4a578213155e420c0828e32809f0114009804700721e0462681c1162e2ebc02e80b1184e128c364937d0b620144a4f81288073070401c804f01ea018642f812880a3070458b8e7d0162084c5578087203201440474047816201740228af30382004c58b8e7d00c2018c03e80470afa217c043808f024602040289019209a04748ea405180a23252047caf300520474893911f02123a4a023c04500ba0184031807d00262ebc0e08b1705ba313402481291d3e023c26a84c90092143473e80b1010e01b40238e6f00521f84099821d09461b24758408f825239f405880871cde04cc6f1813c810f39f4007806d01ee325203ec57f26b606ac0d88129012e01f405c4061802601145d781c1162e0b74626804900ba03d426c84cd09ae00e43c087df00c2018e0ea81cd07e1018673e806d009214340588047039a00f2023c029008e047436481270b85017601180451cfa004c0588061017a563c014805d135601a483b405d81ee0174621808f29c1018603980b10b49017607b8101019e021a023c08f029a53842e08c951a9203dc0484013a3ee011c02e91f70026011c05894bf001e02645798e21209a01a4015405d9cfa02640364047808a04ac0c380b100262bcc8fb8315097a011cac7805d00c2003c737802b1d263f648268f9100c61e6406d81b280c3543cadc405d820e02e2023d1f70afe03ac0ab403d83361242009c6ff00250066003801900631bfc62240198cca006200bc6fd16e1001e02381510062040400b86690bda001c58f89b301f601a40ac85f51cfa39246f894eb045d001e01e80470006054401886e90cca36040638069000604042f6800b000e39fcb16822e807b000c02381510062040400b866b0dd2199402481d1136226b4286864f03fa031c34d9559058e1dac3dd803d0bea02ea023c0b1005200c406a81010cd219ac02380b1005226cc4d889ab01ca162a023c031016200a406a810100d201249618e888063005c33480310dfe3122018c0ef09120124286800302a21bfc6218b17135630142d9860d09dd005e00b81c11659001e0348006802f19ac33485ed0dd20c540548031004e017473e8047044a040433d86ef0452005c03480e51d25011e73e831500ba009c08089b30332047a018c0a9062a19ac33485ed0dd219940188c6100c20e440cc8bb7008e1e3c40181f315d208c462990611dce2b42030c9b3062a0b9403b910b044a199403085ef016a00a4092832680c33ee40928029016203840a890b90a4e3122018c0a9062a19ac3748003016a00a403089b118a204942d982250c1a00c4172807722163ee2018c3150dd22ed400b82df0061018605483150dd202b43758060815302a408540ad8cca05aa030c5ed04660a3c1c881f280630c5436380310f1e1e4441588110bf202d401486ff09e2128c24f84e900c205447eb9297023502a617b80a5862a030203dc00d00f5026e4df813e812b26fc0624093937e0372047c147029102160478148807326fc01c4037937e00da041c9bf0b6d01fe5be814880bf26fc4164059937e289a02bc9bf125d01368b38148809726fc6a64043937e0592019c9bf060100c64df83208037070402e4019817e180a00acde100b204ec12d80ac801300240f44011937e54da006c0490292003407080b10002070418a800b028647dc2488eed0932032c0088019037e05bc00d814b006613ec37b832f0c0200540ff80308067052400680e10002124400c801b037e052c0b7800b23ee00440a1849901963bb40e08315029a026c1768147002a4bb4018c21303520a146c14019801a1ac4359809b00321bdc27f83428033052404d8011000200340a180e10932032c776849123ee002c05881c1062a0cc428586f10c0600540ff8213050a07346c14015801600043144011806600640188015001a038405880010382050c24884990196585c159865d0d62079c2dc809b00fe040c026828306d6119ca988581002100ce00a800d01c200042f0849108b6055a00dc149009a024c0874019801a038400a80b11b4246dc2dd8651003204340199319038a53c498b8115003500ce00680e11b420054025800105fa1242018c00d01c22a9200ac0011cf6005416892e10b2a197c98c80831671005673d80150b2a197c98c82ab01060a0a00ac00d0162038401886f709f6026c00a40318292003407080b1065e005644a8011019a0054a24400d801a02a4018800d2392115c265809b154a2252018c00d038200c426584d500ae0202018c0a9001900563b081c10dca1cf2008c1c103aa045c018825d129e3d847aa8011049e3d42008d2091bbd00360088457038247dc0068015022e23ec01980432c724dbc0aa80e71b42186c11586372a61010e0a481c1022e23ec197809b0dee017c0738d5b014a2cfa019c149137e0704a7580f5001a1434000881b2c72026c117849d29de00cc02187890e0a252c096830080871f6c26181508067070458b89ab182e013c9d38cba802b0524006801123ee010c197809b29fa1bdc00a88fb1ab606a406580b6802b0044006804301361ac48fb800b08ae00040e080332b26005404281511e66056c6c6824c810b070400691f7001600040748dde80670704018894f04ba377a00ac14903820cbc37b809b2596) (ReplayFast.packedGroup 6 0x7543d985a5002614bc8ce8139029e3e4409d8fd88027007c0ea80f50066069400981f70fed009600180b5217e424c0128fb9028204ec8128f6f03aa06940fb4025838204da00ac1c1000a0b1c00980f5026e005200bc00d0382005a010c003003e00340e0801b0d8e001c37480b5003a089400480290dfe127c0928c430b661834922802d1f720b64885401d801a0704119401b8046000c00e800d005e070400d8009136e2dd453080b50052561c049401b804a00740068027000600bc05a801b004200ac28789f08043149c28d8020804f000c00e800d005e18342d9800918d202d406b802919d6304200ec03b005e317a002c0890009006e00e89aa800b007c001804901c2003c000801b004e0024008802903821b2424f86ff18862da40928005188a19cc62385b5005a01dc03f8e051bee090c11e80551bf231e46fa402d92e22ebc16f91ff00bd009e00f808b003e000c00d8049001e00040708009002200a462681c116ea009c0e39587005a161c57984211d2616043068037006a317a016c01f00220024000809f0272035c9218ad5182231940fd8120804f007c000801103822dd409280090126010c53087470faa4c0c06b8c108037003c0008ea0800b17b4306822504663922001c00f000600ec0138e7d005e07048fb801b144208a4002897101ee01a47108e7f039200f4016401b8076000c004801b018e00e44d6865928da00fa00dc03b0006006c73e804101ae00b4736910f00d203dc4d64041807600bc750803f800600ec00d8e7d00d200fc0ea80f7192a385201fc03b003639f408f403d96be2cf201dc01f0021001600280a68073001406f4037800a064a019c005010900b600283dc805700144f04021800a333a008c00501fe054404581fd001e0124000850d0022008406380f7010632c2010c00502a202d40148a35093e130c01087dc802300440078489000a004404580d301fe07f40a880c701ee00ac02c809b157500ae0e68010804b1a440074011801e0044045807b01fe00cc02486730a1a0094602802b14a9009600281510dfe29846088c65012a26da008c02500f600340088139005a142401ac005016a00a40a880490ce614348c387d3233e00d46028c4d24c2311a01ac6ff2266304420f8c64805b0014045807b005a0542008c005011601ec0a88011005b0ef40c986ff1809004601980490ce61434008802c806700342844025801e00140458151018e003407f8025188a301402486730a1a311c016802b14aa04e49e1886c805700140158150805b001462391f711aa054407f8ac90402012c02b806501ea00dc52a8067175d0096002808b02a2031c03d951f1d4a0044002815101fe0094015c0fd034100960028151018e0094339802b02721cc2015c00502a2038c3ec87cd282e2522008c00502a203fc37f8ad5136e08040084025886600360068023803e022a006c009001a009407f95230045009607f802301f63a7a006c0ff004603ec0528001001a26ca011c0ff00f203fc0fe880b00431e2c019401f8006003a00ec00502a2145401440139bc200b444a400f80f635ca006c00d008d00260a88005804a01240778061001e15f4134801300120094077802301a258cc0028070802700ac077800f0afa01240048001016219cc012806104d2004ca66805b003a03cc02e805100c5003e0098009005602c400094cd01de016c339801d01e60094030805d00a2008c271806f2282003c6f1959f01da32c2007c48500130094015806100ba02c4077805b00a2008c0098369092211142be8211127e1cd4425826d28f2491c037800f0042063c938801f029a170413e800904ba3d8481590191dd240a401a808d03b9009602e8049016203bc26b80390076009403d94cd00fa03ca01dc05d0072009403940398026008c015803905e6068c2e0819d2a9e03bc02484d7007900e602484d702ae02c4077805b00ba2bdc26c8051009a044c01d8041007201b401f84911f3e0844329825d04fa002201fc01302ae00ac011819b0d26193c9e3819c807301740158049016203bc02d81130076136402694ef00a201cc0278062805700e4077802b0046503c068806f1096124a01cc0ef00ea00ae03d80ef008a12442be844500260284024803f00a202c4015803909b2023c03685c301e22cca01cc0ef008a12442be803f0162046400980a100a2008c27189b9001e089c040402b8162046400980a100a2008c25e958f004a567c271803901b2003c8a0802b1e5e41344378f90808b021c058803f00022bcc028958f00a601ac007904d005601140a24087816200fc0008af300a2014c0358115001e020682690490aa23f9a035c0b1007e00045798013112e000c07780290b86325408e80d500d6449a029c013112e000400180ef007e0144058808f00da170c0358c94807f03bc02980f3007e0274039807d839601f4058805b28d210f4103849080fb008c2718d87040e26e2029c073016201ec2d2403f813a01440118013015e00fc0518053035a02ac1c140518026075402484570141008e009804908ae008c05081d48047012426684570046048c058807b00a201740308063810e023a02ec04908ae028400940518092115c73e404f82322a72023c70516d1011626c8039801e39ba009c07b01de004c0ea804e8027011400980470072))) (q (ReplayFast.packedGroup 2 0x2da462385b5005a0154133953d10321d5c98193e7180a035c52a4007800e00c400d400d83820062003c01b1d3e007c00681c10042001c3068b6a800f000c00d8021003a02d400681c1026e000c00f8005002e003400380b5002a009411d80131cde00cc97b4013800600340028017016a00540e080070dd2) (q (ReplayFast.packedGroup 1 0x31340028c110cb251b4ac3809314c1001601180050b2e0954090400d80063a7c003800f001a070401186730002012428680b5001200a4364849f0dfe) (ReplayFast.packedGroup 0 0x2c00f80110006001c0078673000202d40e0800d001226dc5ba802918ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36233 : (runProg 6 (evenMask 217) (s36233,get4 s36233 0) p36233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h32 h64 h69 h76 h79 h84 h87 h94 h96 h99 h104 h112 h116 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,Z7342,(R u1 Z4 1)⟩,⟨Z882,(R (R Z4886 u76 76) u112 112),Z882,Z882⟩,⟨Z1827,(R (R Z5599 u32 32) u96 96),Z1827,Z1827⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6760,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩⟩,⟨⟨Z247,Z4111,(R Z7562 u116 116),Z247⟩,⟨(R Z1074 u69 69),Z5027,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2023 71),(R Z5680 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,Z6862,Z2863,Z2863⟩⟩,⟨⟨Z462,Z4543,Z7755,Z462⟩,⟨(R (R Z1314 u30 30) u58 58),Z5323,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6969 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4787 u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5463,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z6158,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z7136,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,Z7417,(R u65 Z32 65)⟩,⟨(R u20 Z922 20),Z4927,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1885,(R (R Z5615 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2680,(R Z6791 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R Z296 u69 69),(R Z4286 u112 112),(R Z7595 u116 116),(R Z296 u69 69)⟩,⟨Z1114,Z5053,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z5705,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z6889,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,Z4619,(R Z7817 u116 116),Z496⟩,⟨Z1363,(R (R Z5350 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2252,(R Z5840 u112 112),Z2252,Z2252⟩,⟨Z3372,(R Z7009 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z687,(R (R (R Z4826 u32 32) u76 76) u96 96),Z687,Z687⟩,⟨(R u1 Z1672 1),Z5504,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6446,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3610,Z7199,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R Z7466 u116 116),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),(R (R Z4966 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1922 u69 69),(R (R Z5631 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2761,(R Z6811 u99 99),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4426 u32 32) u96 96),Z7633,(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5236 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5748,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6915 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,Z4683,Z551,Z551⟩,⟨(R Z1392 u123 123),Z5385,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2282,Z5860,Z2282,Z2282⟩,⟨Z3425,(R Z7051 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4845 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z5530,Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6713,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,(R Z7246 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4019 u76 76),(R Z7510 u116 116),(R u20 Z155 20)⟩,⟨(R u20 Z994 20),(R (R Z4990 u32 32) u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u104 Z1965 104),(R (R Z5647 u32 32) u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2818 126),Z6835,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4454 u32 32) u96 96),(R (R Z7716 u99 99) u116 116),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),Z5267,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2186,Z5780,Z2186,Z2186⟩,⟨(R u126 Z3204 126),Z6938,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z569,(R Z4746 u76 76),Z569,Z569⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5432 u32 32) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2326,Z6034,Z2326,Z2326⟩,⟨Z3470,(R Z7080 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z4867 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5575,Z1761,Z1761⟩,⟨Z2605,Z6735,Z2605,Z2605⟩,⟨Z3718,Z7299,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,Z7367,(R u1 Z14 1)⟩,⟨Z907,(R Z4891 u76 76),Z907,Z907⟩,⟨Z1834,(R (R Z5603 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2668,Z6767,Z2668,Z2668⟩⟩,⟨⟨Z268,(R Z4226 u112 112),Z7578,Z268⟩,⟨Z1079,(R Z5036 u112 112),Z1079,Z1079⟩,⟨(R u104 Z2068 104),(R Z5688 u112 112),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R Z2874 u87 87),(R (R Z6867 u99 99) u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z476,(R Z4563 u112 112),(R Z7768 u116 116),Z476⟩,⟨Z1328,Z5338,Z1328,Z1328⟩,⟨(R (R Z2240 u99 99) u123 123),Z5816,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4794 u76 76),Z653,Z653⟩,⟨(R Z1574 u32 32),(R Z5474 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2404,Z6306,Z2404,Z2404⟩,⟨Z3569,(R Z7154 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7432 u116 116),(R u1 Z36 1)⟩,⟨Z943,(R (R Z4939 u32 32) u96 96),Z943,Z943⟩,⟨Z1897,(R (R Z5619 u32 32) u96 96),Z1897,Z1897⟩,⟨(R u20 Z2684 20),Z6796,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z305 7),Z4303,(R Z7603 u116 116),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R (R Z5195 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),Z5722,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6893,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z515,Z4639,(R Z7831 u99 99),Z515⟩,⟨Z1368,Z5359,Z1368,Z1368⟩,⟨Z2256,(R Z5844 u112 112),Z2256,Z2256⟩,⟨Z3378,Z7024,Z3378,Z3378⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4830 u32 32) u76 76) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5511 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2460 64),Z6538,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3632,Z7205,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R Z7477 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),Z4978,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2769 u125 125),(R Z6816 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4431 u32 32) u96 96),Z7646,(R u71 Z363 71)⟩,⟨(R u20 Z1189 20),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2163,(R Z5754 u112 112),Z2163,Z2163⟩,⟨(R u57 Z3030 57),Z6922,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z555,Z4723,Z555,Z555⟩,⟨Z1397,(R Z5397 u112 112),Z1397,Z1397⟩,⟨(R Z2292 u76 76),Z5871,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3434,Z7060,Z3434,Z3434⟩⟩,⟨⟨Z771,(R Z4850 u76 76),Z771,Z771⟩,⟨Z1746,Z5540,Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6717,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3671,(R Z7255 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4030 u76 76),Z7518,(R u20 Z161 20)⟩,⟨Z1032,Z5000,Z1032,Z1032⟩,⟨Z1977,(R (R Z5651 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2830,Z6844,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4462 u32 32) u96 96),Z7733,(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R Z5278 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z5790,Z2191,Z2191⟩,⟨Z3211,(R Z6944 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z4750 u76 76),Z599,Z599⟩,⟨Z1447,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨Z2336,Z6058,Z2336,Z2336⟩,⟨Z3505,Z7096,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z4871 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R (R Z5587 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2611,(R Z6741 u99 99),Z2611,Z2611⟩,⟨Z3733,Z7310,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z7393 u116 116),(R u65 Z19 65)⟩,⟨(R Z911 u84 84),(R Z4896 u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1844 u40 40),(R (R Z5607 u32 32) u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2672,Z6782,Z2672,Z2672⟩⟩,⟨⟨Z287,Z4243,Z7585,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5041 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R u104 Z2077 104) u112 112),Z5693,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z2878,(R Z6879 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z486,Z4582,(R Z7778 u99 99),Z486⟩,⟨(R Z1339 u94 94),(R (R Z5342 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2244,Z5827,Z2244,Z2244⟩,⟨Z3337,Z6982,Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4798 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5485,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2418,Z6362,Z2418,Z2418⟩,⟨Z3577,(R Z7170 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R Z7446 u99 99),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4947,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,(R (R Z5623 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2735,Z6802,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4319 u32 32) u96 96),(R Z7614 u99 99),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z5204,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5732 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4659 u112 112),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1373,Z5372,Z1373,Z1373⟩,⟨Z2260,(R Z5849 u112 112),Z2260,Z2260⟩,⟨Z3386,(R Z7036 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4834 u32 32) u76 76) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1714,(R (R Z5515 u32 32) u96 96),Z1714,Z1714⟩,⟨Z2507,(R Z6594 u116 116),Z2507,Z2507⟩,⟨Z3644,(R Z7220 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3998 u32 32) u76 76) u96 96),Z7491,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z984 20),(R (R Z4982 u32 32) u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z1951 104),(R (R Z5639 u32 32) u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2803 126),(R Z6822 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4438 u32 32) u96 96),Z7674,(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5244 u32 32) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2169,Z5765,Z2169,Z2169⟩,⟨(R u57 Z3034 57),Z6926,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,(R Z4736 u76 76),Z559,Z559⟩,⟨Z1404,Z5405,Z1404,Z1404⟩,⟨Z2310,Z5970,Z2310,Z2310⟩,⟨Z3443,Z7068,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4858 u76 76),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1753,Z5549,Z1753,Z1753⟩,⟨Z2576,Z6723,Z2576,Z2576⟩,⟨Z3679,(R Z7275 u99 99),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4058,Z7527,(R Z190 u84 84)⟩,⟨Z1046,Z5011,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2851,Z6852,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z431 65),Z4478,Z7744,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5292 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z5795,Z2204,Z2204⟩,⟨Z3257,Z6953,Z3257,Z3257⟩⟩,⟨⟨Z623,(R Z4774 u76 76),Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5440 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z6114,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4875 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1789,Z1789⟩,⟨Z2620,(R Z6746 u116 116),Z2620,Z2620⟩,⟨Z3739,Z7322,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R Z7409 u116 116),(R u65 Z25 65)⟩,⟨Z915,(R Z4901 u76 76),Z915,Z915⟩,⟨(R u104 Z1862 104),(R (R Z5611 u32 32) u96 96),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u20 Z2676 20),(R Z6786 u99 99),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z292,(R (R Z4263 u32 32) u96 96),(R Z7590 u99 99),Z292⟩,⟨Z1106,Z5046,Z1106,Z1106⟩,⟨(R (R u104 Z2081 104) u112 112),Z5700,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u104 Z2920 104),Z6885,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z490 u76 76),Z4602,(R (R Z7801 u99 99) u116 116),(R Z490 u76 76)⟩,⟨Z1347,(R (R Z5346 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2248,Z5835,Z2248,Z2248⟩,⟨Z3352,Z6995,Z3352,Z3352⟩⟩,⟨⟨Z680,(R (R (R Z4813 u32 32) u76 76) u96 96),Z680,Z680⟩,⟨Z1659,(R Z5492 u112 112),Z1659,Z1659⟩,⟨Z2439,Z6398,Z2439,Z2439⟩,⟨Z3594,Z7191,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7457,(R u65 Z62 65)⟩,⟨(R u20 Z972 20),Z4951,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1914,(R (R Z5627 u32 32) u96 96),Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),Z6807,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4394 u112 112),(R Z7628 u116 116),Z334⟩,⟨(R u7 Z1139 7),Z5221,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6902,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R Z4670 u112 112),Z547,Z547⟩,⟨Z1384,Z5378,Z1384,Z1384⟩,⟨Z2266,Z5854,Z2266,Z2266⟩,⟨Z3413,Z7043,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),(R Z4839 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R Z5519 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R (R Z6646 u99 99) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z7225 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4007 u76 76),(R Z7499 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z988 20),(R (R Z4986 u32 32) u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1955,(R (R Z5643 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u126 Z2812 126),Z6830,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,(R (R (R Z4443 u32 32) u96 96) u112 112),Z7693,Z387⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨Z2177,(R Z5772 u112 112),Z2177,Z2177⟩,⟨(R Z3095 u58 58),Z6931,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z563,(R Z4741 u76 76),Z563,Z563⟩,⟨(R u20 Z1414 20),Z5414,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5998,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z7074,Z3454,Z3454⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z4863 u76 76),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1757,Z5564,Z1757,Z1757⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6729 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,(R Z7290 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,(R Z7544 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5018,Z1067,Z1067⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5672,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2856,Z6857,Z2856,Z2856⟩⟩,⟨⟨Z453,Z4503,(R Z7750 u99 99),Z453⟩,⟨(R (R Z1310 u30 30) u58 58),Z5302,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2213,(R Z5800 u112 112),Z2213,Z2213⟩,⟨(R (R Z3261 u125 125) u128 128),Z6960,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z635,(R Z4779 u76 76),Z635,Z635⟩,⟨Z1490,Z5454,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6134,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,Z7128,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z875 20),(R Z4882 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,(R (R Z5595 u32 32) u96 96),Z1820,Z1820⟩,⟨Z2637,Z6753,Z2637,Z2637⟩,⟨Z3758,Z7333,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7347,(R u1 Z7 1)⟩,⟨Z895,(R (R Z4887 u76 76) u112 112),Z895,Z895⟩,⟨Z1828,(R (R Z5600 u32 32) u96 96),Z1828,Z1828⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z6761,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩⟩,⟨⟨Z262,Z4191,(R Z7564 u116 116),Z262⟩,⟨(R (R Z1075 u69 69) u87 87),Z5028,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u104 Z2057 104),Z5684,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2865,(R Z6863 u99 99),Z2865,Z2865⟩⟩,⟨⟨Z463,Z4551,(R Z7757 u116 116),Z463⟩,⟨Z1316,Z5325,Z1316,Z1316⟩,⟨(R (R Z2236 u99 99) u123 123),Z5812,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6972,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4790 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1499 u125 125),Z5467,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2396 u112 112),Z6202,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3564,Z7141,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7420,(R u65 Z33 65)⟩,⟨(R u20 Z924 20),(R Z4930 u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1888,(R (R Z5616 u32 32) u96 96),Z1888,Z1888⟩,⟨(R u20 Z2681 20),Z6793,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4287 u112 112),Z7596,(R Z297 u69 69)⟩,⟨Z1115,Z5054,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z6890,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4622 u112 112),(R (R Z7821 u99 99) u116 116),Z499⟩,⟨Z1364,(R (R Z5351 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2253,(R Z5841 u112 112),Z2253,Z2253⟩,⟨Z3373,(R Z7016 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R (R Z4827 u32 32) u76 76) u96 96),Z689,Z689⟩,⟨(R u65 Z1692 65),Z5506,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6486 u116 116),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3611,(R Z7200 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7468 u99 99),(R u65 Z67 65)⟩,⟨(R u20 Z977 20),Z4967,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1923 u69 69),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2764,Z6812,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4427 u32 32) u96 96),(R Z7636 u99 99),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5237 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5749,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z552,Z4702,Z552,Z552⟩,⟨(R Z1393 u123 123),Z5386,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2289 u112 112),Z5864,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3427,Z7054,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R Z4846 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z5532,Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7247,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4022 u76 76) u112 112),Z7512,(R u20 Z157 20)⟩,⟨(R u20 Z995 20),Z4992,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u104 Z1966 104),(R (R Z5648 u32 32) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2821,Z6836,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4455 u32 32) u96 96),(R Z7721 u116 116),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5270 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z6939 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z570,(R Z4747 u76 76),Z570,Z570⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5433 u32 32) u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨Z3471,Z7082,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4868 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5579,Z1762,Z1762⟩,⟨(R Z2607 u116 116),Z6737,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3719,(R Z7300 u99 99),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z7370 u99 99),(R u1 Z16 1)⟩,⟨Z908,(R Z4892 u76 76),Z908,Z908⟩,⟨Z1838,(R (R Z5604 u32 32) u96 96),Z1838,Z1838⟩,⟨Z2669,(R Z6777 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z269,(R Z4227 u112 112),(R Z7581 u99 99),Z269⟩,⟨Z1082,(R Z5037 u112 112),Z1082,Z1082⟩,⟨(R u104 Z2069 104),(R Z5689 u112 112),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2875 u87 87),(R Z6868 u99 99),(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨Z483,Z4570,(R Z7769 u99 99),Z483⟩,⟨(R Z1336 u94 94),Z5339,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z5821 u112 112),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4795 u76 76),Z654,Z654⟩,⟨Z1579,Z5476,Z1579,Z1579⟩,⟨Z2407,Z6310,Z2407,Z2407⟩,⟨Z3570,(R (R Z7156 u99 99) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R Z7442 u116 116),(R u1 Z37 1)⟩,⟨Z958,Z4940,Z958,Z958⟩,⟨Z1899,(R (R Z5620 u32 32) u96 96),Z1899,Z1899⟩,⟨(R u20 Z2685 20),Z6797,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z306 7),Z4306,(R Z7605 u99 99),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),Z5198,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z5723,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),(R Z6894 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z518,Z4647,(R (R Z7832 u99 99) u116 116),Z518⟩,⟨Z1369,Z5361,Z1369,Z1369⟩,⟨Z2257,(R Z5845 u112 112),Z2257,Z2257⟩,⟨Z3382,(R Z7025 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z4831 u32 32) u76 76) u96 96) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5512 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z6542 u99 99),Z2461,Z2461⟩,⟨Z3633,(R Z7213 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u76 76),(R Z7484 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z981 20),(R (R Z4979 u32 32) u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z6817,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4433 u32 32) u96 96),(R Z7650 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u20 Z1195 20),(R (R Z5241 u32 32) u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2164,Z5758,Z2164,Z2164⟩,⟨(R u57 Z3031 57),Z6923,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z556,Z4727,Z556,Z556⟩,⟨Z1398,(R Z5399 u112 112),Z1398,Z1398⟩,⟨(R (R Z2293 u76 76) u112 112),Z5954,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3437,(R Z7061 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z773,(R (R Z4852 u76 76) u112 112),Z773,Z773⟩,⟨Z1749,Z5542,Z1749,Z1749⟩,⟨Z2556,Z6718,Z2556,Z2556⟩,⟨Z3674,Z7262,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z163,(R Z4035 u76 76),Z7519,Z163⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R (R Z5652 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z6846 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4463 u32 32) u96 96),(R Z7734 u99 99),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5282,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z5792,Z2194,Z2194⟩,⟨(R u64 Z3220 64),Z6946,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z609,(R Z4768 u76 76),Z609,Z609⟩,⟨Z1461,(R (R Z5437 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2339,Z6066,Z2339,Z2339⟩,⟨Z3509,Z7097,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4872 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R (R Z5588 u32 32) u96 96),Z1773,Z1773⟩,⟨(R Z2612 u116 116),Z6742,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,Z7314,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,Z7398,(R u65 Z21 65)⟩,⟨(R Z912 u84 84),(R Z4897 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z1855 104),(R (R Z5608 u32 32) u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u20 Z2673 20),Z6783,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z288,Z4245,(R Z7586 u116 116),Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z5043,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u104 Z2078 104) u112 112),Z5695,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u104 Z2907 104),(R Z6881 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R Z487 u76 76),Z4587,(R (R Z7780 u99 99) u116 116),(R Z487 u76 76)⟩,⟨(R Z1340 u94 94),(R (R Z5343 u32 32) u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2245,Z5828,Z2245,Z2245⟩,⟨Z3339,(R Z6985 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4800 u32 32) u76 76) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5486,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2423,(R Z6374 u99 99),Z2423,Z2423⟩,⟨Z3579,(R Z7172 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,Z7447,(R u1 Z42 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z4948,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1905,(R (R Z5624 u32 32) u96 96),Z1905,Z1905⟩,⟨(R (R Z2740 u54 54) u61 61),Z6803,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4370 u32 32) u96 96),(R Z7615 u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5205,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R Z5734 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R Z6899 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4663 u112 112),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1375,(R Z5375 u112 112),Z1375,Z1375⟩,⟨Z2261,(R Z5850 u112 112),Z2261,Z2261⟩,⟨Z3388,Z7038,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R (R Z5516 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z6602 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3999 u32 32) u76 76) u96 96),Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z985 20),(R (R Z4983 u32 32) u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z1952 104),(R (R Z5640 u32 32) u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2806 126),Z6823,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4439 u32 32) u96 96),(R Z7676 u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5245 u32 32) u96 96),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨Z3071,Z6928,Z3071,Z3071⟩⟩,⟨⟨Z560,(R (R (R Z4738 u32 32) u76 76) u96 96),Z560,Z560⟩,⟨(R u20 Z1408 20),Z5406,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5978,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7069,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4859 u76 76),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1754,Z5550,Z1754,Z1754⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6724 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3707,(R (R Z7276 u99 99) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4062,(R Z7529 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1054,Z5015,Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z5663,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z6853,Z2852,Z2852⟩⟩,⟨⟨Z436,(R Z4486 u112 112),Z7745,Z436⟩,⟨(R u121 Z1280 121),(R Z5296 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5796 u112 112),Z2207,Z2207⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z6957 u116 116),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4775 u76 76),Z625,Z625⟩,⟨Z1484,(R (R Z5441 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2346 u125 125),Z6118,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,(R Z7116 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z859,(R (R Z4876 u76 76) u112 112),Z859,Z859⟩,⟨Z1790,(R (R Z5592 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2623,Z6749,Z2623,Z2623⟩,⟨Z3741,Z7326,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,Z7412,(R u65 Z26 65)⟩,⟨(R Z916 u84 84),(R Z4903 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5612 u32 32) u96 96),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2677,Z6787,Z2677,Z2677⟩⟩,⟨⟨Z293,Z4271,Z7591,Z293⟩,⟨Z1108,Z5049,Z1108,Z1108⟩,⟨(R (R u104 Z2082 104) u112 112),Z5702,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6886,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z491,Z4607,(R Z7806 u116 116),Z491⟩,⟨Z1349,(R (R Z5347 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2249,Z5837,Z2249,Z2249⟩,⟨Z3353,Z6997,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4817 u76 76),Z682,Z682⟩,⟨(R u1 Z1663 1),(R Z5493 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,Z6410,Z2441,Z2441⟩,⟨Z3595,Z7192,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,Z7458,(R u65 Z63 65)⟩,⟨(R u20 Z973 20),(R (R Z4953 u32 32) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1919 u69 69),(R (R Z5628 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2749,Z6808,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z335 7),Z4411,(R Z7630 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5222 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2131,Z5742,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6904,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R Z4671 u112 112),Z548,Z548⟩,⟨(R Z1389 u123 123),Z5379,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2270,Z5855,Z2270,Z2270⟩,⟨Z3415,(R Z7046 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),(R Z4840 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1727,(R (R Z5520 u32 32) u96 96),Z1727,Z1727⟩,⟨(R u121 Z2538 121),(R Z6650 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3653,Z7232,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),Z7500,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z989 20),(R (R Z4987 u32 32) u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1961 104),(R (R Z5644 u32 32) u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2813 126),Z6831,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4446 u32 32) u96 96),(R Z7695 u116 116),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5261 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z5773 u112 112),Z2180,Z2180⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6932,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z564,(R Z4742 u76 76),Z564,Z564⟩,⟨Z1424,Z5415,Z1424,Z1424⟩,⟨Z2322,Z6014,Z2322,Z2322⟩,⟨Z3455,(R Z7075 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),(R Z4864 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5570 u112 112),Z1758,Z1758⟩,⟨(R (R Z2586 u54 54) u58 58),Z6731,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3713,Z7293,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R (R Z7550 u99 99) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5019,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5673 u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2857,Z6859,Z2857,Z2857⟩⟩,⟨⟨Z456,(R Z4526 u112 112),(R Z7751 u99 99),Z456⟩,⟨(R (R Z1311 u30 30) u58 58),Z5308,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2216,(R Z5801 u112 112),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6961,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z644,(R Z4781 u76 76),Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5457 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6138,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,Z7133,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4883 u76 76) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,(R (R Z5596 u32 32) u96 96),Z1821,Z1821⟩,⟨Z2652,Z6754,Z2652,Z2652⟩,⟨Z3759,(R Z7336 u99 99),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R Z7351 u116 116),(R u1 Z12 1)⟩,⟨Z897,(R (R Z4888 u76 76) u112 112),Z897,Z897⟩,⟨Z1832,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1832,Z1832⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6762 u116 116),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩⟩,⟨⟨Z265,(R (R Z4203 u32 32) u96 96),(R Z7566 u116 116),Z265⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u104 Z2059 104),Z5685,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2868,(R Z6865 u99 99),Z2868,Z2868⟩⟩,⟨⟨Z472,Z4554,(R Z7764 u116 116),Z472⟩,⟨Z1317,(R (R Z5327 u32 32) u96 96),Z1317,Z1317⟩,⟨(R Z2238 u123 123),Z5813,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6973,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4792 u76 76) u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1553,Z5470,Z1553,Z1553⟩,⟨Z2401,(R Z6206 u99 99),Z2401,Z2401⟩,⟨Z3566,Z7142,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R Z7421 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u20 Z926 20),Z4935,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,(R (R Z5617 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u20 Z2682 20),Z6794,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R Z298 u69 69),Z4291,(R Z7598 u99 99),(R Z298 u69 69)⟩,⟨Z1118,Z5055,Z1118,Z1118⟩,⟨(R u57 Z2100 57),Z5715,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z6891,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R Z4623 u112 112),(R (R Z7828 u99 99) u116 116),Z503⟩,⟨Z1365,Z5353,Z1365,Z1365⟩,⟨Z2254,(R Z5842 u112 112),Z2254,Z2254⟩,⟨Z3375,(R (R Z7020 u99 99) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z691,(R (R (R Z4828 u32 32) u76 76) u96 96),Z691,Z691⟩,⟨(R u65 Z1694 65),(R (R Z5509 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6494,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3613,Z7202,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7470 u99 99),(R u65 Z68 65)⟩,⟨(R u20 Z978 20),Z4968,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1924,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1924,Z1924⟩,⟨(R Z2766 u125 125),Z6814,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4429 u32 32) u96 96),Z7637,(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R (R Z5238 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5750,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4711,Z553,Z553⟩,⟨Z1394,Z5388,Z1394,Z1394⟩,⟨(R (R Z2290 u76 76) u112 112),Z5865,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R Z4847 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5533,Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z7253,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4023 u76 76) u112 112),(R Z7515 u99 99),(R u20 Z158 20)⟩,⟨(R u20 Z996 20),Z4998,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1968,(R (R Z5649 u32 32) u96 96),Z1968,Z1968⟩,⟨Z2825,(R Z6837 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4458 u32 32) u96 96),(R Z7728 u116 116),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5274,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z5786,Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z6940,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z571,(R Z4748 u76 76),Z571,Z571⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5434 u32 32) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨Z3472,Z7085,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4869 u76 76) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5582,Z1763,Z1763⟩,⟨(R Z2608 u116 116),Z6738,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3722,Z7303,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7377 u99 99),(R u1 Z17 1)⟩,⟨Z909,(R Z4893 u76 76),Z909,Z909⟩,⟨(R Z1839 u40 40),(R (R Z5605 u32 32) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u20 Z2670 20),Z6779,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z270,Z4231,Z7582,Z270⟩,⟨Z1088,(R Z5038 u112 112),Z1088,Z1088⟩,⟨(R u104 Z2072 104),(R Z5691 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2876 u87 87),Z6870,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨Z484,Z4575,Z7772,Z484⟩,⟨(R Z1337 u94 94),(R (R Z5340 u32 32) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R Z5822 u112 112),Z2242,Z2242⟩,⟨Z3323,(R Z6980 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4796 u76 76),Z657,Z657⟩,⟨Z1592,Z5478,Z1592,Z1592⟩,⟨Z2412,(R Z6342 u116 116),Z2412,Z2412⟩,⟨Z3572,(R Z7161 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z7444,(R u1 Z39 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4945 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1900,(R (R Z5621 u32 32) u96 96),Z1900,Z1900⟩,⟨(R u20 Z2686 20),(R Z6799 u99 99),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4310,Z7606,(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),Z5200,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z5724,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z519,(R Z4651 u112 112),(R Z7849 u116 116),Z519⟩,⟨Z1370,Z5369,Z1370,Z1370⟩,⟨Z2258,(R Z5846 u112 112),Z2258,Z2258⟩,⟨Z3384,Z7026,Z3384,Z3384⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4832 u32 32) u76 76) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1706 u99 99),(R (R Z5513 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u64 Z2464 64),Z6554,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3641,Z7216,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z87,(R Z3990 u76 76),(R Z7486 u116 116),Z87⟩,⟨(R u20 Z982 20),(R (R Z4980 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6818,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4434 u32 32) u96 96),(R Z7665 u116 116),(R u71 Z365 71)⟩,⟨Z1224,(R (R Z5242 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2166,Z5759,Z2166,Z2166⟩,⟨(R u57 Z3032 57),Z6924,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,Z4730,Z557,Z557⟩,⟨(R u20 Z1402 20),(R Z5401 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5958,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3439,Z7064,Z3439,Z3439⟩⟩,⟨⟨(R Z779 u32 32),(R Z4856 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1750,Z5543,Z1750,Z1750⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3675,(R Z7265 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4042 u76 76),(R Z7520 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1041,(R Z5005 u112 112),Z1041,Z1041⟩,⟨(R u7 Z1992 7),(R Z5656 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,Z6848,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4466 u32 32) u96 96),Z7738,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5288,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z5793,Z2196,Z2196⟩,⟨(R u64 Z3221 64),Z6947,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z620,(R Z4769 u76 76),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5438 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R Z6074 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3512,Z7103,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4873 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R (R Z5589 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2613,Z6744,Z2613,Z2613⟩,⟨Z3737,(R Z7318 u116 116),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7400,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z4899 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1857 104),(R (R Z5609 u32 32) u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2674,Z6784,Z2674,Z2674⟩⟩,⟨⟨Z289,Z4258,Z7588,Z289⟩,⟨Z1103,Z5044,Z1103,Z1103⟩,⟨(R u104 Z2079 104),Z5696,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2908,(R Z6883 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R Z488 u76 76),(R Z4594 u112 112),(R Z7794 u116 116),(R Z488 u76 76)⟩,⟨Z1341,(R (R Z5344 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2246,Z5830,Z2246,Z2246⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4802 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5488 u112 112),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2425,Z6386,Z2425,Z2425⟩,⟨Z3589,Z7188,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7449,(R u1 Z43 1)⟩,⟨(R Z969 u87 87),Z4949,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1909,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1909,Z1909⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6804 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4371 u32 32) u96 96),(R (R Z7616 u99 99) u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5206,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),(R Z5736 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4666 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1378,Z5376,Z1378,Z1378⟩,⟨Z2262,(R Z5851 u112 112),Z2262,Z2262⟩,⟨Z3390,Z7040,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R (R Z5517 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6614,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u76 76),Z7497,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z986 20),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1953 104),(R (R Z5641 u32 32) u96 96),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2807 126),(R Z6827 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4441 u32 32) u96 96) u112 112),Z7689,(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2173,(R Z5768 u112 112),Z2173,Z2173⟩,⟨(R u64 Z3088 64),Z6929,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z561,(R Z4739 u76 76),Z561,Z561⟩,⟨(R u20 Z1409 20),Z5408,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5990,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z7071,Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R Z4861 u76 76) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1755,(R Z5552 u112 112),Z1755,Z1755⟩,⟨(R (R Z2582 u54 54) u58 58),Z6725,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3708,(R Z7277 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4070 u32 32) u96 96),(R Z7537 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1056,Z5016,Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R Z5665 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2853,(R Z6854 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z440,(R Z4487 u112 112),(R Z7746 u116 116),Z440⟩,⟨Z1282,Z5300,Z1282,Z1282⟩,⟨Z2210,(R Z5798 u112 112),Z2210,Z2210⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6958,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4777 u76 76) u112 112),Z631,Z631⟩,⟨Z1485,(R (R Z5442 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2347 u125 125),Z6126,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z4880 u76 76),Z864,Z864⟩,⟨Z1791,(R (R Z5593 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2632,Z6750,Z2632,Z2632⟩,⟨Z3754,(R Z7330 u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3808,Z7413,(R u65 Z27 65)⟩,⟨Z917,Z4921,Z917,Z917⟩,⟨Z1871,(R (R Z5613 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2678,Z6789,Z2678,Z2678⟩⟩,⟨⟨(R Z294 u69 69),Z4274,Z7593,(R Z294 u69 69)⟩,⟨Z1109,Z5050,Z1109,Z1109⟩,⟨Z2083,Z5703,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6887,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4614,(R Z7813 u116 116),(R Z492 u76 76)⟩,⟨Z1358,(R (R Z5348 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2250,(R Z5838 u112 112),Z2250,Z2250⟩,⟨Z3355,(R Z6999 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z683,(R (R Z4819 u76 76) u112 112),Z683,Z683⟩,⟨(R u1 Z1666 1),Z5497,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,(R Z6422 u99 99),Z2444,Z2444⟩,⟨Z3596,Z7194,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R Z7461 u99 99),(R u65 Z64 65)⟩,⟨(R u20 Z974 20),(R Z4959 u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1920 u69 69),(R (R Z5629 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2757,Z6809,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4422 u32 32) u96 96),Z7631,(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5233,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z5744,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6905,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z549,Z4674,Z549,Z549⟩,⟨(R Z1390 u123 123),Z5380,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2271,Z5858,Z2271,Z2271⟩,⟨Z3422,Z7049,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R Z4841 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5522,Z1729,Z1729⟩,⟨(R u121 Z2541 121),(R Z6702 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3654,(R Z7236 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),(R Z7505 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z990 20),(R (R Z4988 u32 32) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1962 104),(R (R Z5645 u32 32) u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2815 126),(R Z6832 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4450 u32 32) u96 96),(R Z7703 u116 116),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5265,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,Z5775,Z2183,Z2183⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6933,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z565,(R (R Z4744 u76 76) u112 112),Z565,Z565⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5429,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2323,(R Z6022 u116 116),Z2323,Z2323⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R Z4865 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,(R Z5571 u112 112),Z1759,Z1759⟩,⟨Z2593,Z6732,Z2593,Z2593⟩,⟨Z3715,Z7294,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4098,Z7554,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5021,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u71 Z2018 71),Z5678,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2859,Z6860,Z2859,Z2859⟩⟩,⟨⟨Z459,Z4531,(R (R Z7752 u99 99) u116 116),Z459⟩,⟨(R Z1312 u58 58),Z5312,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2219,Z5805,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6964 u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4782 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5458,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z6142 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,Z7134,Z3533,Z3533⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4884 u76 76) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1822,(R (R Z5597 u32 32) u96 96),Z1822,Z1822⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6756,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3760,Z7337,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z7360 u116 116),(R u1 Z13 1)⟩,⟨Z899,(R Z4890 u76 76),Z899,Z899⟩,⟨Z1833,(R (R Z5602 u32 32) u96 96),Z1833,Z1833⟩,⟨Z2667,Z6764,Z2667,Z2667⟩⟩,⟨⟨Z267,Z4211,Z7568,Z267⟩,⟨Z1077,Z5035,Z1077,Z1077⟩,⟨(R u104 Z2062 104),Z5686,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2873 u87 87),(R Z6866 u99 99),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z473,Z4558,(R Z7766 u116 116),Z473⟩,⟨Z1322,Z5337,Z1322,Z1322⟩,⟨(R (R Z2239 u99 99) u123 123),Z5814,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3317,(R Z6975 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4793 u76 76),Z652,Z652⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨Z2402,Z6294,Z2402,Z2402⟩,⟨Z3568,Z7148,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7428,Z35⟩,⟨Z928,Z4936,Z928,Z928⟩,⟨Z1894,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1894,Z1894⟩,⟨Z2683,Z6795,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z302 7),Z4299,Z7602,(R u7 Z302 7)⟩,⟨Z1121,Z5056,Z1121,Z1121⟩,⟨(R u57 Z2102 57),(R Z5718 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z6892,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,Z4635,(R (R Z7830 u99 99) u116 116),Z514⟩,⟨Z1366,(R Z5356 u112 112),Z1366,Z1366⟩,⟨Z2255,(R Z5843 u112 112),Z2255,Z2255⟩,⟨Z3376,Z7023,Z3376,Z3376⟩⟩,⟨⟨Z696,(R (R (R Z4829 u32 32) u76 76) u96 96),Z696,Z696⟩,⟨(R u65 Z1695 65),(R (R Z5510 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u79 79),(R Z6526 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3895 u76 76),(R (R Z7472 u99 99) u116 116),(R u65 Z69 65)⟩,⟨(R u20 Z979 20),Z4976,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1931,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1931,Z1931⟩,⟨(R Z2767 u125 125),Z6815,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4430 u32 32) u96 96),(R Z7641 u116 116),(R u71 Z362 71)⟩,⟨Z1182,(R (R Z5239 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z5752,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6920,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z554,Z4715,Z554,Z554⟩,⟨(R u20 Z1396 20),Z5395,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5866,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3433,Z7058,Z3433,Z3433⟩⟩,⟨⟨Z758,(R Z4848 u76 76),Z758,Z758⟩,⟨Z1744,Z5539,Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z6716,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z7254,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4026 u76 76),Z7516,(R u20 Z160 20)⟩,⟨Z1023,Z4999,Z1023,Z1023⟩,⟨Z1975,(R (R Z5650 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2826,(R Z6841 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4459 u32 32) u96 96),(R Z7730 u116 116),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5275,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z5789 u112 112),Z2189,Z2189⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6942,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z572,(R Z4749 u76 76),Z572,Z572⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5435 u32 32) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2334,Z6050,Z2334,Z2334⟩,⟨Z3503,(R Z7093 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R Z4870 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z5584,Z1764,Z1764⟩,⟨(R Z2610 u116 116),Z6740,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3725,(R Z7305 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R Z7386 u116 116),(R u1 Z18 1)⟩,⟨Z910,(R Z4894 u76 76),Z910,Z910⟩,⟨(R Z1843 u40 40),(R (R Z5606 u32 32) u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2671,Z6780,Z2671,Z2671⟩⟩,⟨⟨Z285,Z4239,Z7584,Z285⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5040 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2075 104),(R Z5692 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2877 u87 87),(R Z6872 u116 116),(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z485,Z4579,(R Z7774 u116 116),Z485⟩,⟨Z1338,(R (R Z5341 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2243,Z5826,Z2243,Z2243⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4797 u76 76),Z663,Z663⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5479,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2413,Z6350,Z2413,Z2413⟩,⟨Z3574,(R Z7168 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,Z7445,(R u1 Z40 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z4946,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1902,(R (R Z5622 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2719,Z6800,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4318 u32 32) u96 96),(R Z7610 u116 116),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z5201 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z5731,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),Z6897,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z535,(R Z4658 u112 112),(R Z7852 u116 116),Z535⟩,⟨Z1372,Z5371,Z1372,Z1372⟩,⟨Z2259,(R Z5848 u112 112),Z2259,Z2259⟩,⟨Z3385,(R Z7034 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1712,Z1712⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6562 u116 116),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3642,Z7217,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z3994 u76 76),Z7490,Z88⟩,⟨(R u20 Z983 20),(R (R Z4981 u32 32) u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5638 u32 32) u96 96),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6821,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4435 u32 32) u96 96),(R (R Z7671 u99 99) u116 116),(R u71 Z366 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5243 u32 32) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2167,Z5760,Z2167,Z2167⟩,⟨(R u57 Z3033 57),(R Z6925 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z558,(R Z4734 u76 76),Z558,Z558⟩,⟨(R u20 Z1403 20),Z5404,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2295,Z5962,Z2295,Z2295⟩,⟨Z3441,(R Z7066 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z780,(R Z4857 u76 76),Z780,Z780⟩,⟨Z1752,Z5548,Z1752,Z1752⟩,⟨Z2570,Z6720,Z2570,Z2570⟩,⟨Z3677,(R Z7270 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4046 u76 76),(R Z7524 u99 99),(R Z189 u76 76)⟩,⟨Z1044,Z5010,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5659,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,(R Z6849 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4467 u32 32) u96 96),(R Z7739 u116 116),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5794,Z2198,Z2198⟩,⟨Z3231,(R Z6952 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z621,(R (R (R Z4771 u32 32) u76 76) u96 96),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5439 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R Z6094 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3515,(R Z7105 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z854 65),(R Z4874 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R (R Z5590 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2619,Z6745,Z2619,Z2619⟩,⟨Z3738,Z7320,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7401,(R u65 Z23 65)⟩,⟨(R Z914 u84 84),(R Z4900 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1859,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1859,Z1859⟩,⟨(R u20 Z2675 20),Z6785,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z290,(R (R Z4262 u32 32) u96 96),Z7589,Z290⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R (R u104 Z2080 104) u112 112),Z5699,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u104 Z2914 104),Z6884,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z489 u76 76),Z4598,(R Z7799 u99 99),(R Z489 u76 76)⟩,⟨Z1346,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1346,Z1346⟩,⟨Z2247,Z5834,Z2247,Z2247⟩,⟨Z3351,(R Z6990 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4810 u76 76),Z679,Z679⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5491 u112 112),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2438,(R Z6394 u116 116),Z2438,Z2438⟩,⟨Z3591,Z7189,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R Z7451 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z971 20),Z4950,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1911,(R (R Z5626 u32 32) u96 96),Z1911,Z1911⟩,⟨(R (R Z2743 u54 54) u61 61),Z6805,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z4382,(R Z7621 u116 116),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z1137 7),(R Z5215 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5737 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6901,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4667 u112 112),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1379,Z5377,Z1379,Z1379⟩,⟨Z2264,(R Z5852 u112 112),Z2264,Z2264⟩,⟨Z3412,Z7042,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R (R Z5518 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z6622 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u76 76),Z7498,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z987 20),(R (R Z4985 u32 32) u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u104 Z1954 104),(R (R Z5642 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2809 126),Z6829,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4442 u32 32) u96 96) u112 112),Z7691,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5251 u112 112),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2175,(R Z5771 u112 112),Z2175,Z2175⟩,⟨(R u64 Z3090 64),(R Z6930 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z562,(R Z4740 u76 76),Z562,Z562⟩,⟨Z1410,Z5413,Z1410,Z1410⟩,⟨(R (R Z2319 u46 46) u61 61),Z5994,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,Z7072,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z4862 u76 76),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1756,Z5556,Z1756,Z1756⟩,⟨(R Z2584 u58 58),Z6727,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3710,(R Z7288 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4071 u32 32) u96 96),Z7540,(R (R Z193 u76 76) u84 84)⟩,⟨Z1058,Z5017,Z1058,Z1058⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5670,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2854,(R Z6856 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z452,Z4499,Z7747,Z452⟩,⟨Z1288,Z5301,Z1288,Z1288⟩,⟨Z2212,(R Z5799 u112 112),Z2212,Z2212⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z6959,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z632,(R Z4778 u76 76),Z632,Z632⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6130,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,(R Z7126 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u20 Z868 20),(R Z4881 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1818,(R (R Z5594 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2635,Z6751,Z2635,Z2635⟩,⟨Z3756,Z7332,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3809,(R Z7416 u99 99),(R u65 Z31 65)⟩,⟨(R u20 Z919 20),(R (R Z4924 u32 32) u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1879,(R (R Z5614 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u20 Z2679 20),Z6790,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R Z295 u69 69),Z4278,Z7594,(R Z295 u69 69)⟩,⟨Z1112,Z5052,Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z5704,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z6888,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4618,(R Z7815 u116 116),Z493⟩,⟨Z1362,(R (R Z5349 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2251,(R Z5839 u112 112),Z2251,Z2251⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨Z685,(R Z4824 u76 76),Z685,Z685⟩,⟨(R u1 Z1668 1),Z5501,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6442 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3608,Z7198,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7465,(R u65 Z65 65)⟩,⟨(R u20 Z975 20),Z4964,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1921 u69 69),(R (R Z5630 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2758,Z6810,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4423 u32 32) u96 96),(R Z7632 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5235 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z5745,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6911,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z550,Z4679,Z550,Z550⟩,⟨(R Z1391 u123 123),(R Z5383 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2276,Z5859,Z2276,Z2276⟩,⟨Z3424,Z7050,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4842 u76 76) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z6710 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,Z7244,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,(R Z4018 u76 76),Z7506,Z141⟩,⟨(R u20 Z992 20),(R (R Z4989 u32 32) u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u104 Z1963 104),(R (R Z5646 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2816 126),Z6833,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4451 u32 32) u96 96),(R Z7710 u116 116),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z5777,Z2185,Z2185⟩,⟨(R (R Z3120 u123 123) u128 128),Z6936,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z566,(R Z4745 u76 76),Z566,Z566⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5431 u32 32) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2325,Z6030,Z2325,Z2325⟩,⟨Z3458,Z7079,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4866 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5573,Z1760,Z1760⟩,⟨Z2596,Z6733,Z2596,Z2596⟩,⟨Z3716,Z7297,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4102,(R Z7555 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5022 u112 112),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u71 Z2019 71),Z5679,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2862,(R Z6861 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z461,Z4539,(R Z7753 u99 99),Z461⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5314 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2222,Z5808,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6965,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z4786 u32 32) u76 76) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5462,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z6154,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z7135 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u20 Z880 20),(R (R Z4885 u76 76) u112 112),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1826,(R (R Z5598 u32 32) u96 96),Z1826,Z1826⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6757 u99 99),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3763,Z7339,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36233 ok36233)
