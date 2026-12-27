import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s20118 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 12886311038) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12685107357) (lf 1117018059967332436) (lf 12685107357) (lf 12685107357)) (lf 130307766132901) (lf 15704580202)) (node (node (lf 10403094675) (lf 136347495596084) (lf 10403094675) (lf 10403094675)) (node (lf 1468229559387742274) (lf 2056376) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 7449960551) (lf 1116987276057837596)) (node (node (lf 14966579355) (lf 8412616119798322495546) (lf 14966579355) (lf 14966579355)) (node (lf 1062963875027697860) (lf 122058139828318) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056411) (lf 13423181896)) (node (node (lf 1062944631225090188) (lf 109959619182664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 1071971073677705284) (lf 52232909840411) (lf 52232909840411)) (lf 3391845) (lf 119860458373196))) (node (node (node (lf 7158066364012550996100) (lf 136350985551956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864796144299327646) (lf 125352782102614) (lf 864796144299327646) (lf 864796144299327646)) (lf 128108608413863) (lf 128652189450292)) (node (node (lf 1252047979033059346) (lf 105565330767926) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 128107132035271) (lf 1103500667102363686) (lf 128107132035271) (lf 128107132035271)) (lf 811059) (lf 7379535384781250838556)) (node (node (lf 12013887651) (lf 918844288031883336) (lf 12013887651) (lf 12013887651)) (node (lf 123709085556937) (lf 8560145015501272629268) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884026638398) (lf 15033172020)) (node (node (lf 12550856883) (lf 8634103157169387765832) (lf 12550856883) (lf 12550856883)) (lf 794701) (lf 3424627) (lf 15033172054))) (node (node (node (lf 1237127) (lf 900819985864507444) (lf 1237127) (lf 1237127)) (node (lf 14161584323) (lf 1117019159881777254) (lf 14161584323) (lf 14161584323)) (lf 7047258185) (lf 9328836692)) (node (node (lf 972878684649324680) (lf 8043699250522946633782) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7969930299079227113608) (lf 134705745363048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1728691) (lf 900805693153017884)) (node (node (lf 161635054706722) (lf 128655746220116) (lf 161635054706722) (lf 161635054706722)) (node (lf 48933972254741) (lf 13960249412) (lf 48933972254741) (lf 48933972254741)) (lf 3195163) (lf 12214845494)) (node (node (lf 101717107859607) (lf 1053954470104973388) (lf 101717107859607) (lf 101717107859607)) (lf 122610177917086) (lf 3539327) (lf 126459138850916))) (node (node (node (lf 1302667) (lf 918844280247222324) (lf 1302667) (lf 1302667)) (node (lf 112713432342723) (lf 2056332) (lf 112713432342723) (lf 112713432342723)) (lf 1630361895557480490) (lf 10469687324)) (node (node (lf 6862900449933387776138) (lf 8634103147273783115830) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 129207314768067) (lf 11141185574) (lf 129207314768067) (lf 129207314768067)) (lf 16712130743) (lf 1008892084881096732)) (node (node (lf 129205167055019) (lf 136352327778424) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526426882121) (lf 114362364133444) (lf 66526426882121) (lf 66526426882121)) (lf 3391803) (lf 15436611686)) (node (node (lf 1531963) (lf 123151745466452) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 1573003) (lf 100067101540406)))) (node (node (node (node (lf 1335429) (lf 1008916279237279816) (lf 1335429) (lf 1335429)) (node (lf 864795044787617948) (lf 1117021358502264916) (lf 864795044787617948) (lf 864795044787617948)) (lf 9003074085041039229092) (lf 1106046)) (node (node (lf 14161207443) (lf 8456421428) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 16845979722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411994831) (lf 981870486713958428)) (node (node (lf 999903581552459926) (lf 8633995063081749282874) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027448523) (lf 972885280779075652) (lf 14027448523) (lf 14027448523)) (lf 2056381) (lf 14631141466)) (node (node (lf 11745452199) (lf 1053952271081717832) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 1071971073811923014) (lf 122610245001371) (lf 122610245001371)) (lf 3457383) (lf 128656551526476))) (node (node (node (lf 9463472261) (lf 128654404042838) (lf 9463472261) (lf 9463472261)) (node (lf 106115691421881) (lf 8486511200076538052698) (lf 106115691421881) (lf 106115691421881)) (lf 135805726941351) (lf 102263910219834)) (node (node (lf 819742003734659206) (lf 1026926280371372086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 128106595147913) (lf 16443375800) (lf 128106595147913) (lf 128106595147913)) (lf 2007267) (lf 8412553052910864777244)) (node (node (lf 55528894275619) (lf 1026930679088971848) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728595) (lf 8781650059574266019860) (lf 1728595) (lf 1728595)) (lf 141303889002688) (lf 1032244)) (node (node (lf 12550824083) (lf 9150639012831959007304) (lf 12550824083) (lf 12550824083)) (lf 630813) (lf 3424633) (lf 16643981398))) (node (node (node (lf 109960357789828) (lf 981884780365135924) (lf 109960357789828) (lf 109960357789828)) (node (lf 15235342531) (lf 137999045165082) (lf 15235342531) (lf 15235342531)) (lf 128108608659657) (lf 136348502523988)) (node (node (lf 50031738724379) (lf 100061330178102) (lf 50031738724379) (lf 50031738724379)) (node (lf 8560262142083443753096) (lf 1103509466550960216) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023543) (lf 8486403079600620503068)) (node (node (lf 1035923583015338118) (lf 125357211287638) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775720983) (lf 127556637229126) (lf 52232775720983) (lf 52232775720983)) (lf 3309863) (lf 12482936890)) (node (node (lf 100617327796375) (lf 8486484170782192386124) (lf 100617327796375) (lf 100617327796375)) (lf 141302345441489) (lf 85771235524636) (lf 128658296356966))) (node (node (node (lf 1433735) (lf 1008916274136809524) (lf 1433735) (lf 1433735)) (node (lf 125907571875973) (lf 1103472078591655956) (lf 125907571875973) (lf 125907571875973)) (lf 9224444023324234498218) (lf 126454307012636)) (node (node (lf 8043618172539877081226) (lf 1116992771602710582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8634058123378647646346) (lf 13154451524) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1693419988264484952) (lf 981870486714236956)) (node (node (lf 8633913991695816810634) (lf 8265060189303468556360) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 66526963769417) (lf 1044946176573243466) (lf 66526963769417) (lf 66526963769417)) (lf 3547567) (lf 112163608428616)) (node (node (lf 1414164371814629402) (lf 8456421460) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15504007331) (lf 13691347020) (lf 1053942379906416694)))) (node (node (node (node (lf 1335431) (lf 981896880496263244) (lf 1335431) (lf 1335431)) (node (lf 106115691405495) (lf 1035947767908483158) (lf 106115691405495) (lf 106115691405495)) (lf 1892455) (lf 11543863380)) (node (node (lf 1220629) (lf 123153758814260) (lf 1220629) (lf 1220629)) (node (lf 48933166964805) (lf 16846094424) (lf 48933166964805) (lf 48933166964805)) (lf 1076488969238724782) (lf 864791194482688028)) (node (node (lf 3422904355) (lf 1026922976333430842) (lf 3422904355) (lf 3422904355)) (node (lf 13893198023) (lf 1044943974328762438) (lf 13893198023) (lf 13893198023)) (lf 2007277) (lf 16644407416)) (node (node (lf 16040452263) (lf 8486484168583169130568) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331803290) (lf 1044953874765250648) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3285391) (lf 14630469716))) (node (node (node (lf 10000375941) (lf 1117012565899018330) (lf 10000375941) (lf 10000375941)) (node (lf 140750441922748) (lf 1117012562812010586) (lf 140750441922748) (lf 140750441922748)) (lf 9076870067985174806694) (lf 1117002667811340360)) (node (node (lf 14564139159) (lf 7527172402059630149686) (lf 14564139159) (lf 14564139159)) (node (lf 128107668906181) (lf 138004280049768) (lf 128107668906181) (lf 128107668906181)) (lf 2023651) (lf 918839887569453084)) (node (node (lf 94569074278532) (lf 112163071639628) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839151171) (lf 972891878788366358) (lf 5839151171) (lf 5839151171)) (lf 3482023) (lf 112162400469046)) (node (node (lf 1387137825643986964) (lf 1008918473160163404) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 69825498701911) (lf 3539321) (lf 128657491050586))) (node (node (node (lf 1663115) (lf 102260219002932) (lf 1663115) (lf 1663115)) (node (lf 1613893) (lf 138001461084222) (lf 1613893) (lf 1613893)) (lf 136355080093896) (lf 11544002588)) (node (node (lf 102815008792731) (lf 1116992771199762486) (lf 102815008792731) (lf 102815008792731)) (node (lf 113813212455107) (lf 12349177992) (lf 113813212455107) (lf 113813212455107)) (lf 8121147447) (lf 918820091528314908)) (node (node (lf 163834346430498) (lf 1053962172457893978) (lf 163834346430498) (lf 163834346430498)) (node (lf 103367511432038939215151126) (lf 130856380121176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375413) (lf 136351925076026)) (node (node (lf 9076653869361651925142) (lf 8634085144969901506636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140752589619408) (lf 1409159) (lf 15704506474))) (node (node (node (lf 1695919) (lf 109959619084340) (lf 1695919) (lf 1695919)) (node (lf 1026930679425286276) (lf 1130531059751780372) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906726117) (lf 819749700650844188)) (node (node (lf 103914386186381) (lf 981890284366020666) (lf 103914386186381) (lf 103914386186381)) (node (lf 130306155323595) (lf 14496628824) (lf 130306155323595) (lf 130306155323595)) (lf 141303956300009) (lf 8634103132980131954716)) (node (node (lf 95119232770189) (lf 918844283602698312) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885001) (lf 1044953873154637912) (lf 16711885001) (lf 16711885001)) (lf 3342663) (lf 123158724870216)) (node (node (lf 102816351084699) (lf 1053962166686400596) (lf 102816351084699) (lf 102816351084699)) (lf 57731139264549) (lf 1138774) (lf 1035930180420157498)))) (node (node (node (node (lf 1597579) (lf 11543429204) (lf 1597579) (lf 1597579)) (node (lf 105015911309487) (lf 1035951066443415638) (lf 105015911309487) (lf 105015911309487)) (lf 108203214782563847118798886) (lf 102263909990452)) (node (node (lf 85771907383428) (lf 7527109351664846848054) (lf 85771907383428) (lf 85771907383428)) (node (lf 114912455614661) (lf 134702523777060) (lf 114912455614661) (lf 114912455614661)) (lf 909417) (lf 819740899860201500)) (node (node (lf 15235063971) (lf 1026922978078392378) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 118759604977752) (lf 16040714439) (lf 16040714439)) (lf 69826438225983) (lf 13422362676)) (node (node (lf 3691421747) (lf 8486511190180933402696) (lf 3691421747) (lf 3691421747)) (lf 745557) (lf 3457393) (lf 15704342612))) (node (node (node (lf 13221666949) (lf 1053967668673855588) (lf 13221666949) (lf 13221666949)) (node (lf 5033730115) (lf 1035953267077333092) (lf 5033730115) (lf 5033730115)) (lf 8121032807) (lf 112159514853452)) (node (node (lf 14564139145) (lf 9150485880549023481910) (lf 14564139145) (lf 14564139145)) (node (lf 119311039013001) (lf 1103500669249847366) (lf 119311039013001) (lf 119311039013001)) (lf 2056403) (lf 1053947876390813724)) (node (node (lf 1026915284114751620) (lf 1053954475876499532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860928987282) (lf 114361558581274) (lf 119860928987282) (lf 119860928987282)) (lf 3211543) (lf 125356540198966)) (node (node (lf 11437512784544503578662) (lf 1117004865827668044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123160269373646) (lf 3383707) (lf 126458870415456))) (node (node (node (lf 112711552966797) (lf 12885590068) (lf 112711552966797) (lf 112711552966797)) (node (lf 55531042054213) (lf 16846028936) (lf 55531042054213) (lf 55531042054213)) (lf 61030076604459) (lf 12886179868)) (node (node (lf 120409073885339) (lf 1116992771199778870) (lf 120409073885339) (lf 120409073885339)) (node (lf 129206375243971) (lf 891795198718820374) (lf 129206375243971) (lf 129206375243971)) (lf 7986798679) (lf 8633995046589074866204)) (node (node (lf 102815948431523) (lf 123158188245088) (lf 102815948431523) (lf 102815948431523)) (node (lf 48934106603593) (lf 936859784576581674) (lf 48934106603593) (lf 48934106603593)) (lf 3522869) (lf 1572950)) (node (node (lf 136902151184567) (lf 9150639015030982262860) (lf 136902151184567) (lf 136902151184567)) (lf 6778806339) (lf 12214951990) (lf 136350985551924))) (node (node (node (lf 1812111379) (lf 5772050484) (lf 1812111379) (lf 1812111379)) (node (lf 56630687899719) (lf 1103500666028621846) (lf 56630687899719) (lf 56630687899719)) (lf 15906676909) (lf 918828892453175324)) (node (node (lf 846763051944411276) (lf 7527172404258653405242) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 130306155323589) (lf 765702105733611556) (lf 130306155323589) (lf 130306155323589)) (lf 9445854497302812229816) (lf 1409076)) (node (node (lf 103915460010125) (lf 1026930672914825288) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087579) (lf 936857586895470654) (lf 6376087579) (lf 6376087579)) (lf 3359063) (lf 136352864600136)) (node (node (lf 9224218816401005428890) (lf 1053965465221333076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13134550210374361710628) (lf 15301927012) (lf 12886310996))))) (node (node (node (node (node (lf 1106053) (lf 109962706190408) (lf 1106053) (lf 1106053)) (node (lf 12953559213) (lf 125352782102612) (lf 12953559213) (lf 12953559213)) (lf 128108474179749) (lf 15704612970)) (node (node (lf 12013707411) (lf 8456405044) (lf 12013707411) (lf 12013707411)) (node (lf 127007083520195) (lf 16845881406) (lf 127007083520195) (lf 127007083520195)) (lf 8523735147) (lf 819740897712701468)) (node (node (lf 12819095703) (lf 9150485882748046737466) (lf 12819095703) (lf 12819095703)) (node (lf 1062963875027697804) (lf 127555697967208) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056379) (lf 13691617356)) (node (node (lf 1062952877763674252) (lf 981894675970048072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12765570287405265141786) (lf 972891882009591878) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424613) (lf 123158993305676))) (node (node (node (lf 2483200005) (lf 11543756884) (lf 2483200005) (lf 2483200005)) (node (lf 864796144299262110) (lf 1053968763756265558) (lf 864796144299262110) (lf 864796144299262110)) (lf 131407143526599) (lf 136348770959412)) (node (node (lf 152837888065559) (lf 105565330784310) (lf 152837888065559) (lf 152837888065559)) (node (lf 114912455614601) (lf 138001058709546) (lf 114912455614601) (lf 114912455614601)) (lf 1666396739890462770) (lf 7527109337371195686940)) (node (node (lf 15235113123) (lf 109964048367688) (lf 15235113123) (lf 15235113123)) (node (lf 114912791199944) (lf 8781559987581718446100) (lf 114912791199944) (lf 114912791199944)) (lf 17249018081) (lf 15301640244)) (node (node (lf 12282388643) (lf 9150611991234194735176) (lf 12282388643) (lf 12282388643)) (lf 794653) (lf 3252619) (lf 15301640278))) (node (node (node (lf 1368199) (lf 918834384642424884) (lf 1368199) (lf 1368199)) (node (lf 15235326147) (lf 1117021358905032810) (lf 15235326147) (lf 15235326147)) (lf 66527500738633) (lf 119856096297044)) (node (node (lf 118759605059720) (lf 8265060179407863906358) (lf 118759605059720) (lf 118759605059720)) (node (lf 8560226109437932765320) (lf 138004280246376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9224480056518695862450) (lf 8043681221830785957916)) (node (node (lf 127005875298467) (lf 136352327729236) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704818709) (lf 127556503011396) (lf 5704818709) (lf 5704818709)) (lf 3277083) (lf 12886425658)) (node (node (lf 135802102669479) (lf 112158642454604) (lf 135802102669479) (lf 135802102669479)) (lf 1843297) (lf 10470088732) (lf 128658162139236))) (node (node (node (lf 1433739) (lf 109956800512052) (lf 1433739) (lf 1433739)) (node (lf 125907571876035) (lf 138000118939690) (lf 125907571876035) (lf 125907571876035)) (lf 131407411765419) (lf 119857237147676)) (node (node (lf 8043492070650799079562) (lf 1026920779055136822) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8043708269824413548682) (lf 11409621034) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781943) (lf 1026906483659014172)) (node (node (lf 129205167022243) (lf 918844280784126024) (lf 129205167022243) (lf 129205167022243)) (node (lf 53332287332425) (lf 114362498351174) (lf 53332287332425) (lf 53332287332425)) (lf 3522875) (lf 15705047146)) (node (node (lf 34638576115755) (lf 125351037157460) (lf 34638576115755) (lf 34638576115755)) (lf 15369789603) (lf 13422878792) (lf 100067101556790)))) (node (node (node (node (lf 1597573) (lf 1053952275511066696) (lf 1597573) (lf 1597573)) (node (lf 1564735) (lf 128651317035092) (lf 1564735) (lf 1564735)) (lf 9003056068993060733092) (lf 1138814)) (node (node (lf 12013756563) (lf 1008926169741606964) (lf 12013756563) (lf 12013756563)) (node (lf 1035941177416278150) (lf 2007248) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 131407411994799) (lf 1035913683047710748)) (node (node (lf 2617548835) (lf 918836587021303866) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 1044942874817134660) (lf 14027448519) (lf 14027448519)) (lf 2105589) (lf 15033794656)) (node (node (lf 12819226795) (lf 1117002666804428872) (lf 12819226795) (lf 12819226795)) (node (lf 120410684874907) (lf 999913480042299466) (lf 120410684874907) (lf 120410684874907)) (lf 3391851) (lf 136353133035596))) (node (node (node (lf 10000343173) (lf 136350985551958) (lf 10000343173) (lf 10000343173)) (node (lf 106115624304824) (lf 8634112174264247173210) (lf 106115624304824) (lf 106115624304824)) (lf 9076870068535266394310) (lf 918844284206678088)) (node (node (lf 12416376981) (lf 1035933479626129462) (lf 12416376981) (lf 12416376981)) (node (lf 119311039013061) (lf 16846028984) (lf 119311039013061) (lf 119311039013061)) (lf 2007251) (lf 8633913981795782049820)) (node (node (lf 55528894275589) (lf 1035937878343729224) (lf 55528894275589) (lf 55528894275589)) (node (lf 5839167571) (lf 13959872534) (lf 5839167571) (lf 5839167571)) (lf 3195139) (lf 102266795671606)) (node (node (lf 837769598262853778) (lf 1117002667207360584) (lf 837769598262853778) (lf 837769598262853778)) (lf 1826911) (lf 3449251) (lf 1032278))) (node (node (node (lf 1155211) (lf 100064014286900) (lf 1155211) (lf 1155211)) (node (lf 14161633475) (lf 2007176) (lf 14161633475) (lf 14161633475)) (lf 136904835915977) (lf 136348770959444)) (node (node (lf 1270046982634954770) (lf 981884780365381686) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1663051) (lf 1103512765085892696) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 8633977032190565351452)) (node (node (lf 1035927981061849222) (lf 126456722931798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 130855172161606) (lf 48934106488855) (lf 48934106488855)) (lf 3195179) (lf 119859250413626)) (node (node (lf 105015642742935) (lf 8634058123372137234508) (lf 105015642742935) (lf 105015642742935)) (lf 123709958062288) (lf 837755301926486044) (lf 136354877866086))) (node (node (node (lf 1695879) (lf 1026930672914726964) (lf 1695879) (lf 1695879)) (node (lf 125907840311429) (lf 1103489670777962516) (lf 125907840311429) (lf 125907840311429)) (lf 9224444023324234301610) (lf 128653330300956)) (node (node (lf 1286173) (lf 918839889582719034) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 13288669254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 206716307161192) (lf 8265123215508996046876)) (node (node (lf 8633913990596238000266) (lf 8412634141893413404744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136904298930377) (lf 122059750834270) (lf 136904298930377) (lf 136904298930377)) (lf 3195205) (lf 13422461000)) (node (node (lf 1414162721943142426) (lf 1008926169741606996) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15772442819) (lf 1106004) (lf 100067101884470)))) (node (node (node (node (lf 1597575) (lf 1008918478260535372) (lf 1597575) (lf 1597575)) (node (lf 106115691405487) (lf 1053962166686400598) (lf 106115691405487) (lf 106115691405487)) (lf 61029942616135) (lf 11543863382)) (node (node (lf 46732801187861) (lf 125352782102580) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 16846143582) (lf 57729259987013) (lf 57729259987013)) (lf 131407344681134) (lf 7379517370382741323804)) (node (node (lf 11208532131) (lf 1053944574500307002) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 118761215557720) (lf 14966972619) (lf 14966972619)) (lf 2007229) (lf 1409150)) (node (node (lf 16040583343) (lf 8634058121173113978952) (lf 16040583343) (lf 16040583343)) (node (lf 1126020317460381850) (lf 1071975472529522776) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375473) (lf 15033172052))) (node (node (node (lf 11074117765) (lf 119858311184474) (lf 11074117765) (lf 11074117765)) (node (lf 140750441922744) (lf 9150612004428334268512) (lf 140750441922744) (lf 140750441922744)) (lf 1908841) (lf 1117002668079775816)) (node (node (lf 12416360585) (lf 900819986669961270) (lf 12416360585) (lf 12416360585)) (node (lf 119310502109321) (lf 1103490773510832196) (lf 119310502109321) (lf 119310502109321)) (lf 2023635) (lf 105563585937436)) (node (node (lf 125355869642914) (lf 981896881838440524) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107586627) (lf 1044949472826425366) (lf 6107586627) (lf 6107586627)) (lf 3514795) (lf 12214501430)) (node (node (lf 169328347742228) (lf 1026932871938080844) (lf 169328347742228) (lf 169328347742228)) (lf 69825364451415) (lf 3219847) (lf 136354072559706))) (node (node (node (lf 95118293049477) (lf 102263037575220) (lf 95118293049477) (lf 95118293049477)) (node (lf 55531042021443) (lf 134703328854084) (lf 55531042021443) (lf 55531042021443)) (lf 136355080077512) (lf 10469408796)) (node (node (lf 120407194837147) (lf 100064014532662) (lf 120407194837147) (lf 120407194837147)) (node (lf 120410416455883) (lf 9933226004) (lf 120410416455883) (lf 120410416455883)) (lf 8523800679) (lf 8043699236229295472668)) (node (node (lf 96218878664867) (lf 1117012567241195610) (lf 96218878664867) (lf 96218878664867)) (node (lf 103367511405016791359471638) (lf 972878685588357156) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391797) (lf 13423345736)) (node (node (lf 9076626847213796245654) (lf 9150593979034708475980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859683) (lf 1409163) (lf 16644030584))) (node (node (node (lf 927837191354269830) (lf 112155823800372) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1026932878448541828) (lf 16845553686) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906726093) (lf 837764099160358940)) (node (node (lf 86321998758028) (lf 1008911882130292794) (lf 86321998758028) (lf 86321998758028)) (node (lf 114912724082829) (lf 14899282014) (lf 114912724082829) (lf 114912724082829)) (lf 141303956185273) (lf 1026906485403975708)) (node (node (lf 130303739125925) (lf 109956934828104) (lf 130303739125925) (lf 130303739125925)) (node (lf 136354476007624) (lf 1071978769453793374) (lf 136354476007624) (lf 136354476007624)) (lf 3195211) (lf 125357748158536)) (node (node (lf 9224227824150620029098) (lf 1117012562409111636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57731139018789) (lf 14630871130) (lf 1053944578929672250)))) (node (node (node (node (lf 1335443) (lf 119858310889556) (lf 1335443) (lf 1335443)) (node (lf 105015911309471) (lf 1117015860944044118) (lf 105015911309471) (lf 105015911309471)) (lf 128108608643239) (lf 112159514787892)) (node (node (lf 1237015) (lf 837769591886659638) (lf 1237015) (lf 1237015)) (node (lf 119310502125765) (lf 1103490771363348516) (lf 119310502125765) (lf 119310502125765)) (lf 24696963176) (lf 8264961085922410414108)) (node (node (lf 11476983971) (lf 8634112156672061128762) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 127555697999976) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640414) (lf 13690830900)) (node (node (lf 3959857203) (lf 8634085142770878251080) (lf 3959857203) (lf 3959857203)) (lf 745549) (lf 3482023) (lf 16643981396))) (node (node (node (lf 13221798021) (lf 136350985601144) (lf 13221798021) (lf 13221798021)) (node (lf 5033746499) (lf 9150639028225121796196) (lf 5033746499) (lf 5033746499)) (lf 7047274569) (lf 112159514869836)) (node (node (lf 101165137297544) (lf 900819989488533558) (lf 101165137297544) (lf 101165137297544)) (node (lf 128107132035209) (lf 1103509465343000646) (lf 128107132035209) (lf 128107132035209)) (lf 2056371) (lf 105563586281500)) (node (node (lf 125355869642884) (lf 112163071967308) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704933445) (lf 936859783502839834) (lf 5704933445) (lf 5704933445)) (lf 3227927) (lf 126456051843126)) (node (node (lf 11437512784544503578646) (lf 112158642438220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123160269373598) (lf 3408255) (lf 128657893703776))) (node (node (node (lf 774704907278172292) (lf 119859653066804) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 55531042086981) (lf 138003205914712) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545429098570) (lf 109961632350236)) (node (node (lf 120407194820755) (lf 100064014549046) (lf 120407194820755) (lf 120407194820755)) (node (lf 129207314784459) (lf 972859992011636758) (lf 129207314784459) (lf 129207314784459)) (lf 7986798647) (lf 918820094346887196)) (node (node (lf 129204227498147) (lf 125357211500644) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882133) (lf 882809992917844030) (lf 66526426882133) (lf 66526426882133)) (lf 3359031) (lf 14631305306)) (node (node (lf 16711622839) (lf 1053954471447314508) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 12483354682) (lf 11543756852))) (node (node (node (lf 1812127763) (lf 119852807913524) (lf 1812127763) (lf 1812127763)) (node (lf 1468220762355195970) (lf 1103509462121775126) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 15906480301) (lf 94568469659676)) (node (node (lf 103364630315148) (lf 900822185693216826) (lf 103364630315148) (lf 103364630315148)) (node (lf 114912724033677) (lf 765703205245239334) (lf 114912724033677) (lf 114912724033677)) (lf 9187586568371679461560) (lf 12215222326)) (node (node (lf 130303739076749) (lf 1035937872303784008) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521051) (lf 936859785918758974) (lf 6107521051) (lf 6107521051)) (lf 3391835) (lf 13422805064)) (node (node (lf 9224227823600260169882) (lf 1117015860944044116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108474425541) (lf 15301959780) (lf 12886310998))))) (node (node (node (node (node (lf 1138821) (lf 109962706206792) (lf 1138821) (lf 1138821)) (node (lf 12953559197) (lf 1053968763756265556) (lf 12953559197) (lf 12953559197)) (lf 130307497435301) (lf 16644104312)) (node (node (lf 14161191059) (lf 119852807929908) (lf 14161191059) (lf 14161191059)) (node (lf 127007486189767) (lf 16845930564) (lf 127007486189767) (lf 127007486189767)) (lf 8523735143) (lf 105563585675292)) (node (node (lf 14966579351) (lf 900822188511789114) (lf 14966579351) (lf 14966579351)) (node (lf 1062962225558880396) (lf 891820487486259268) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105595) (lf 1409108)) (node (node (lf 8707709974640019669132) (lf 1008916274136924232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066955) (lf 999913479773864006) (lf 122610245066955) (lf 122610245066955)) (lf 3457381) (lf 125358016593996))) (node (node (node (lf 4630683653) (lf 119858310889558) (lf 4630683653) (lf 4630683653)) (node (lf 864796144030826654) (lf 126452293746774) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407143526567) (lf 918836587893719098)) (node (node (lf 1252047979033059346) (lf 981890284097585206) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 128107668906183) (lf 134703329247300) (lf 128107668906183) (lf 128107668906183)) (lf 2023669) (lf 837755298235498524)) (node (node (lf 8338730055520019054755) (lf 109964048384072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123159329751244) (lf 1044949472692207636) (lf 123159329751244) (lf 123159329751244)) (lf 17249018049) (lf 15704342580)) (node (node (lf 12282388627) (lf 1026930674659786824) (lf 12282388627) (lf 12282388627)) (lf 696397) (lf 3375481) (lf 15435874390))) (node (node (node (lf 1630343) (lf 100061195714612) (lf 1630343) (lf 1630343)) (node (lf 13624729795) (lf 16845471880) (lf 13624729795) (lf 13624729795)) (lf 8121032777) (lf 125353386082388)) (node (node (lf 118759605043336) (lf 8412634131997808754742) (lf 118759605043336) (lf 118759605043336)) (node (lf 8560262138234951729288) (lf 138004682899566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2040053) (lf 8265042150715703230492)) (node (node (lf 127005875364007) (lf 12885934164) (lf 127005875364007) (lf 127005875364007)) (node (lf 12544182333624451366932) (lf 130855037943876) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211559) (lf 109963645616186)) (node (node (lf 135802102669463) (lf 8265123241897275113548) (lf 135802102669463) (lf 135802102669463)) (lf 123710025179345) (lf 10470121500) (lf 136354743648356))) (node (node (node (lf 1695883) (lf 109956934729780) (lf 1695883) (lf 1695883)) (node (lf 125907840311491) (lf 134704671064152) (lf 125907840311491) (lf 125907840311491)) (lf 129207851638955) (lf 123155772080156)) (node (node (lf 8043618172539944263818) (lf 1035927978309894198) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8634004080183119200394) (lf 1507464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136356019617974) (lf 1053928081825890332)) (node (node (lf 6862972516324592599178) (lf 918844280918343752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769429) (lf 1044943977549987910) (lf 66526963769429) (lf 66526963769429)) (lf 3277119) (lf 16644571256)) (node (node (lf 34638576050203) (lf 128649974693972) (lf 34638576050203) (lf 34638576050203)) (lf 15772475619) (lf 13422911560) (lf 981884785868357686)))) (node (node (node (node (lf 1138823) (lf 109962706534472) (lf 1138823) (lf 1138823)) (node (lf 69823216705591) (lf 136347898544212) (lf 69823216705591) (lf 69823216705591)) (lf 9003074083391570215076) (lf 11543863348)) (node (node (lf 14161240211) (lf 119855223881780) (lf 14161240211) (lf 14161240211)) (node (lf 1035941177349128326) (lf 2056400) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407344877774) (lf 85770363109404)) (node (node (lf 2885984291) (lf 102260353433658) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 114362497957958) (lf 14966989007) (lf 14966989007)) (lf 2105581) (lf 15436447846)) (node (node (lf 16040452267) (lf 109959619199048) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868874) (lf 1044949476316086346) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3441003) (lf 13691240524))) (node (node (node (lf 11074084997) (lf 11543756886) (lf 11074084997) (lf 11074084997)) (node (lf 1153027620231151800) (lf 9150639022727563657306) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9076870068535266394278) (lf 1026930675263766600)) (node (node (lf 12416376969) (lf 1053947878135644214) (lf 12416376969) (lf 12416376969)) (node (lf 128107132035269) (lf 134704671424600) (lf 128107132035269) (lf 128107132035269)) (lf 2007219) (lf 837755301054070812)) (node (node (lf 125905692565667) (lf 1053952276853243976) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107603027) (lf 130851950936086) (lf 6107603027) (lf 6107603027)) (lf 3227907) (lf 12886392886)) (node (node (lf 169328347856932) (lf 112155958083660) (lf 169328347856932) (lf 169328347856932)) (lf 53332690034775) (lf 3473785) (lf 123159932829786))) (node (node (node (lf 1269899) (lf 105565598990388) (lf 1269899) (lf 1269899)) (node (lf 15235375299) (lf 2056328) (lf 15235375299) (lf 15235375299)) (lf 136904835899593) (lf 9329164372)) (node (node (lf 1270064574820999186) (lf 1008906378532257846) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 58829979623499) (lf 1103509466953613406) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 9150485866255372320796)) (node (node (lf 1400875) (lf 136352327729238) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 14497218648) (lf 52232641372183) (lf 52232641372183)) (lf 3244331) (lf 125356808634426)) (node (node (lf 135801968320663) (lf 9150566957436944203852) (lf 135801968320663) (lf 135801968320663)) (lf 140752589668568) (lf 1053928084040663068) (lf 15436071014))) (node (node (node (lf 1433759) (lf 1035937872303685684) (lf 1433759) (lf 1433759)) (node (lf 1026932878649893058) (lf 1103500665894404116) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9224435015574619766954) (lf 136349911810076)) (node (node (lf 1946378261) (lf 105565599203386) (lf 1946378261) (lf 1946378261)) (node (lf 1679437) (lf 13557104714) (lf 1679437) (lf 1679437)) (lf 206716307161176) (lf 8412697168098940895260)) (node (node (lf 8633913991695749628042) (lf 8633995070778330677320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101272265) (lf 127557308973160) (lf 15101272265) (lf 15101272265)) (lf 3211591) (lf 13422477384)) (node (node (lf 105015911276699) (lf 1026940568519524436) (lf 105015911276699) (lf 105015911276699)) (lf 15772442787) (lf 1138772) (lf 900822191598796858)))) (node (node (node (node (lf 1204363) (lf 1035940076024807500) (lf 1204363) (lf 1204363)) (node (lf 106115691405471) (lf 119855223881814) (lf 106115691405471) (lf 106115691405471)) (lf 57731273252903) (lf 125355869429860)) (node (node (lf 10537312403) (lf 864793395250806838) (lf 10537312403) (lf 10537312403)) (node (lf 57730333745223) (lf 16443572328) (lf 57730333745223) (lf 57730333745223)) (lf 131407076245678) (lf 7527091322972686172188)) (node (node (lf 11476967587) (lf 102263037788218) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 127557308579944) (lf 16040714443) (lf 16040714443)) (lf 1941693) (lf 12214255668)) (node (node (lf 1071961176664260774) (lf 9150566955237920948296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 8781650096957661364312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408241) (lf 15301640276))) (node (node (node (lf 13221601413) (lf 1053965469650600032) (lf 13221601413) (lf 13221601413)) (node (lf 140750441906360) (lf 1035951068054077536) (lf 140750441906360) (lf 140750441906360)) (lf 7047274597) (lf 109960491941960)) (node (node (lf 14563844233) (lf 8043681236124437119030) (lf 14563844233) (lf 14563844233)) (node (lf 128106595131529) (lf 134704134651972) (lf 128106595131529) (lf 128106595131529)) (lf 2023603) (lf 1026926278626541596)) (node (node (lf 1026915284114751620) (lf 1026932878112227404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569923) (lf 8781650060673777647638) (lf 14698569923) (lf 14698569923)) (lf 3547567) (lf 119858981978166)) (node (node (lf 1499191) (lf 1035940071327039564) (lf 1499191) (lf 1499191)) (lf 123710025195727) (lf 3416479) (lf 14630764634))) (node (node (node (lf 112710479093893) (lf 109964048269364) (lf 112710479093893) (lf 112710479093893)) (node (lf 46734412161093) (lf 138001997955142) (lf 46734412161093) (lf 46734412161093)) (lf 1925227) (lf 100066027552796)) (node (node (lf 102814874558611) (lf 981884780365398070) (lf 102814874558611) (lf 102814874558611)) (node (lf 129206509478091) (lf 10067443734) (lf 129206509478091) (lf 129206509478091)) (lf 8523800663) (lf 8265060165114212745244)) (node (node (lf 102816082665643) (lf 119859653361754) (lf 102816082665643) (lf 102816082665643)) (node (lf 1777753) (lf 1044936279626416164) (lf 1777753) (lf 1777753)) (lf 3424565) (lf 13691781196)) (node (node (lf 9076653868811560468630) (lf 1008918475173527628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6913040483) (lf 1105972) (lf 112161729380404))) (node (node (node (lf 1204243) (lf 981896874993221684) (lf 1204243) (lf 1204243)) (node (lf 1026932878649892996) (lf 1103472078725873686) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15906726061) (lf 105564660269084)) (node (node (lf 103364630364308) (lf 1026926280639807546) (lf 103364630364308) (lf 103364630364308)) (node (lf 112713566560397) (lf 15570370664) (lf 112713566560397) (lf 112713566560397)) (lf 9445854497302812360920) (lf 8634112140179386712092)) (node (node (lf 103915460059277) (lf 981894675970031688) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794139) (lf 1071984267011932264) (lf 1794139) (lf 1794139)) (lf 3391829) (lf 126457259802696)) (node (node (lf 9224227824150620029082) (lf 119855223881812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1603338648727339076) (lf 15033491552) (lf 102266125140026)))) (node (node (node (node (lf 1597587) (lf 123156845822036) (lf 1597587) (lf 1597587)) (node (lf 7084410014100092207262) (lf 123153758814294) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407277777095) (lf 9328820276)) (node (node (lf 152835740327954) (lf 837769592020877366) (lf 152835740327954) (lf 152835740327954)) (node (lf 110514274869385) (lf 134704134389796) (lf 110514274869385) (lf 110514274869385)) (lf 974947) (lf 8412535038512355262492)) (node (node (lf 12013854883) (lf 1035930177333149754) (lf 12013854883) (lf 12013854883)) (node (lf 123709085573325) (lf 1044953870201847896) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640382) (lf 688180)) (node (node (lf 3557187603) (lf 9150593976835685220424) (lf 3557187603) (lf 3557187603)) (lf 745501) (lf 3359091) (lf 1032276))) (node (node (node (lf 7231862348606289805445) (lf 837769590141796404) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 13356277955) (lf 1053967665586847844) (lf 13356277955) (lf 13356277955)) (lf 66527500755017) (lf 981896878281670732)) (node (node (lf 118757323341960) (lf 918834385179476022) (lf 118757323341960) (lf 118757323341960)) (node (lf 128107668906121) (lf 134704671621208) (lf 128107668906121) (lf 128107668906121)) (lf 1859795) (lf 7527172387765978988572)) (node (node (lf 1368103) (lf 12885606484) (lf 1368103) (lf 1368103)) (node (lf 5973385285) (lf 12349390886) (lf 5973385285) (lf 5973385285)) (lf 3277079) (lf 128655075131446)) (node (node (lf 101717107957927) (lf 1026932871938097228) (lf 101717107957927) (lf 101717107957927)) (lf 1008928926708908190) (lf 3441023) (lf 136354475212896))) (node (node (node (lf 918820095354028164) (lf 125357211287604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 55531042021381) (lf 138003608567902) (lf 55531042021381) (lf 55531042021381)) (lf 1630363545429098538) (lf 112160655638556)) (node (node (lf 120409073901723) (lf 8265123229802647207990) (lf 120409073901723) (lf 120409073901723)) (node (lf 120410416439491) (lf 10335879194) (lf 120410416439491) (lf 120410416439491)) (lf 7986667575) (lf 85767679016988)) (node (node (lf 129205167038635) (lf 126456723128422) (lf 129205167038635) (lf 129205167038635)) (node (lf 53332287348809) (lf 972881985465417790) (lf 53332287348809) (lf 53332287348809)) (lf 3522871) (lf 15033958496)) (node (node (lf 16711688377) (lf 1117004866230616140) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 12483387450) (lf 105565331488822))) (node (node (node (lf 5570224147) (lf 123151745450036) (lf 5570224147) (lf 5570224147)) (node (lf 1468229558448218178) (lf 16845586458) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1067481769849749676) (lf 981879287236476956)) (node (node (lf 10671579287) (lf 900822185827434554) (lf 10671579287) (lf 10671579287)) (node (lf 130306155323533) (lf 104465953783870) (lf 130306155323533) (lf 130306155323533)) (lf 9445854496202495295672) (lf 12483657786)) (node (node (lf 846771849111306380) (lf 1053952271081701448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232909905995) (lf 8560262132181328658494) (lf 52232909905995) (lf 52232909905995)) (lf 3318163) (lf 13690896460)) (node (node (lf 12953559227) (lf 123153758814292) (lf 12953559227) (lf 12953559227)) (lf 128108474425509) (lf 15436144742) (lf 119859653738586))))) (node (node (node (node (node (lf 1204357) (lf 981894681473007688) (lf 1204357) (lf 1204357)) (node (lf 12684992669) (lf 126452293746772) (lf 12684992669) (lf 12684992669)) (lf 9003074085041039229124) (lf 16644137080)) (node (node (lf 10403111059) (lf 123151745466420) (lf 10403111059) (lf 10403111059)) (node (lf 927851487757353094) (lf 16845946950) (lf 927851487757353094) (lf 927851487757353094)) (lf 69826438324327) (lf 85767544537116)) (node (node (lf 14966841503) (lf 918836584202731578) (lf 14966841503) (lf 14966841503)) (node (lf 1062963875027648652) (lf 114362363740228) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056429) (lf 1409110)) (node (node (lf 1062952877763625100) (lf 1026930672914841672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122610245066907) (lf 1044949476047650886) (lf 122610245066907) (lf 122610245066907)) (lf 3539301) (lf 126457528238156))) (node (node (node (lf 4630814725) (lf 123156845822038) (lf 4630814725) (lf 4630814725)) (node (lf 860289795624386718) (lf 1117021358502264918) (lf 860289795624386718) (lf 860289795624386718)) (lf 135805726941383) (lf 102263910203450)) (node (node (lf 12282159251) (lf 1008911881861857334) (lf 12282159251) (lf 12282159251)) (node (lf 119310502125705) (lf 138002266783818) (lf 119310502125705) (lf 119310502125705)) (lf 2056437) (lf 8043618171436002656284)) (node (node (lf 1351717) (lf 981894682815184968) (lf 1351717) (lf 1351717)) (node (lf 123159329751240) (lf 1071971070456479764) (lf 123159329751240) (lf 123159329751240)) (lf 17248821441) (lf 16643981364)) (node (node (lf 12550824099) (lf 9150620998433449492552) (lf 12550824099) (lf 12550824099)) (lf 696349) (lf 3408249) (lf 15704342614))) (node (node (node (lf 13490004101) (lf 100061329932340) (lf 13490004101) (lf 13490004101)) (node (lf 14161600707) (lf 137998776729622) (lf 14161600707) (lf 14161600707)) (lf 136904835916005) (lf 128652189450324)) (node (node (lf 1269787) (lf 918834387998048310) (lf 1269787) (lf 1269787)) (node (lf 8560262142083443769480) (lf 1103503968992739416) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007269) (lf 8412616103305648078876)) (node (node (lf 819750800901554310) (lf 119859653066838) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232775721031) (lf 13960265798) (lf 52232775721031) (lf 52232775721031)) (lf 3260711) (lf 112162668904506)) (node (node (lf 105015642841255) (lf 8412697194487219961932) (lf 105015642841255) (lf 105015642841255)) (lf 141302345490641) (lf 94568470110236) (lf 15301853284))) (node (node (node (lf 1302663) (lf 981894675969933364) (lf 1302663) (lf 1302663)) (node (lf 125907840344261) (lf 16845537300) (lf 125907840344261) (lf 125907840344261)) (lf 9224444023324234498250) (lf 125354795368476)) (node (node (lf 8043618171440365453450) (lf 9150639002936354357302) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058124478226456714) (lf 12751798334) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2039929) (lf 85770363371548)) (node (node (lf 8633859947400709554314) (lf 8043699260418551283784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426865737) (lf 114362766786634) (lf 66526426865737) (lf 66526426865737)) (lf 3350935) (lf 1572990)) (node (node (lf 1414164371814629418) (lf 136347495612500) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504007363) (lf 13691314252) (lf 1008906383632629814)))) (node (node (node (node (lf 1204359) (lf 112161729445964) (lf 1204359) (lf 1204359)) (node (lf 174826577150006) (lf 1026940568519524438) (lf 174826577150006) (lf 174826577150006)) (lf 9003074085041038983332) (lf 100067101990966)) (node (node (lf 7748434236364146507923) (lf 1035951066443415604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 16443441240) (lf 1646665) (lf 1646665)) (lf 131407344877742) (lf 6863008536317934354460)) (node (node (lf 2886000675) (lf 981886979388637242) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 972886380290703430) (lf 16040730831) (lf 16040730831)) (lf 2105533) (lf 15704883306)) (node (node (lf 12819226791) (lf 8412697192288196706376) (lf 12819226791) (lf 12819226791)) (node (lf 1126021967331868826) (lf 999917878491463768) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3457387) (lf 704596))) (node (node (node (lf 13221568645) (lf 1053962171115716698) (lf 13221568645) (lf 13221568645)) (node (lf 1153027620231151800) (lf 1053962168028708954) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9076843046387410583718) (lf 1035937874786959432)) (node (node (lf 14563860617) (lf 105565331111990) (lf 14563860617) (lf 14563860617)) (node (lf 114912455598217) (lf 134705745166440) (lf 114912455598217) (lf 114912455598217)) (lf 2056439) (lf 900825489059938332)) (node (node (lf 125905692565637) (lf 112163071623244) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107619411) (lf 1044936278686892054) (lf 6107619411) (lf 6107619411)) (lf 3293443) (lf 109963377180726)) (node (node (lf 169328347856916) (lf 981896874993287244) (lf 169328347856916) (lf 169328347856916)) (lf 69825498701915) (lf 3506553) (lf 125358956118106))) (node (node (node (lf 1400971) (lf 900822184887795764) (lf 1400971) (lf 1400971)) (node (lf 8338874188302428700867) (lf 16845832328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136355080093924) (lf 119855827861590)) (node (node (lf 1270064576834265106) (lf 1026920777310175286) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1486246156249423938) (lf 1147016) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 8121147479) (lf 900805695837372444)) (node (node (lf 163831125205026) (lf 12885934166) (lf 163831125205026) (lf 163831125205026)) (node (lf 103367511432038939215151174) (lf 15973613678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260715) (lf 128655343566906)) (node (node (lf 9076653869361651925158) (lf 981896877409255500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140752589668560) (lf 1116978478823964700) (lf 136355146301546))) (node (node (node (lf 1695903) (lf 1117002666804314164) (lf 1695903) (lf 1695903)) (node (lf 918844288368394372) (lf 1103509461987557396) (lf 918844288368394372) (lf 918844288368394372)) (lf 9224444022773874507946) (lf 10470015004)) (node (node (lf 86322065875085) (lf 105565599219770) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724082885) (lf 1704072) (lf 114912724082885) (lf 114912724082885)) (lf 206716307046488) (lf 981870489130188828)) (node (node (lf 103915460059301) (lf 9150503904843137646664) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711950553) (lf 130855843856494) (lf 16711950553) (lf 16711950553)) (lf 3260743) (lf 119860189937736)) (node (node (lf 105015911211163) (lf 1035947767908483156) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 1106006) (lf 102266124795962)))) (node (node (node (node (lf 1335435) (lf 112161729790028) (lf 1335435) (lf 1335435)) (node (lf 106115691372703) (lf 1026943867054456918) (lf 106115691372703) (lf 106115691372703)) (lf 108203214782563847118798918) (lf 136350985707640)) (node (node (lf 10537312389) (lf 7379535399074901999670) (lf 10537312389) (lf 10537312389)) (node (lf 57730333745221) (lf 16846274670) (lf 57730333745221) (lf 57730333745221)) (lf 1076488969238724782) (lf 819740899725983772)) (node (node (lf 12013838499) (lf 981886981804605498) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 1044953869933412440) (lf 14966972615) (lf 14966972615)) (lf 1153058959936815292) (lf 1572916)) (node (node (lf 1466419) (lf 981894678385999944) (lf 1466419) (lf 1466419)) (lf 794715) (lf 3441009) (lf 15435874388))) (node (node (node (lf 11074183301) (lf 123156846067808) (lf 11074183301) (lf 11074183301)) (node (lf 4765294659) (lf 1117015861346893920) (lf 4765294659) (lf 4765294659)) (lf 66527500755045) (lf 112159246417996)) (node (node (lf 14564139157) (lf 8412616117599299239990) (lf 14564139157) (lf 14564139157)) (node (lf 128107668971721) (lf 1103509465208782916) (lf 128107668971721) (lf 128107668971721)) (lf 2056419) (lf 1035933477881298972)) (node (node (lf 125355399856260) (lf 1035940077366984780) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569875) (lf 13959905306) (lf 14698569875) (lf 14698569875)) (lf 3383707) (lf 123157516910646)) (node (node (lf 34638307581975) (lf 1053954470104957004) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195679) (lf 3359103) (lf 125359358771296))) (node (node (node (lf 112711552835717) (lf 112163071557684) (lf 112711552835717) (lf 112711552835717)) (node (lf 55530505183301) (lf 138002266390602) (lf 55530505183301) (lf 55530505183301)) (lf 61030076801067) (lf 102265050841116)) (node (node (lf 120407060603027) (lf 1008906378532274230) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410282221763) (lf 882787999464062998) (lf 120410282221763) (lf 120410282221763)) (lf 8523800631) (lf 8412634117704157593628)) (node (node (lf 129204361732267) (lf 1117015865776078944) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348821) (lf 936857585553293354) (lf 53332287348821) (lf 53332287348821)) (lf 3473717) (lf 1572948)) (node (node (lf 12953526455) (lf 9150611993433217990732) (lf 12953526455) (lf 12953526455)) (lf 7181475939) (lf 12214919222) (lf 11543412788))) (node (node (node (lf 1543675923) (lf 112158642372660) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 900814493943660572)) (node (node (lf 103364630364300) (lf 1035933479894564922) (lf 103364630364300) (lf 103364630364300)) (node (lf 130305886871693) (lf 747687707224096804) (lf 130305886871693) (lf 130305886871693)) (lf 9445854497302812360888) (lf 1053928083168247836)) (node (node (lf 130303739125901) (lf 1008916274136907848) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376087627) (lf 7969876249829001691198) (lf 6376087627) (lf 6376087627)) (lf 3490133) (lf 128656283091016)) (node (node (lf 9224227824150619963546) (lf 1026943867054456916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1603338648727339044) (lf 15033524320) (lf 109964049088584)))) (node (node (node (node (lf 1597603) (lf 128654404042836) (lf 1597603) (lf 1597603)) (node (lf 864796144299327662) (lf 1053967664244621398) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407277777063) (lf 9328836660)) (node (node (lf 152837887811602) (lf 918839889314283574) (lf 152837887811602) (lf 152837887811602)) (node (lf 119311039013063) (lf 1103500666968145956) (lf 119311039013063) (lf 119311039013063)) (lf 974899) (lf 864793393505976348)) (node (node (lf 15235080355) (lf 1053944575842664506) (lf 15235080355) (lf 15235080355)) (node (lf 123709085573321) (lf 1044936278552674324) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563509310) (lf 14630469684)) (node (node (lf 3959873587) (lf 8486529204579442917448) (lf 3959873587) (lf 3959873587)) (lf 794709) (lf 3391859) (lf 14630469718))) (node (node (node (lf 1122439) (lf 105565330522164) (lf 1122439) (lf 1122439)) (node (lf 13624713411) (lf 9150639029324633423974) (lf 13624713411) (lf 13624713411)) (lf 8121032805) (lf 1026932874287022156)) (node (node (lf 118759605059732) (lf 918834385313693750) (lf 118759605059732) (lf 118759605059732)) (node (lf 8560262142083443769540) (lf 138003206504536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1859763) (lf 900805693018800156)) (node (node (lf 161631833481250) (lf 119859653066836) (lf 161631833481250) (lf 161631833481250)) (node (lf 5973385237) (lf 15570763880) (lf 5973385237) (lf 5973385237)) (lf 3326231) (lf 136351656640566)) (node (node (lf 105015777091751) (lf 1035940071327055948) (lf 105015777091751) (lf 105015777091751)) (lf 123160269275294) (lf 3473791) (lf 15033417824))) (node (node (node (lf 918828891447050372) (lf 12885934132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97926681115941660810297348) (lf 138004279656552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1630363545428901930) (lf 10469670940)) (node (node (lf 120409073868947) (lf 8412724203990356328502) (lf 120409073868947) (lf 120409073868947)) (node (lf 129207314800843) (lf 11006967844) (lf 129207314800843) (lf 129207314800843)) (lf 16712130791) (lf 981870486714220572)) (node (node (lf 102816082649251) (lf 1117021363334217834) (lf 102816082649251) (lf 102816082649251)) (node (lf 66526963769431) (lf 1071961177267748926) (lf 66526963769431) (lf 66526963769431)) (lf 3359035) (lf 15302393956)) (node (node (lf 136352328261814) (lf 119852807929940) (lf 136352328261814) (lf 136352328261814)) (lf 15772459235) (lf 1572999) (lf 900819992575541302))) (node (node (node (lf 10134659219) (lf 126450682986548) (lf 10134659219) (lf 10134659219)) (node (lf 1468229559387750471) (lf 16845717546) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1957999) (lf 1053936881274535964)) (node (node (lf 12819095707) (lf 8043681238323460374586) (lf 12819095707) (lf 12819095707)) (node (lf 130305886822541) (lf 13960151176) (lf 130305886822541) (lf 130305886822541)) (lf 2056427) (lf 1573036)) (node (node (lf 1062952877763674276) (lf 1117002666804412488) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232909905947) (lf 8781623061066245931070) (lf 52232909905947) (lf 52232909905947)) (lf 3375461) (lf 13690912844)) (node (node (lf 12685107373) (lf 1053967664244621396) (lf 12685107373) (lf 12685107373)) (lf 125909316706469) (lf 15436177510) (lf 128655746760810))))))
set_option maxRecDepth 524288 in
private def p20118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c5d6423988f60c02119c045051908be6198542845708cc287822a845b08bc28084ff045a246c27f80c90dea1bda116ca2f090a28aa073c0e7150103a6000852f0a91039e54484a7008608b452680e7016602e422c80e9020201241478a6715222a4c03b8349047103a61168a4d08b2039c021804d0a02140c074807500920a3c3838239813e14f42c8856f151a2f041518a85150e08e413d470795220d246178a9288b3116411644a7845a1c1c25d84af03aa14142848231149a02e4073803f094e012454682bb09ea077a22cc70714e5039e015804d0a12140428180e6845b29f45418a89045a010c526891714c230641168a4d176e245c53f8a6108b13116089813688b3079402184b7095e012415d842b08b22a5a53fc57d14fd245e1168a4d176e29842be8505122e010c2808049188a14041b683b8922f29fc48b8a92976f08b427f819114922a32530c02914c108b61168a7c914b013c5db422d845a2a0a1bdc03f005a0122116ca89188e08b408284bb095e0754282850904620dec4524c479512140411683c1061a2a322dac06f0b6930661518048845b293460c85050a1208c425d84af045a2294562c0ad03a908b628484bb095e14140e7822d1149245e1c08917158931161e883b898870db41e8445988b2246a2b6c5410ad9245e280850303ca146448b45738b6615ca173c05105cd247e28084ff05d70144175491b89fe140c48d8485123d310618d819109251bd627f8483090a246c06486f4987f0c542494c3d8326124a478c18d092516d603684928b3f16d42cf84a2914b140428188a512aa083447845658b2215922b8c1150305159e2b3857098771e9c5fbcbf7185130e60198171186f0454098457d809e15f260fc113183d306e01b8c1a8aa716d42a94c358b5e020407d457d89fe140c2be45618b6a1582619c5910a9d30c63d3819b17f130be280850507720f0418f83d0850f0114185823d050d308604989408afb046c0c4816c8aef16c43d3452f8afa14ba073c007005203ec07345338a6615da355c6ab0126244a3d3c4cb09d515ee2da857a8b5316ac2d4422f89fe140c3a787d10a1214143d3820b041a1d8c39e81d7045d1e9e27f85030e9e14043d887d10f4e13541d9851f0b7616d42b08c208aeb16d42ba4c2d833606ba615c4d50762147a614c19b0359309e07f8226984b10dc5d9470781fa1c1a611c19f041a07a2610c1e903361c92524c30f092516de2dc85b717f5157e0cd81e90abe16e42d284ea87770eec5244c15982a089a60ec0811815306e08981309827140c6094c178a0607740ed821e982b01bc2494c13844e075c1114c0f820e0f02604c5b90abd2aae0378226954706b448ecbf709d5154e2a981ac8a97043c0a081510a8b15142d9854a9237140c27f891d0906246a0a0c10f02810a0611d834d05011c1e026870682772a5c551813b1501298e0168bc88277303c09d818f0086140c28084ff037e089c0a3806100de041c07f801f05d6298c60d8a889547063c0218aa302263074540453b8b4614ea553c2a308552a8e0c785090a0a140c6098a97031e012c60a8c17154603fc083806f0a12141c0bf8043183a012c28084ff1556306c6048aa6983f063c0218c1d837e051a551c18f0086051c0df8aa29837140427f8459105e29f460cc3811525305e2848507031e012c60a817f152e305c0a184ff0e1e1c4c243870c982f007c0c7804b182a140c28084ff044e01bc17585090a0e05fc53f8a8909fe11643874c158a0613fc08d816c9827089c11181bf0469304622481368a8316cc2a04c0f8a12141c28184ff0306061c027818b022a05b2606c3130781039602680e4981703fc2d745478a7a16442a3413b8a0613fc027813a98130bcc1734bd180a22f42603c5bb0b1716d42c547078a061404383413b831605a2099c133001204ea602c10f027d1c1e04380e88b331c241d987068a6314c42cc4c038a0e12dc253802d005e1032600c4cb0a3a2e765ce84e897ff002c00f8130974300bc5e045af8a0614042aec04d01d108862658ba0843f0884036821e8a6b14d42ae411f823a047c26145338a6616ba5fecbf30a6f14dc2db4bfb8996147a5fcc1af17ef169c5fac5b50aa515e62bc85378a6e16942764bf389ae147a2adc5b90ab516862d084a297e316e42bc4bef8a0607d40fb81a702cd15562d5855497db12dc2548bb897d706240b34be988e60b6c1804be78a36126c2db85b90b252f96003801d04dd2f8e08b811517b92f860fa8bdd009e04540c58166978709145e14bdf80a20c4412282ea961b2c3458944fd8a4613f2586cb15052a2c320fcc50303fe07e25eec50303f12f6e101851697b301141434bd78ade164429e4bd580ca01ac0104bd3808a0c441434bd186260baa5e7c31b00e52f3626f84fa9797007404c4bc9807e0aec0244bc786d613f25e2c03f056a01225e1c05106220b8a52bc50507a10f1e1e385168777295c1c08a5c87730eec03783b8978300fc1578048977f11ec25c84ab177b081c28b4bbb897212ac5dcc2050a2d2ede0c68168976b046c0b24bb389d60fdc5d8c5a70b0316d42c04baf897212ac5d6c47b0a2d2eae01c80fa975302145d3c08d01e92e9618f80729747132c2178431086611fc5d0c4eb173f14745cec5a5173716e42db4b99811a038a5cbc4d109d9) (ReplayFast.packedGroup 6 0x3376242851a98db081c6364cdb81b203d266cc5f5073e17aa66bc3dd085d3356035832699a700240a34cd188c611942154ccf897a13040924ccd8342332e0ff81f4999308dc148827a998f12241f2842a998b08fc1714cc3870e1572660c11f028d32fe02d8cb98402145a1c0c381019d32de12684c2993b081c07b80fb01021572637c1fd18dd3176020803f01792f6e2d3858107e92dd628181fd0a2d2dce26684e896bf149c5ed45b3858a16cc1644a6784b2188e1eb83f48c17132c274460381ea17fe018805e8bf70b6c18245f787ba188a2f8c409080e00ec62e427587ae09d422d45e987b6116a2ecc20708f601640c145a184c609a4010449780a2013c5334491892214942e38203193912462e382030096013c248844f08f2060a248c4970b8e080c2ee804b009e16842ff806500c6180c248848116e9165e2b48596892f177421985d9092e32ec2c78606892f176424b858f887217fa24bc5d90866018c2ee80650c0e17fc2928cb7087617c424b860b0bca12142c78b730bed176665c85dd00c601842f484df044e181c032806300a2013c21f85d90bf6182c297820d0c06124c2418b5e8bd310cc2e38cbf087e11142fd85e508f20f7420382670bda0e942f44cbf8bba10cc65d8606997b137c65dc52509ed2dce032806107620efc5b94cb99932172c1d38626996f01940318051009e12c426f860c8c47112420345cf8c46024c2e74cb180a201341c84c9b86de13e2309c32107a118465cd851c8c1f0144027852f0096006400284730c25183624a846e8b8f184464c83a70b8d17760ee8c9b0bba32c43078c990c19184e1828303064209c2306c19f09a218442e3860d06b6184a306c60d012632d60d785b18ab216c42764cb3898e11e428b4cb1840632be025804f030605f423c8c92995b15ac2ab4cab833206ba654c04b009a03e2653c20d0441329621f85fa994729cc2354ca180ca0184028804d077e0e4264fc3d707ed32760318061044e08c264dcc990b9e0e9c3254c99840a323a64bc04b009e05f264ac005002e04c2649c005002e04da29ac1bb0a6a16c2648c3270605153e268819f035e153c0dd4c8f8096013407b461981261862646c5830b79322e0c4811b0291048e01a805e8243048409184c29913017c103805c990f134c28e463f822a05922dbc5b70b4918b65d884ea8c5718b431582590c7d18b612d82550c59321629885ac9907013c0c58072990311cc2344c7f831e051a63ec08b0ab931ee01d802098f30f9c63bc4e3098531d6038814900120122639c0fd010e02a2638c45d0447082c0a681f283db088c0f68a7e98df08440d081f297fb08345fe4c6d80b203ea635c727087e1c8a27ec36f09f931a61ea83f698cf0dbc1e64c658a4a145a631c4830a3931860c5822498bf077427c427587ea15a42c6426d84da002c13a4c5d847e09ba62dc4f5096210221c1c3b30705316602c80d901f1315626583df05b60e3462a846698af11fc28d4c5588fe0eac28d4c5382ba07e222fc48308bd31461ef8466989f0b6c1c64c4d81b20e3a625c3e30041312626584ec988f169c276453d898e14f2619c3e307c20082617c1ff0a2d309e0ae8468983302dc07a4beb82ba07ca5f1c19b03d52f862d484ec97a70f5c2304bcf831607bc6134bcd800e04c25e5c23d05362f625e3c2e705d608fc1834bc5806e04da5e0c4c7026d2ede1f28466976b00a402e4bad81fa021c0704b9988f60c12549c36d0795246e0178bc4836f06dc04e452f88e2246a072c0e101ca02341c64427805a0af4024442387da14ba124c423084e130a123c249048e130a548c24304dd0a26185828895130c3415c8326950f01040818072950b11cc2364a8387be101a53fc223044a080453f40cb83ca032a540c22514ff06845ee4a7d842a01ca515c107145529ce24a849314cf0f942364a61846e09ea03fc07f015128be18d85b89457064c5e7491b87be11b248bc19b03cd05ee1c983c082f305ec0bc85168e0f2f8c09845b9832612522d9c30b0465060623a817e82fb060428a817c8b5711cc28b45a385f6017a2d0c4750305090e1218241098515960c982248a9f156c2a8420f8a9e1594107459d80162f2a2afc4d10abd166e2818be08b1f13145e345838b5616822b4c5ab0b0500062d180008ac715a42b145598ad215622c4c59b0b1d16162cd85888ad7166c2c244a38b72128a295c5b30a5514b62d9856a8947167425140018a5a0002295c52b00011bde03d809c8deb013c5f544fd898a13f22c8c4c517990b8e02882e280bf012c02f4409898e10220a3c043028d0b9602882e485d30144174446989fe11a20a5c04302950526021814882db013c0b64165809e05920b3c04f02cd05a602781688adf013c5da416b809e05aa0fac50303e913d626284f4871f14041c7446d89fe11b21c8c50107210e4e2808392871b14041c64289808a0a22054c04101510176025805c80b7012c02d4407898e101a207c4c7081d102e263840a881b131c206446b89fe11aa237c4ff08dd119e27f8466809300fc02444f7898a13da27dc4c509f513e626284f883f7140c0fd41f78a0607da0f9c50303e515260268b9881c7013407140e1809a03821cac50107290a2e022828a8a8709145e9453d88ee145a297c3eb0041129e17d832288b311ec0bf428d8a4e)) (q (ReplayFast.packedGroup 6 0x7ea316c62d0c4534ee19789e69a6b34ac6038d348dd70e9c37549c787320e944e34d3987320e9443a4d37896a051c2184c5987c63162375c399073e1baa65cc5031971273e1cc83a5139d34d624384d30a35311e0cc859f188d27161cc83a5073e271250ec35b1439343e1aa82c698df1294254842a9503038c54081f6887b053463744178436320a13cc279087a0d8420b469b873e1a6a20bc4ed0b5a161420b4c2587aa133461244db8332136c2514c4b881e10241358c4a93ef343c4fb4d3386be21e2698c4e303a526161ad8367130934be1c584c29a3b34745cb4ce5833233942764d298a06080406c8d2894cf110c5334437899a10da696c19903592b861008ae0996f092c65b4a1786b60d9450b4d2b87b6121c22d4ae795ce080406c80f69a530e3c25585169a4f07f40d0821103e91b5636a8d270da20e843704d2787460ea44d846d5874a0e7c1d386d480bb00cc02e46b3925e0ea43594d2586120f3a691c30905c910de21b84ea9a43140c0d08c789a3f091418882e49503038c5404d1d8332339268dc05703050bae125808d17aa0baa66accd509d934661758309060d345e037822498cb10fc22089a897c3132c5f0458d840631922b4c58d0ad2188a318c00f0c613456678840e9a1301b40378d089a27031c5f141b1833206c2688c4c50a46145a687c35f13c5343606880f69a1709341754d0982da007c1754d078872341666e8b9d973a16f24c4c35b06ce26225b9c43916e5340e13385f69a03121421c8c0081fb03f404380e299fb33942774cf98b1633de2ca849a99bb134c66e4cf5890a28124b9c3af0762277a1b4c35f06d225ca66acced0b4d28661d98a189987082c5884cbf801604da03fc07f018531962628c6498d312045034c5d8b6e13b262cc11508193156133840c98a3120c6004c138ab206ba5fcc35b17f12ff667c8b9697f306640498bf9172d2f6e2c485bf0a392f2e135812f08192e762d487a6960312146434afb887e1b3257cc44114cd2bde08d818902d90a861508431089d0d8e1b1836506ae262a425c4cb09a2212a579c503197d2bbe26b8bfc95db04140544acf88e631520bac43702e9297623a821c87070cbc1c14a558402316208ec11d159d0bb608082ec877710d4634406b820e1592033c067007e011452a850100d60eec1e08a5c95d711c462844a78202129a014c029009115be0c4856e95cf017c004800b02ce2b9603882e495c703641c84ae181b22b7e1c784c117b92b7618d818d00e50c5e18b8bca95b707bc1184ad5812206ca569c01b000e04da567c1bd0295294e089814a8eeb0f7c23884088deb13040e9407f80fe0312369c0370131193e1cc83a7074a1b4a322c4d9099e1354520452b888214aa315c4e307ba10aa2b9c4390ee914de3b9852b888a1f12253c08d198504d608a8134891f0fa4010448d89962e7428d43c9844e08940fe8bdc877b046c37a42ed86260e241de42cf88e60fac16c846684531234038848e843b05740bf41b7806a016a0bac4cd07aa2f6c275400f808200fc0078ad481e314dc28d400f801e0a3c01f8aef094e2b3a007cadb15de003c147803f0006292c0788acf05e63222078ccfd002601ac48f8c5c801f2bac322803f001e03c411d8ae900ee010c01f802515c22b9c0db8539159e14ac67a810b15c630e456f40f1807e2bb2007c03f15da03c46098aeb0c8a01dc0348067007e000c11d83c90a1e144c1148b01001e32241768a53004a18ac10e81b515a605d429c86f715b905d6021803f0ae614ac167845502ea193c087810d15ed193e021803f15f6042c57c417580d200440ba81668c57144c2878515000607fc65f43c995d603c46098adb15de0a3c3278cd518260f141e4836f0c56145c147803f14a60a4c57a8ae515e5294e01f8ae88c5700fc28884c714a60c14315464f851e00fc67b8a4b0c9d304e03480671826039a62ec3270792145a578c33909852b6e322857981223172253c06b094d0d3e2678579069d03c6322809115b5003e033800f000603c4578805a99eb043c2954aeb807e01145754ad3800600440bc81308c8b1914523803f016e2b4a572c3ab19e9291e01f8ae48c9f0f2428b806b05fa0c8a315c28f0c550eee1d5806b00ce010401f8013001e1404523891f0b5e0d341dd864e99eb143467a83ce99ff13bc67dcc85093533d60358cfa99c316b4277413f821604fa299c53309dd2c1610080e295b700fc02080ba95b32fe427546458c8a011401f8ad9161e01046708ada95b32b643224295852a0a5c5824ad9808a010401f8cf515b20d242f74cf5868e17ba670c34d0bdd19163228aef807e2bba588c5b70f4d1916147806b0c8a0c8a578c1ff01c12b5e5888291161519163228cf5007e2bc4022803f15d6010401f829119c22b5a67ac2fb160300fc5674aff923a32aa322ccd919ea00fc32283c5016e2c02322c03f15fe33d231bc0d9034207d2315c62b0c6e095c3224aff816e2bfa67ec06b05e20c8a2d8c5b1185933ee191847708a533e62d38bf5195533de1478cd499eb00fc5694cf387ba1022678c45308a20f742064cef87aa0fd2676cbf5036533ae265851a99d30b6c2334ce788f601641834ce58aa6169a66dc20119b5076627081d9197532b665681ac99c7113409b4ce1869617ba66fc06b00ce0efa617c503185d) (ReplayFast.packedGroup 6 0x1304111847d05ee1f6a3f2c5bf06ee088c3cf87db87ae361c3ed479f9aee149c100882486ef03646c983768c930cac3cf45bf8b7e1f94324882f905e0e6440f484987320e9446047e58ff216fc0d08197044622043f2839910911f961cc83d70fca10fc2688611067618b2424c3d7109210fc2688b970c5a169c19d859e910316fc324c8810c9120061cc83a5139516fe4008223040216fa46cc399105d23461cc888c8b7f16fc1cc87f89003080411180d903ea082c40087fe9077138c2164801887e314440045bf92aa2544241843f1802182c10585a718ba07ca21ec25b1b21088e11185bf087a2734324cd770982080406c8c4d07260ed417280f70016017a21ec4ad098235dc100850311a2149c28b843d10620bde10082f6887b32644f386491412283441d89f31a760ecc21e483b898220ea468c821106222060d084c11aee080406c8c4d07260edc034c05117de01a46424831873220c22dfc5bf1b1d20ee06c8d888b7f35dc25a8c5f1aee1fe428d82010a06344426082f781b20bdc1c945218b0233da28dc3990ff90dde1008d708447088c6c789cd06ee146c1d289d88a37080406c8bdd029a07d4105837715ce0eac29083a513b90dde4e68a09141a279c26a820101b207d45ee820b029a35f2111c22306ed137610080d106d10dde2df8d9306ee28241cc8a2c86ef16fc6c98377107634ec26e839913cd13761d98399087b13541eb88810906146c2dd85bd0b16137422e843d11a120ee6c98830904b0844118437786ee28322dfc95f104216fc1cc89528b7f20ec6bb820101b207d45ee820b029a062c50d83b704362b8c1658bd30b1216fc631857f89aa135c46c445f8402036469481f517ba0ed41db8c8286ef0e6451842239aee088c6c98d9501a2365a111c57f073225041cc8d77128a080424188250882126c241845f06ee088a412c3990c26248a2bfcd770402140c6888d9b12a236746bb82010a0634446cd881b1aee08043098483124e096457c84410ad215fc0a68b9b03e6082c28e84d5104936766bb82010a0634446cd88328897137c2254d9b840203646ab81f51b33086410d8a1a9b2f148c633836f07820c741e84d959aee148c10085031a2203dc17e836f07a1112e291836b089613d2309c52306d6184a62fc52306de317a6c9c20101b207d410982151437080450d8d7701b23524008807305a60ed457149cd939a0e641cd89b8939b27cc1d289cc9b2309644b74d8f840235dc281847d1a2136361908c429a770cb469d4d8b863a01ca6c4cc850725361e21f8d548fb71f6c4114cad995a0fda247c3e7091d1eb63c983990f59361621f8b9d190d31760a6858b08b9311e2658c5c9857311c1fb4be198562f842de4d8387560e42670c35f06ca20623edc833065a1f6c30887ea946728cc1cf8a00988f15ac67045698ad2117246ec39911b918462688c468b2718442c94d779aee1c2a6c0c05501f5321606c820105ae32146b34595890616522c1c397073e1e4226ec19909ba160a6bfc39f104514862418520980f031c07a452188ba301c2904d5f875e357a6bec48317b72f6c22ec3d708b935ee241845c9ae335240048d7095cf036457383909af31304259850d1aae13e60ed84f89aef0e7c3824d5781b2080450d8c611aae0e4417bc2f701ed35d605580f49ae7091c1194d7180be03da5cfcb9f09d935861cd887685cf0c24173487d90fa0e7c1cb887a90fb21f41cc888a997712d40ee8cba9a9f00d407c4d3f8b42101a642c05501ed31865ee8c6103e931c6385839f1a7d28d6134840a93ab27f41d289d493c3007c4f04595890228d222fc5950b26162c5cd851b0a42127463842238b2a164c2c58b9b08be088c6a74bef844a2fba5b9c31305c9204e409839f0742203a409c81d074a204a2c2cd5b190a2dca20cc5ad0b0a1062086c10d000215340a749c587ba102a4d7c9c5135d3246241849a9363002400f826e935f26c41d08397135d31de26383dd18ed25de4b183a112ed27ee26b851c930b11dc005805504d63462299c533068906e60cc84d103710da60308d5686c7012c028806519210036026800d1ad50d764c2836306d20d724f0c01b067235824cecd6703e526164f08985133927864f089fb06c225da50dc04d002e35224cec99d06b2286a1aec9e706ba25fa6b7cbff0819239626584d1099a2392442c885111a0eb4444488587620ebc4424719888a1c62434c44510d135760eb8d5c9adb120c2464d6b83ea07dc0278d669ad3013402781f69acf069c0d480209acb134426788a29a3334641824d63847e0b926b0c4c70a06069c1f184c2990f120c675448799f6182a1edc3db090e31c46434d5f8762251a6aec2110455356e242843909353566217842d06322f626abc06d020e2fba681c4771a0527ae2638477197126c64f5839b136135562418d5399f61e9a6a8c3b30a35353e241845b093a147241ac835073e207a6a6c23f05d1268621f84451341352e5d985a70942154a656c49f1959351e25e84b31a8d35265ee81f50316059a50ac4cb099e28526a3c1430861351625f81f297632ec4274427987b609e24f7c1a1043207ca4dac9ef073626d2695c4871a56301c6434d4393ea0e6c4dd4c5998b2059a6a0c8cb072e233269fc81b072e2072370cd3f072e0e743704d3f93d60e8c36f4d3d8342))) (q (q (ReplayFast.packedGroup 6 0x3820e0c1cb038208aa6c9cba107a1364601681370262352e23c84068a77081c23a8d108623148c1e8418987ba111c204411b823606240a3423386220914119433188e23642000c53b00020cc45f74cad85b60e4a308c611093a32b2308cd4b09d50fc6195861107e2347209cc03b027135ce0a18130991b14342044be186be2f825f5cc8d0a3d165e2428439194d16262418521193d085e24d859707e9083e10b822a829f075c115411183c60444107814e8ad70f5c2b5858917d60fda67cc483183b3074118445b99f2116a1b5c52306d613d2077c1551aed038e07780e28ba7013c025817d0ba5052e08e82331ae6007c0e1814a84f708ec13d4d9187be11a22d8c4cf0b61363e1f2810a9b13036426081f49b0f08040fa4d7d812632aa6bcc19b03d117d61cf85f49ae3031c6114c278336128a5f5c45d024e05340bf413f83fe2faa085c475184d03a608580e9027d2e6602c8b988dd7149c1e746e18dd61b825e5c47b179529760ff8a5c8bf711cc2fd4c678a46319a672c47919c92e7e2818b9e9937138429181db1935355e23f849a9a8705540fb45b78b6e182a58bc04b00a20c12584c04d00a20e4a149cb0905262c5a53fc0a703a524ce25984b5011d0036100804d009e01840318a7f001924be4978933074a24fa31ec399074a18f269dc40f08120f841374d39897e12c40e844298852130a694c20501f525de4bb839f074a25a267bc4e3085d33961f1812d0811337e06b809501f121d601080d51ad519163228874990b0eac1e6445f88be0d6c1b3892490e734e443d839b10e524be1cc839b125d1c6e1d2871a93cf01340278bdc93ab279c4ea423f80a208fa62fc10703e931763a383a50e91220606b8880986b145c61a80f6983b082c1104a7d87be102453e8c0b8076101a5e6c01b1799019e03380f701f601345cf8081183a00e4073823f847e00825f7c077013d2f1e0c5816c973f007c00d85010aba302c0378b9d923e039a5cbc24b05c50dfe2b0859f06fe07a2058c1cf01620752587c18f02912be616b830085270a4c58742e5866e035c1728b7307250b961c6838f05ca035c5ea4af381a60e3a29ac4cb0a6a3122573c4e3144a130a4afc95f0e2d2b7e50d872c901320241b2880294fb0f7c2368c37081128960d18a248b4700d42d14a31820a030a516c0a7017928960d28020943708343a149f3832205224aac4cb173d03c626580f0875b0eb44aa49e7873e0e844dd49e583be2dc239ac735075e1cda4e7c3ab1061272e48a8c291105262602c8302930713040e748fd86ce23f24abc8ed041a22824a9c953075e255a4afcc290e85020e0418085098515fe265857e92a31764398400f801e178a46cc4cf0f55220619b838e90eb13345124833812a03d2417c71b074a1c72398c755074a1d5a27cc733074a1cc226ec20707be11d40ae846909ba13e406c8adf03ee064c0838a7e89f313e441789ae89f320bc27c8475040e13fc68889cc90632e7467544f982ba0f7c23a846909ba131c236831505c6092c11f84071066081c27c88d9032e103427381df024e004c02882cb030621d40ae8207110220c246cc20703f207cc0688564910310cc1aa847f11b207dc10582210732220246cc43306aa13bc2d3857b018e03441cc807309162394440838310f23394464488199fa220a418c355086611fc0ae8207106201cc06881f903ee065c1058221110120c6219835509de169c5fa819303e6065c41883a5035a21ea440ccfd111921d6219847f10ea07dc06880ef00e6122c47284eb0b4a2e6c0628a6307960eac675836890eb28ac2dc83cb08920c8a419c15d040e13fc0d08c790b7207ca418ccfd10e913e627384dd08ea131c2948c2e89bb0f7c23a815d08d211b402884c706ee13e426e882f82ba1762412c21314f913e610380d915be07dc66f8a2a89bb131c1bb89ae882f03440fb437788ea13fc5af4369939e350a178c003002600fc0228273058101a6111835500d235dc29383cd09ba0f4418e8201078203641bb80f7095a015417e8af280d3088c1aa806906d220bc11183551aee0bc4402832107960eac20b835b1b0a20b220bcd8510450bc6111806906aa0da4178895307322082178c35505e10da60d08d77040203641b48bdd1a9207d418e8011082d0da610080d917ba35241b4815f14350bc66bb852309c213e2168c303178e0b445e8406985e2088c034882f0ff22094418481989962062418c399106501a61aa8d770402140c06c80f700d20bf417987e515c612ac1e34825899610fc40cc33d0c59201640c836706b6201240cc81906c2200a318c98912fa0d844f2445f92460d8449e42f785ee0d9c1ad898285ef277c1b0897485e3088c17b83551aee0804281883105e214342858069078e20942608c4c85e320c46bb82010a062204190863108be130425687e505e2145a22fcd771b36117a418c831104101a610080d906d2318426080690fc90da66bb820106d20f2a440c35507a235da17bcd770a4608042818d1104460d5463384dd1b2e35e417b48259aee080428180d91aae03dc1e382f315c51f6e0a687da8fcb03641c947db859611822dfc44110dd11f61eb845a8447088c6bb85bf0a4e0804281881f0fb61304256851708fa0bdc46c47db903e0ddc46c42238a0635dc2df852704021f9425685170342) (ReplayFast.packedGroup 6 0x2b62701c44919e534fe13388a6994b077c05f485389162eda41ecce51a7d1bd6652818f0de91a3e41e868f0126226a356c8530d5a024c48a4dc58d3e1aec106869099932134611883e8b7f10fc2df4b4f89322d3a08fc4bf023d2fce1d38668922312fc0d28d3e8d5727cc0ea46418d561c922a3c9111afa1aa20a0c64112b5027e0f481e7013e151c0a04be1841a2fca46dc4d10996236a172c20d17c10b5e16b8dc48037006c17240678a06019a034c3ef00d1088e1f7822286e3149c1e641db83b60dc229dc4ff0a750d1e1a38cc8841f075c107400d80320032322c4e70c892a0e2388a829c0313fc25784b7045210bc18c850117be30f407342a18542114a43ac20110e90b9600382e480cf1424033400d800a0032322c4cb0c890bae1c582ea850f150c1438302990703fc6414dff87122f4237ac4b30de937f623b832104ce0c026fdcd77197311ec65c4d01841a340268dc47b03e2346c6b34c4187ba335c620842a9bf3050c0924df786de0c426facc9b015137ce1658df186420c02603c091180d37be24285929bdb11ec6174a4387a22e8405e4a3f8906121451f4a41948212045214deb88ee0b5c13283049bd3251404986ba8a43120c29086229bcf11b4233818d0929164e2c9849a9bcb00e41384de382c6049208fc1d103a6063c08f4de188e632e2453c471114d377e0cf859e9bbb29d46edc4bd19593766220843f1355375e1ef8a7508ee229c2fd803302e2016a6eac267081d374e1238bd89ba3149c5ba445d890611726e7c30905c500c607b803101e9358e01b803301f11236218842f08fe10cc2464d4d876e2bca674c47319d113ee00f816502d6063416744e187da29d21b8c37109c213ea51ac3dd089228d265ec20701e932ee0ff817e960b2c140f946c3874e1b0a514c321060d284650883b11451329625984c103a131ee23d832298eb13fc5f38a96842f10d41ea82168c87010c3214c4b88f210325ebc47f066108be23881630b422a0a066cd2f1846054411780cc977b09441658b98953f025463648c391860e944664a9b88ea05742364a7585b62a124c4c47b1311261e17a8d4c81c70204071493d840a08c247ac229092a0c5423640558096080402a887491e70b543e8c473176d190e089864288430d7c1b2893c851b0c8c1468326855312043e8411f823e0522145c2a9084231d414548a787be103233bc3750781059e0b68ccb02cd02960528bd704f519360d2808703961932214c4250851193666583bd03f509fe29f856704fd191e0e484c30486022419c4643848631ea177c2ef1ac51906454820d11e91886453820d11e5181e0ff86068b9b173432380930c4118f654f8a75153618e4534463b898e311231cc34b1b6d18be01d8272813300e404c4629898a18a43c9835b0f7918a6262835706be1e6a313c7950f8a0d6c3d1461f869236da30dc35b130d13d61b784f48c0f07e407f81f28be7049c52e45c5873e0e8c32f45b190060e9c33b458f805e01220ecc1d9194a17142d883750b1e340c30a45e5892618aa2e2c63d0bc916c6028804b002a0014027804d0b8a024404c8da10be632c41d580f70726143c1008207097a11b42d8861b06c6181a30dc04d00a20e4c25e84b303b2139c0328063003210cc6c68bd9092610ac222862e8b630144027846d03b216c430d861f0c4e0d6c314461f985a15445cd864306b60e9431d461b8c3e18722d8c6250c3607642d88639074a1902312c627074a189230dc61d074a186a321c647190e193231ec44503b1187e1ad861e8b8b012c02680f30b8a0e9c2f6458f8b1e076231cc6250b6218ea30ac63d0c860e6c31c460783b210fc30a45dd88ea125a248c47b17790f2625a84bf0855076630385e1086607641e485dd197a12421e4c06100c610cc0ec804f009a312c65d83c89b9b131c23c8b5e86c711dc1b18267162d372e027804d034207e2306c06500c60144027860c9b9301946e3c061077d312e027804d070115b6027804d03fe07da1c0c1fd03ed0a06140856d0701304e23b8c4a8357007c00e81aa8b0f11dc203449f8c4618b42c3849f1825371600e833501c30e4c070838c8d6f1aec58086b69763110c5d846a78d4e370e1ce83990d491a9e35383a7121d0b4e16983b507192b6e0ff8adb0305370602780510a5d36fe12d86229b7b0c542dc4dbb8a261444027804b0306171a2a9c0930ca90fe62c0855309420fe203bc077014136e6268891d1a5936de19f878e9b6b08c40ef4db3898e13142294db1898e00b409b81150266144c288802903050bce06c8d2684fb0bcc13e4daf8a1636b608383cc8c9710fc4bc45cf8122144c2628ca90b9e192a6d5c43f0f4536a627181d49b4f0f942344da582b207e26d1c47908112b8e16d8ae298bf040462f4da18a2a03da6cfc01f002e00440048201133933ae1d78cea9763299c1b38bb09a5f08340cf81e698ff140c6978bdc97cf0c6c61e440f88ee103a2ffc2f30bfd260e24284d317cd257628980f491ef12cc4c148ab92ba23dc10688aa8f83044c0e58c7e8c6b06340b646198c32189a319c6330f8a10d43e54633887e10e43e0462f8c5e18cc6838634813f01ec04f4d9d840a03da6cdc0ff03de039209cc4030271365e273845284fb0c24191423b847609f26cac06f0645358e1848d6283d3067c0f440e18202)) (q (ReplayFast.packedGroup 6 0xaa61f286008517066c21f8ad90c5a0d0c2f542818332381213dc20700b211ec0c3425f840e11e4688424f874a179a11dc3a70b8508de1ea841883cb120424d41db99d212f462741c38982037c0b18bdc838300e46a7417b82ba314c0fb84bf0342041c2b2810a82970f8c089840882933384413835b103904ee4d08c651475047644288871115033e55780cb819610fc29b40cb8a561de2051c13b01cd022e138826f08ee33ca012c02d004a012203dc36106ce1e3a03bc1c9028e191a012c0cb005a044c60880cb0516022c03d82bb004a02cc08e8077051e294c0da8b63069a028c29f8b4d0ace052a052c38506262e5a04ec64d0ab901ee065802d0226304408e80250166294c045809b01960a2c08981490dea01c40368063036a2c3c64582bb00ee0a3c016809d014a0f2c1e0837507122cdc03d86f70a7214fc2a08567019e05ec0a58b4c82f72d5c0f28b7882970d2c5308b40814b0efc5b5409d8166026c69c81b5051e00fc127802100ea02040bd83bf013a2e140528b8a81970094059808b013601dc08980cb14a62c3c0e1411d816a0096045809b00ee044c0e08a53161e009421380b9038502860ff81f2804b009411d8113038227cc645802d026e0cc40ed402584be044c0e089f314a600b409b83ef036a022c03b828f01420aec1458b890696028c5c082370a7214b40128b268143097c08981c113e6322c529802d029204dc19883ef00e2018c0da8b0f0116026c03b828f0c7600fc0e1811d1b2212f425b8c33029601d40478b4b0696028429c853f0a5a159c13d8b45046e0d1c0128b2316520e24685425f8476044c0e089f3191600b409b833103b62d4211dc1130382294c587814e841f133c46d41e18f1a0e943ce41c1822600b460880ca813b02741a58349170902765c1834d171d022e03b81130116070404e8113005a00fc5298149014e04dc0318c331b21070604581c114a6044c4f98b0f00ee00b409b8a830386075c59681db8ec2073624282a8838734e46c841c18196022e0e18113011605240e083c300e201b41df41c1822600b404581c119c6070c21382bb022627cc5878c8b14a6053c598844f0662108451f894d12c20ec459a41c18386044c045814900e201b403189f31916294c2138433005a18ec01f81cd0392070405381371866113419881470782076c322842109d216945cd8bf1041e0784195832f127d083e4a7894b128e121467541e186a2357c1d641db878628fc4a1894d12a60d5c5ca41c38226022c0a4807100da018c52982bb005a18ec01f813707fa070c0e681c90382051c1e08a930eb9070e15d8b2a804b0d04012825e811700b404541478a02130c06fc337066a0082065c07702260276016813707ba3642045c1131821021e23d8a2880ef044c15a8077010e2e844f98b4e810f044c01f82b500ee076466885a104ce07845da80950566021c0458c1f017d022e089803f056a01dc0ec8cd10b42051c016826304ce07845da80950116070c0758ba1053a076c098817100ea051420280df036a1044147809d0a7214fc2a08567019608ec5a340cb96762dec0658b5883c30ba40168113007e2e8415a807703b2051c14e81db19a2098c2d08a2502620514202826701be109431d81830afa387421481c300ea051420881d90226083c0b38635183e28ac0f08b6316ce2dac1408b38841f138c0ec8cc700e6083c49743158c9e1b42174ccd102262e84159802d0262099c287820707a21b5213fc35b06ca1e820e1c0870385076e089862b026d051e0898e17053a044c15a803f028e064403b81d907fe16842158087056a076c059827e83b70ad40458932810f0ad403b81d905660a74089802d007e1f04056808703b60ba408d814714a608ac0c883c903f60c54622417b82f62a4a18ac3310eca1cb43ab87630eb21d9c1ad8a1b09062dfa174c137014e16820edc59103b6294a0e1cba11655022e089803f00ee076401681370b42022c04683ff010e0acc5d0863b038509fe08980771742051c0c8849916dd070e0898a8d017e130c0e1814703222d3a043c07703b2044c016803f010d01de5d0807704fe2cca043c0871c3109fe5d080ad16d9037e70f8315123d01de70d82b3053a2e84147807714a62d242088b2517220d2c13f8bee80ef386c159829d17420a3c016863b022600fc0da8b2517222e1c561834b00ee04dc29f8263080a099c2b3827b171a014411f891101be0ba4315833115ca052270fc051062a0b8c48884289c3b098c02685a1011a2b9a70dcba101662db2042c08518ee04da70cc5a1026d385e01681369c2b0d2c0524cd1805a3112662c3df10a7214c6f34c7598ea039a369c6d301321032582ca9b062a042a0a8c033026d043e087815095bb11d41f6815b08d1193658281fa8853010c0108149028e0cdc63b42e9862a27cc66283370851037e028811b1916138c5128cd115ee0ba432680df066e023a448c04f15b9221e44883b3110d2fde5fb84e89c2707f40f94e1187520e9435f488991120d6c4414b9389322e4a707c21f1ace3182237c06505be0e441c98a2b097a11ba39fc3b507211cde39b873f1c1b0d943994a418a1a0f4251fca3f1481382e18181b706011f4616d87d09c13374c2184e0782b60fb4092485b8eea099c22840c990b61a14064884c92a7254c4b04e0589a2) (q (ReplayFast.packedGroup 6 0x29cc2e182d91c26177c1c0452b83fa363c23f8c1c8777169c2c085f3077512560ae81fd095a12a40f98b050216084c24a43c98ef6191c2d385810ee6027c1c1852b079225dc29c899b073e25f21e4c09f07061dec3b9852b079225dc0ae8185024e18442fe452b83fa149c67c8777193207f423a815d1ba212b425481f308332c142e143c98bba0f221f8c5c30ba90f260ae8d8f0912122c2e1807301a20e021e0c20b01990e0e1e083830d7a0f2421f86c287931e9c2d38bf50d5e21546be8922870724a421f892907920f04268809f0f4e10642d3857b124e1fdc1f8820b1aaa0e0c49644218b5a14c464843838402057419781f70596031c1c189248833036410084d10f4e169c2c587f707e2082c17881f7059605340ae8bd312590fc63d385a5173608845808c6308fe24ac6c7892c87930f0404f864d0c8e169c5fa898110e232ac1d28399101a02444b88a55132d0f061e08693074e22ca1e0c8b7079222cc3ef88410c220e94093827b11610de630d8978859b0b8423341e7840e067e02c80f6819b149c49e409f813e240c45c89ab041a135c4d1897f019a26542e085630b7503361cc897e813f1064066809f130222cc35f864b10c608342af80ed1861027e06684190c7614ac360819f041a079c2df843915f60f040498cab06b6153c2a8855b1812027a11ac09315b1079e06681e700ee15aa0f3c0cd084104ee2938234819b1064075813b130225e4459864b10c608343d3855f0c2230c46538b110b4e0de4094807909061584066413b883204ec39781e7087e0b321e0c20d033e132c27685350b4e16942b0855b07e2027e04f81b8859b1a840cf82cd06b6132c19f8ad910c90b3610684cb0c160e942db85a70b4a0eac2b0855b184634bc063814d071e0ca46ef83d507ae0b342a581b8859b21846ee872483cf04ec21f84190d421cbc0cf84cb03ce0e6419f8ad910cd04ee20c86a1116e08342cb899f059a1b1430d895508fe120c1d283c102751b1645b886b041a30c42af89290122031c10280f48d4322ec326887109a2067c56c8091074a20346368970883323ec44b884f120a106426b8199074e2b643f683a50d42024463688f88b83170428e8b0118c60e9423f89a713521f444b745bb841a135c6118d2f018e05341d2896f1bba262c4d4832b18c60f5c6ef85ba80ef0e9c03b456b8ad61af4265860b0b4e16942b08b9b0d8a22cc1068d2f1a02318c0a6897b12fa38441f28a7512c51b16360820d180211fc30585a51736132c6808c63074e1b2436587d106911b0e29589788d830e9c34946bd930218ee1d386ce8ad723ec1d386a087830f94674896a83d3120c2b541e78c760f040f3820d0d7a26020f3c4d109d2169c2b081e903ce26044ba837915dd079e0cf84d109d2169c2b081e7029a16945cd86bd194e11fc1d883990b2e318c4c8899307ca320235ec399132d0dd61ba8b108c9b37644d2464789d61e9c26888ba8c7722cc1cc88b480ef01dc35f46378912122c039443d887a2eda0b5c12102d503f607e81d48c1318241d483a312d1182636283a10d7918162ae8d9c8c0314dc6964185840e061220cc419120517f64378c2510d917e625e84c11c1101de366835b0d81000e00180768387000c0e145f5800622420a3c003028d037e00180de88df000c23745ef8006383a2f5c0031079179e00189108bc7000c64145df8006346a117c003045d123e001848e80ab000c02a45db80062b9a2ebc00318651756001899c8ba3000c43a423f800608fa2e1c003104916860018d8a8b23000c512457d8006359a2bcc0031ad5159e0018c128acb000c2d04541800628aa039c00300e514fe0018ba48043000c0104539993e14de093827a80d337b46f080688a5b0e641d289668a570e9c363443d8a8610c21a4c3a7069103960728390885336541e74425829a1762211c14d08d110861cc86c2883310fc4804411833618b41a18ad8830b11ec02c8184879310fc45c42cd8732263a13ac2cd04e90f0647d839911fd0ec61d889670732258a1d8c39b074a25d21a4c3a50d7905ee0ff817a865f05746a28a9a85e308046c487e483df0ba40f78cac85d311cc16d8a7508d60f94517428b989e2b8c25e828a856726341ad898085530c6c1df428b85b629d46cd8390842f096c10b427392fe10f44d1424f8006108a11dc86506b6218a108c47316e901160a68bd6808711d428b404180062b84626815901bd00fe23b83068027050c41d40038006177c0ee8a46801f06640488ad88007000c66c800f0642093a008c3ab1985000e2ea800f008a00fc00980030022174402082c30bd60ba409b827304f608ea020c00f0c0a0a3c2198041065e0d22020c2b30c0a175c2fc84330086010422784e3042236a425f860900860114218847f1aa5084627182110bb60114021820b0c12132c5d1828b05510ace302800f008a00fc15982c105e2099c127c24f0bd50bc61d88003002204dc2e8827b05e10ec626883b10b4e2fd42e18d7d0bd50ec6022803f09d613b42198d0e875b149c102823486eb0eac1b842118bbe010c02081a1042207521a8c2010c6d0d262fe84490bc50d1e07a8c8901e50ace159800e865f133427585a70aea17ac2fa832f008a00fc1b685ef065615e41a28251074a0b0419085e6865f0d6c2f742e984ce093a159c36d19b1) (ReplayFast.packedGroup 6 0xd26192843319e611dc222834900060e94296896d12e222c424184cb0332255465a820d0122336c47c43c991960e6c45e43878e3a34743994385874e0e7c332435d95be14721a9c3610f1d0d3e1d3869a864b139c06542f186c20d9c4f14249843e05045ae41d1874a0e6c40d414b84ca161a078cc8b02fd030e2b1879307421df2058c08903a102ae0eb81ce806f00cc01b80fa814b0f7466b823d1ab102162938bb880070294042809b00060d4c219836d01e2030c25883e107be0ffc05585b3004a02c42a740c3810a0d4c0a584770185052e042809b06a610cc2038267018503c6042809b06a610cc6ea80c388721e5c060c3a50f0d02ae21c879706b61e92052c0850136000c1a981d9086612fc0d181a50bce159423c840b1b222ffc1b685b2810b14e41a9808508f22ffc23883251a060f740ec8433014a164409880ab05e102961a983251a060294055c1d70e61029629c803706a6021420283250186000c1b680c4810b076419283530bee098c29c803b0b2210cc1ee8003014a33942f5836d09c6170401d8a2d010a13fc282857314ad029629c83250182000c0ec83530bee098c01d85911a060f7427184c708662f34098814b0026182466b847f1c0209dc14c824906520ce454983ab070e02940788a7d187a048c6d480ab01e61c141ad83a70cc103c6078834f0f550306001836d03b20d4c2fb8263007616441ee843306ba339406085ea86bb07642fb82630076164468183dd09c6131c21981310296004c30482f119ae380453e829904920b8c1c28a92864f1404659432586a60d7429c835307ba138c26381d90866101c01d8327064a17c45f2826f047a335c0df81bd01ce190a192c43306a614e41928ce5064e0f74203803b03b209942c880210a9610cc1a98ce5079231b422285b08793021405980b714b50c962198324864f14e41a9843307ba101c1928ce5064e00ec1a981d904ca164401083c906aa03021e4c1d900760d4c132859109c6008405383c9004a0f7400184c7086616fc05d82650076138c04284ff0a0a18ec2f2831d079d14e61a9843309c6000c29c836d0c55192e1ad83a50efd191e323877d0752197a323c3a7074a1972315ccf30a1a27143ba83d10ae70f3414c8c408a97111429542f189c6050c00982f10326073a29cc353086633cc1aec477064f1114185c76b074a1da2164c4450ea5000e001827e8163082c05842c388721e5a058c0b112aa120c21c87c884ff10e43dc839f0f2d02c621c87cc813711142b9400386a6000c0e981d9016209a413185911a060f7427184c70866026c14e82c319ad074e13f853881370d4c0018d030136075c2b1875681370d4c1ee843309c60b24216809b091602c4001826903b2098c2c884c719ae3804124828503a62a1c47b409b86a60c2c00180b104d20764131859105920c9c263843309c6335c1ee842d1c0209241428d03187a152c0e780df03ae04b404d89d4864f131c21984e319ae0f742168e0104920a140ec877511e230f466781470a950b260ec8353000602c413482630b22340c1ee84e3098e0b0e0a18147135d02c600183530162030e21983dd08162a0c27181d9008e009466b842d050a0a0c61e85910a9d02c61a9843307ba2a0c18580031a06138c16482c3050a347c061842d0b6a30f41df80b109820e344d740c3800610cc1a983dd0816101c23c85151a06050c0988c1b006618aa001c4e706e60d74193835308660f746d1812f08f2101c67284e3098e07643238265047a335c0128a5b1522000c0de80c28c8f139c1b9835d06a610cc1ee832708f2101c6d1812f19ca138c26381d91ab200841378591004a051c2df8a5b03ae176c2948bbf0dc118ee18b8c40864f0c9c1a98477088a25da2f2c3dd09c635645ec81450bc918261ee84e30296004c18c8cd6864f0d4c2198cf3064b0f74203803b09c604c45ff860886170d4c219830b064a10cc1858326864b340c192462b81f61b52185c30b061e18aa30dc79d0c170e9c3374609829635622fec1d90866101c16480470bad177e04a8a2c8bbb133c4f4409b899631242d28bf101361fea2e0c29d004a335a1afc9fd06be27a2060c0a709c6074c01280c1149e02122dfc0a703a6009452d85bb810603022d8c65b074e1daa02ec05d030515ee4f18399141d15ae01282c4872b037c1ca40bf875226ca015c0bf018600ac0244563873e0e943c1455f806a03ea2a7cac5039d152e27180b1058e296c14184e303aa092405383388a731e3c1af87928a6b086410d807282a305fc0a881828a571db41ad876a892b0e6c36f4353887e0d4a1e0c53f07a10d4e1e0809e8137138c19484bd098233dc0ea827701360d4a249c3a707321bb21e4c1a514fd0f063af83830777075c1d6438387061eda1d8c14319ed0e0e1cf879485e3138c2168cf7050a124a04fc795074e199a008c0cb07761dec32385ad0a620044648880a80231dec1dd8383013e16c41e083b105b62b8c00882f0876325dc1d883748783200c1cc8806876307f41d880d918320eb21a4c3491c22258a1bac3c106e90eee1e4877b0c8e16b42988773013e0e0c0fe83bb092a11ec0f486cb074e25f224acc9112da0ea436543bb88ea0eec2958535092a1b246e883a3133114ae23a85030c12149c5af852b092914d60ae847503fa363c2ee84890916))))) (q (q (q (ReplayFast.packedGroup 6 0x114c33f469385b214ba346c9730f2519fe0658a5e852f19fc1384295962a2c4c14b8b0685270a4c14a8ad68d1323d4234441d8a8610745754165831a0592343c46908d6014412746318c62289c5048359135119fe11e8b0c848f091c5ea8dd28cbb064c60a462b861a0f322b3cb931721124e5f38a490795123e0388aaa88431b9c1ce89f4882319ec1d4880e880b036410087e50062037a1e4c3c90d120e6434343c9874e0e7443d43838d1a0e9c44143638cc60e6432f434f892627b41ce86e2865f068416b859084f331e424785da804f133c13c400f801e22b4007865d004e003c01f832f069e003c3ee434f80b231b410380f70122025404b8c8f0bae083c27585a70b4a2fd45cd834f07320d8c42388d5185a036444e436386b60cac29982511896049c66a8714869f211446488d3185a321c44d83b301b2232a197c03f001e083c205842109d5009e013800f11510b2642483c8804f003c37d82c9001e00fc1978027099e23241d38698804f003c01f834f05920cbc23d83d709d618b45d985a70b4a09440138bf50b161ccc1d3834304b2094c19d8683185a1a4c0ce8df302190cbe10786b083d311ec0f442c9801e00fc1b1867f0b4e160431182c90e660e9419e832f117d0d8e1eb82c9040e1ccc1d28399108622fc46084cf065613ac20885a70b5a22642cf80d9032e2f7407b840b02ee07a21a7c00f080a0e0c2b38349069e081c02c83631bd618ac097812d19be0082315c27b069d0e0e1c1800f0acf18ac3f04383880a003c01f84e70e6e13bc2d3858b0b020d3c1c183d71856159c3114405801e101233fc4eb099e1f8a2fec8010bf9182633f8093103d02a630483a50d79003e05487ff001e02a435c84d10e4a066401f8c2115b11afe48980d913e11af61cf89d0801f02a4268803f0d7a003c63646bd815224e41d289408d67049c6dc46b189d6169c2c585810d5f0f5c3168567193d08d60cc8234807b011c01e46a190460d6c416469b94060d6c510410d821a2f4a11dc23b06ce0d8443c469791f60d84486465b89ce114228dc88306f30e9443b42f18052061a160c2f106f102a6054803f09a213ac2d38bf50cb21c5c6be8756846708cc16040f38712040460640a9807e196c3ab84d10152117c27485a701e61a5c28d87671436314228dccdb0a351a5e2b08cbd18da031c1d2892f1276336c61188ea81e7134407984e88153134427380a909d603ce04885a717ea32ac38b40a986da329463980f501e6143c6c683cd020a322400380a8881f11dc678840e8d2b08346284667874a24d2007c00f0e4909d612d82748ccb11dc1328af88cbb1ccc32ac3a70ca9196e3ae839f0ead193e32983a70e391936673823f1311192e34283a710b118ee42b83a510b118ae1cf87e68c1326dc1d089f88bfb26dc1cd89f08acf049c12885be865f0cac267803f09de169c19783a511890cbe1eb83a50446167c421819b113101066588040829701f42b3401387d2004a00ec1ff065d006e00e801a80fb0f840a5400180fa000227ac52309e908be027822e8be311c453e45d59ad217522dfc1850fb62e6201cc4770811002e00580570072346221ccb090c290cee1eb862d0676128a159c2b306c20d9c4f443878dba0e744ef4383919e0e7c46f43499a820e7c46e42c3919e0e9c34e42498fc20e9c33840c19a5202046ce40778a0e130c0418ba6807f000c21c803f0e76000c01f80770182340c27c40c1807e10fc0018738807f00fc21f879501820d6c01f8daa818300fc21f83830b7e00fc21f807706da000c273879518d60e641d28bfd0f5e1e140488cdb0b46077c124403f80ee00fc0608d03018509fe447839f10fd030613f803f80ee00fc68185bf08660db4060882f058615445cd864b0f321e7464383ab06e21cc2161c19907ba06bc6968091024e27146798da30691030600185bf00ee0db4219803f1a060f740608127138a33cc6d1834901222ff441740c19a3a1c6c1c3403f8b7e10e403b82c301820db4219832104ce375423b803f00b22f342fe45eb86da17122f2c159024916fe2df82c308722fca2dfc0770b7e340c32345c58a4e0f422dfc43f013d168e2938d8c8a9738342a588cc8ae70d6c51145638e420d946994315862a0ea41ce8780892b125437283a50db112561d383a9136d0c5632784950629153e06a80208a970d6c46b435f86be0d9450e439581ba0e5229cc0dd0a720e442608c5e8a7303741c94385938e26cc1cd89ec817f0e1405f452d942e27da295ca11075e286205fc0bf0dc503260648cc88817231c1d288d2880b230c1d0839f11790fc61f886e7074a1b6a1f8c3a7075226ea1d1c6b3074e0e94358434f869e23341d18696870b0e9c1d286d6864b07f41f842c9859222f41d4869685930e9c1d2869481370e142e2879280ef01dc04d405d80ba05fa008c4e7002101de19283dd00ee10cc38c84451b46049c001872f0a56347203bc077088a1daa03bc07705910d2628a8a410b4603ea03bc349064a0f74219807706ce0d6c1aa83a51012149c1e88965098e11dc2c383ff85f6019c042407786920d9c273807686930d2419283dd098e10cc222840b0a5a0ffc202839910ce1404042839f10d10ffe2c383fe8a5b049c0018d1d0e5d102e00181270e3234743604349864a10cc6798477088a0d241ffc3a510c1) (ReplayFast.packedGroup 6 0x81c193402f814e006c29f84791c060f7462589b117ca325c02280c5098200bc6a68207059a061a017c4e309822f9435c809901c200d4017817d08c610f40de81c90175031600d84ff07ba14fc62584791c06011427184c7152200d40c380bd840e191a053c01b07ba14fc62584791c06011427184c70a0606840ff8a91006a061a01ec39b1359009e0e886dc8037191c0548027040e139c00d852905c1009e409801b8c8e04841038479004e18140228c8f07b600f40538605008a191c0138121040e323c1aa86a504d202f42eb801b0bbe0abc1e583ab018902f63238121040e323c0138263008a09a42c880a70d4a11e41aa80bd06f20eac2ef80f10aca04940a980c5076a0edc0394121815218140538355004e191c02286a50c8a13ac2d685a50a622e6c09083ab07960f3428681c5081a12f41f08d23071a0da436f849b0a322c020e2c3cb04d202f415785df0871048632284eb0b4a2e6c0908945074a205a090c83119ba321c2b98256818b0da468286de817b0f2c1e682ad1919029e01386050c8e011410c853f08f2081c05e8c97007b03c462583e3096212fc1038479007a175c05385f8807b014c04b803c817b009c13486470a7e081c3028229008a323c1b680bd1b46175c2ef82af0acd02f602280a90c8e181401382190a7e09a41318207191e16441b6825108f21a9426383fb056a0ab42ef8a5b079615941d580f1024a1d5c2998091197a02f406284a7038a048221cc4bd0872175a29fc0a90c6914ce29986f68433009c302864701520114352800d04320f6e100808f07b6312c2eb80970bf90f6e23c81a104d215942eb80f10bc9023e10081a101aa02540538ba9011d0866006820103420f6c1a880d90416086c10c8bdd0a7e336c048836d079629041d58c59188e094437b8944804f009c23c84e71a2a191c2738027040e11e42af84511a75009e05486050ff20e9440b8815090a24c449c80271241157e04b855e8bfb080465e80fb01aa014c2eb43db86d213bc2d28b9b0b4e162c36f83db0bf918ae31583d08c0b02a432388a7008a37043ba86350dea181432d46358eae0e94381460585620ad42ef85648c070cac61345f983aa2f1c0bf45799bd2217a1dec14303a90b8619389ae8153011432383bb05c21a940e980a8823f12f425b811e86f3103415a840884df1c6c392424181061b4a11ec4e3136209bc120823d1a422bdc31a843082d7068c6fc416989c60ef40b488a502d601c42fc40a9829e082c0548c5113a9030606086048277075c09d42e1818611c427f84c7010a191a0e1c2b10d9d048e3f48cf90fd5011627c80c3098e01141aa812308f2070c0078b5f06e2171425b830d1896368c15683228387048c23c84c70c8e139c27f84dd16be087c453877503be1d9c50d891b15f9048e02286a5024613444398aff067e1922091c0450c8e1a94091800f0a4e081426884eb0b4e2fd40e18705067e32aa091c6a509a2140432384c708e2021427585a717ea1c5c6558045067e1c12022c4c7024611e4022800f16be12dc6258da312362932091c647008a003c29382050d4a134427485a70ac22fd409182e119560de404883691ae203d21bcc2050b4e2fd4655809106d203d467c8801136e0e6c35f42e1840a1c9433c8cf91ac1048e35284d109d20114323800f040a149c09186030b4e070c2b08bf51956024407a80c718ba308c170870483871c9438d8cf906f101162388647098e13fc042892f08e2191c26386a509a213a42d38dc1114e070c2b08c5d008a0782170c3a50f19011665380451a5d070e27f80850402036417081c10af2070c6a685ee8c07081406c86031b411b7636e880e8e3733e4441467999f22232091c4c7010a12dc206812300cd0d4e1a9876a846b134411a441188220e9c33c40e588922712037c2db19d22a6c6f3831b00de039235ccbe5136209bc06f86b88e33040403946fb85b633a46f3830f1c1514ce41882570a660e941958d07137d1bde29983a50656270a37ac15b12a10b360298637059903f607e8cca8d83149c36046a588661dd401f43a987521a92377c4ff0ddd090e23b82428ddf11c41ef82428cf7175c0a34545980a151408746798cf60e9433c42d585aa01ca376c265081d1ba63a483990e9519263be839b0f211076224841c865b0cb432446e790b6229a1b1c3630dc70e741d3879086af074c3de87a906ae1e6a370c5a10605090e121840c84e70954139424384862bc227dc24f09f60082166c687009e093c16680208dbf26d41cc83a513911b4618d8de6884310841d386d08cfb19f41d3839d103508ce11983008cfb19ec1cc867c8c4318844ac46dd8732204236dc26500411b5e1d5847f03b5098602c8261010d1b461cc86ee83e707cc11280ff83e603fc5ee46cf855a0f42366c399074e1ba203fca3100fd1b2e44f820d11d51b2665880df071d1b1e130847305b237c2170c0d9066a0b841c9456b80e2345a12bc257090633d227dc4fb0ad51b164a788a3041a23ba12bcc691415095612b825514011b0e4ab89448d7b1af4504416588e62a140b2846684ab095412c89d684af095c12c89b88b5713fc2d546c18a02145a234c41f08d11af612d89d88d730b8407046b189a637ba2b5c2d915090a0e14182430ad610ba34ccdcf17860afa14bc297052915a624185688cff)) (q (ReplayFast.packedGroup 6 0x32416c86c7060600442298029052d03260008055001e02d40c583d10c1e0f2c28780bd0192139c1f781df087e2dc422783e503a6058c08741d3843e2d7436183990eb5062e02a80b506da0fbc2738453087e077c59f411d82b60612087c1b900d6047206bc47308ce17d454240d581aa2f72064c47305b60ed41db807310a612f412780d7195902de3688466816b10fc00080b5016e043c06484ea816f000405a805909ce01540ef800f07de02dc5b8818b05b617ec4c482ab06e502de02c8453016e2c620c5c001016a0d2443e85371a3902d60e980b518e1043e268854a8193169c5fa85630c02152a05ac0550002003c08780b50192255c1cf8620821f080409184bd021d05d621882a50859015621f805482c70354419410985f20ffa02ac00103de0154077c3ef01a731b42ec827b022a2f1205bc2b1056e339a05acd7f106d015605a8055106a05242778cfb09061c4a02ac0b703de02d400080d3097a0154091820b0e261c2c58883af0e11034e0f7847301a6125c30640d3800208140f780b5016e043c069814901dd034e102821501a2034c6ba83b9021103be0f780b5016e05d4077411d859e32040b1802081df02d427785a5000208140f780b7021e03bc23f871310621a3439a852b023a0cb414541758c6e03ba069c215045502de2e380b503de000410280b707da02f427d809501ea035c63840bd812e360205bc0b70b8e07bc05a800118e233a423f8489017a0eac4188712816f02d40a480b511ca13ac2d3856103de11cc63882db19d229d46f3831b029a0c3c1c88be9018e094405b8be301a5015610284bf13ce0fb41f580550ba22eac1f683eb097e11cc709805508ca0c12091c2db0fc903be2398c8108ce03bc16a410f85b633a457185390551034e3fa85850fe102f623982db19d202f431b8de6817b0b6c0698390816f05d413f40b58002149c0f784e707de02f402c847b1b3a02d408080b715b6327205bc0591b3a040423d8c9907121764066818b0dc102d663685270dd60dc419080b508a619fc24880b7155d02f60f7800107de02f41aa85c5064200441b38375104502f60008527040a02f427785a717ea15840878223049206ec091820d0e25043e00081ef09ce149c10285ab07de168c2298a94817b000429381ef040a0fbc42580bd0e4a09bc5d8810e817b212c27485ad0a62000429381ef08e607cc5dd83ab044e033410580bc844f149c2398bed044e0332124c7f31aaa1fd205ecb11017a08f64688882844f041c113818b032632020f9c0010a4e07bc2398bed040a1bac190831d093611fc0668c8108ce178c13e80f683df00d409381ef03e6083c5d941f3893a128455141ef806a049c42584eb17660f5c39285ad0a620fbc0948001040a0fbc24d847f15ba00dc09b41bd803e32fa0ddcc2d180e35e20dcc23d0ba104ae0808428825304cc01a410f8b460042064cc010dae16da000c43f037a0004064864b09a206f427585a717ea003c6dc812714ba19d46be87f8819306f400081ef001e09242f98610800306f4007864701920ad415684d109d6169c5fa8d7d0b4a156c1408db9025204ac47689450ac206642688455041a07cc69781b903760f4c087859f00021532156c1bd0c8e003c6e284d109d616945cd86bb0d3e0ab435b42b5819206f445788950d2230c404988a0819306f4323884b09d6169c2b082b5001e217c4268cc9019207cc0638dda856b06f441f42ad87ca07ca064c0c910bd0a2e1ea84da847b058c2ea4235899613443f541bd887e06f20f7c683074e21120dec1bd03dd07a63cc83a70cd506f60f481bc83df0e0c0f4c7a703de08d410185ad03d2191a0f7c1ef047a0e9c3cc423d83de19aa11ac65103de0e9c6aa881e803b0b6c54d801d097a02f209fc419027d07be04d864709fe11cc0f78b5f0952149c1018baf04320d8a0f7c64703de0f9411a823d074e09240f987ee847b191c33881f30ce508d62398dd1095619f410ccce9189e11fc4e741f38f4e169c2b08ca71a5e11fc0a68c8083df1e9c2d386470ac22fd40f78651074e09240f98cab01da308c3f741f390fe165c42841ef88e6374425486fb0cf907ae0ae8d8f091607ca0f0c1a703890436165810c83a30f942ed41c986b61e720e2c3ed1bc501c6238807082d70fa40b5419b8a0a14041dc83d109fe0c8417380e7063e303a030c0610729054e15a85c0817b07bc145407180e23312054c1a30bcd01160cc819b0e5500d605e843f003600d405e8045015200fc0018a5d0f6e1d3439c82e50f4502a605e803f000600d4054843f02a502f605e81e0837b1d0433782350f3902f60618527006a080c05e81c5074a06f20e2ccf90f3102f601a80bd0c8d06f63d385ad0a6232443c44153803602fa090cbcf1b4103c662f83be817b0eec054c37708ea080c1d680cd14ba05fc0c58bcf044e30646d74045887e1f1a01ac703074a1c12017c7d7074a1f5200dc01b07ba14fc62584791c060114263802f017a061c01a823d02fd00be00d853f08f2380c054845f005d029e34b835b11f900be35280450152006c29f80a709de00bc07881970b4e2fd40908951029a054c0638873035e024465e415389de169c2b081eb0dd10486017831481e311e470183dd18962f9427184c70ddd031648383a70d4500be29f80a909ce00bc29486d50133) (q (ReplayFast.packedGroup 6 0xd6c4f84225807e089419e8399142a18b2112c2250c9100f601e89de844b0f5c196803f075e0ec426784eb044a2ecc2d38251024e162c2df43b1833e27a21d7c78f007e133c27585a517361a84167881a870f1b341c3437993e20e74372432d81920ebc1ad879d075e0ec41ad8379007e27fc24a8d03065a28121d8c3af06b600043cc831d0b5a14c401f8c90875f19841d3878e875b10fc3e543a1835e1c921cfc725007e327a1cac03f04ae20c4503407d80fa06f200cc20700310476040811c8713000c275413f8aaa16a4696813f09d50de622a8375807e35521b2c20d13f508b606b822c852f0a5c7014353887e126a08fc4b1023d0c461f483b0861712244794243898e090a141c3e7050501de28a807684ff131c33d42198326124a08fc4a9023d01fe291802b89fa0dbc64d8311079a01fc15d8bc90056001c576406983ba0eb202fc09b0ef601a43a285b10432326c1b7872f041a09fc02f82050ea5017e6fb8c67061a0dbc64d80f700be00a4688807f182e294213fc21918e600ac0ee875280d3086426285b104fe148c18582010a0601a429e877284330c2c04d82190e0202042d842198ef61de406587a70b5a14c43a985270e02080c6488baf0eee00643b584a9073208643b740d18a0a03421a4c20113ce153c6a4432d8f4e0c9e2d685311ab50c7600187a6861f326c04d42fd829a0b82124c2630bed04e61ef8a75022a092409c8c390bf50bee6ae805485f333e439242eb8b8614d400742e78d1e06ca172c6190b950b8e605840881fb068407e42e18a6a34f20cfc483033d0b661f2842285ab18dc6c7405f81ee00c402f428d89ce1b9c00d42659a7e006a109c1fd02aa084c0fb422d88ee140426380811aee021400781a11b320d42112c03f0c5907c6241848681f3081c02c80f90309077e1e1809a83a7176c66041d1890a120c3e4405f85fa31ec02f41ab94e229bc28b419f87ae074a07cc0f9029a344a0b6c0d902ba0b520a7c52d1465030e0018b10813735dc0ef809b018609ec04d8ca10102081c0de8ad3029e00dc010414f813604542ec414b885a10bc18c88f0827f049c352411d9bae0f7c53a815b159e09ac06f40d1896e2f2c23c80d1080e099c08e82fb0052296208ec0491489034623c80d1023a100c0b8830714c6291208ec509097612dc25784b908f20b3413382f1030e0bec52c40d18a12116428484790306020423c80d1023a296427f80291a0608a454b411d823a009452c411d8a0213fc201830117be12dc257847f086208b452c8029084e11346c68257147e16541b28abe81a3298c5264081898e081c02c8c6d033e020408e80d1197212441128b9f00da05b42ec40d18bb203442828c6d040e067c040811d009a0164263827b054a09946f58b99196e07c46848c7c81a309ec2ec8c6d040e067c040811d009a016415282651bd62e640688d090ab903466368207033e020402682a500fa13c402c8deb0bb2052c068813f0a5104760a783df17963704152811d0041053e13281d0829709ec0a5840319ce298c02c8479029e29142c6414f80b209ec64c8c6d040e067c04082a51bd604bc09682d90296100c5cc82eb19ce0c241fe84c7051a340c6368207033e02042ec82e10bc6053c27284c303e206aa146cb99040e067c636808119ce0c242ec828d05c3140c68485ae829732640a542d99b82052c1ef8bcb1b82081c636819f01020b640c288a702b61b6a16ccdc108060744152410b89ba042a16ac17b15c108d62638234859f13542418d50859b131c206850709850ade24b8636856b114c0674237899a08dc21b41ef83de1f62158c037026107ae27386ed003504fe26e815502b226142d0864c82170f7c5e584c703fe00740ae810b15361a4c2ea857d1b7a314c09f860703d61524021427189be09c2156c127006908760ff821c8117138c1ee807d0b0e09ac6ac8d73011500e601c801a8557130425983bc855307fc0ae8a80854b04bc0968020852f054c2fb429580aa003a149c04b00a20c0a144c29505120a4a037c47300de1bea091cc53097e2a6a06bc20105b6048c5718539097a035a038c52f00e218fa145c47718a90a1e293853c84ff1dc41cf876a84fb32dc171422b88e208aa138c44709ed09be0ac816a849f082c073414b80fa2a7c6728021025e052a058c0b10985092616d85f0846b13fc238808484570f7c34440e185b60382113c3e50ade11a2112c477186907ce37981f31125088e132826b0b2108562428a3c83e7024c50141ef9042024c34041df8b061eb20e9c521177a116a0e8c2d9173107161da8d250e7d06e602c898907960e2407b418b8a860a1c182416593ba096c5064163946e0e844ee410f85b617ec0b2800900b5034e6068e0a81930d4c1ad83670ed902f631b8c80808713fc0e8401989fe010a002c005003209c458b40b596120b4c039407b97ea15840dd401180020fbc06980b5017a0c841f780c900f6004205ec0b500aa003c06480bd0d8e201205ec00100aa003c05a80c906aa0f2c30783d10a1e02f41f7813302c610fc1aa83cb075608d427585a51736043a0b1c163037215f462f8021044a063c0e2410f80aa043c1ad88230d862fea087c6c516221eaa064c055031602d427383ef01920c84229843f13c903260c580b500020154007847309ce0fbc1e8850f017a) (ReplayFast.packedGroup 6 0xf7403a801500ee169c5fa8c29098e1a9c03b85a717ea30a4271858b035a06cc250819705ca051c0a18e0702d619040a68d7b0d59005e00a80770b4e2fd461481ad0366065c00b86a705ca11dc1ee840d04d6004c04580a7098e138c28081470986050c0b58169083a0b6c356848d17460eac1058391175a0aaa00bc01500ee169c5fa8c29002606cc04583dd0b5a14c40018403002e043c3208c910d59005e00a80770b4e2fd461486a68027005c1ee828300261124681801509c6012428181a118ee075c5ff8bcd0672013403e859b01b20e8a03ec4c70be208bc63f404d802a0f7414180131a0601240eb82010745012603b85a717ea049c0eb8c2911da0e944754017802a01dc2d38bf507ba0a0c0938c291a06005c6e58624802f112400184e308f20a5c52f83dd04920a0c09680750026340c26385db01be075c497401581360f74271800309ce005c105807d089208ec024801b080202a420e804d011206fc00a8226809b012404188728093005c105807d089208ec02483dd09c6000c026841d01132e8c394404980fa112400b81bf0092293c60181b88093005c0df847700fa112411d84e704160f74271800300920054113804d8e4a31443944049837e072c23b80750102013402480ba80fb005c1ee84e3007202240528477011601f404080d11ab201340e581bf004a02ea052c017011208ec1058003014a02a63928c510a3502961ee84c709c613fc2388a8305c602940e38a908113005c10583dd09c6000c6818013037e10b423f82210a3500be1b483f11952051a00bc017005e022400b88728113005c041c5011b9a18ea00bc0830df202041ee8075098e138c1c18089065e005c0a340898c3a0e9c2e4401780ee16945cd85ad0a62000c00b811d19221c92041cd03047611dc1ee84c709c601dc2d28b9b00060f24040808b047a020c392841d011220c4246847f044e2bac0d0820100c9022638f83b3073221e2041c599190d01de00187a711b20e2203ac12f1796006a026c4c70481004e22483dd00260134203850d04e2352c00187108027112427182b304c601340ec82690b22138c26383dd0892004c188814700060b22009c4e300ee054c5278263009a0764134859118ee11241ee84c7050a0a6c03a85650c86004c69881cf0206064c0394077809a076422483dd098e138c0728e03146a1dd413185070bb601dc14d829d00ea15940a1814b02d501de02681d901ca098c26383dd146a164422481890006340c2718311028e2732026c44907ba131c2718ab1009a022418880a9031203947018a351b46098c30b85650b22020c03b81ef163d02a61ee8449011202a467b408988922db422482a3160501d604485ba809b07ac026847f00ea33fa054c449016101d622483dd19ee0a0c012814516ca0c445588d03051e131c27181b506aa00f416282c708e2370413182690152074c2b2814700ea02246e78b2f1c2a2da2026c449009a2db20f5c3dd05061124271842d01630094581404d853e0a645b88a830079005616784531aba1c4420d81a1003611dc20780b1009a013c00a800d03f6163c36980d3839602ea058c4530e22006c207826b083607ac28181a109c636cc26181430042051c04680b10436006c1358477028a050c0d082d106923524287809b0b42034c1e742d1861614d2167c143004a04c40198ad0831309c428681888593340c4e642b386d6026a122c245049a10c20b9c029163504d60b981348517113c145845085070a2c00d412b861a1c62060c5271b3a04ac060427980b234a2133c15d07ca0b5420c84168467024407c405d82ba042c02e4225850e026a032c503098607d465b808d0671018e027805100c6019465141dd8ae2061a0e4c0210afa36920dcc049149d05f62e181f4805707740154121830e04840be402b8a4a00ac04d408f8a8208c201ec1c9011e026c273803d076218c201ec35501360cb401e808f06ea0acc1908d8d0a1e06e435041c9811e00f41aa809b065a0cf41b3835b0eda0c840e4847704ce37f468186650466310c549850f1bfe03d40598b60839307241ad803f0d36355450f41c986aa026c196808f06b60d9c3b68321007a00fc0e48c430a1e06e441441c9867e0cf440c849f1111023e01f808f039208941d2835b138220644de4225807e07243d385ad0a620796648879883930724112408f865a00f401f801b024e023c4448db908160794112835b099e24744e5422593d20e944e141e5840203640d080f717ba05c42cd408f8036049c196803d007e1e9c2d38bf506ea1c940d98c2901220cfc66d8912807b0d5404d832d007e089401e8a1505ee0ebc27585a70b5a2fd429882c9011e0c845208a9305a201640f2857b06b627b20f2c2671bfa0c4c5e88d0b1add023e17b83550c2a0e1400d8873098e049c61481ad0366065c19f890f03ca140c100808f0dbe00dc13c84e308920a0c19c42c9807e003c2d1838500360b243598872807b0ee41cc803f063a00f426784eb0b4a2e6c1678368863b0894064809b073200fc19085a31526003c1d58395063a1774275439587720e6404d85a70b4a162c5cd8395190e1a6a1cacdfd1a060b2c1ca82570bd10ee61cd83990136139c31889b70763168c4a04225865a026c27382250c620ebc1cc839b103e26dc23d805906420b4454943af9426)))) (q (q (ReplayFast.packedGroup 6 0xf3c1b940659496131c2628abd004b0af42294005949602ac00282bb15150016002808f149601d42888513016602e4056850b03562b2453d861f159900165258075014e131c05584a5011e02e428583cd004a001425484c508660194151842f011a02943e540658866292c03a80a7098e04cc05980250156001425484a5098a02ec319879b18d610bc18c829d013a0344636806501260d5c069409d811e144426380a7149604cc289802d17820774180809d1769023e5258075014e131c05980ad1926009425284ad0a820754047409d814e292c01680751782045428884a908da144c26380b301ea2b4c64984ad09560e342da807303260272068c0751496029c2888513098e04cc0168bc1016607745da80f50156009425284a9085e0a7425580b9037a347c176869915e60ada053c075149602e407680d11b6e00142e780910156292c289850b098a14443888629030e05fc1e88321079a06340538bb481a303440558a4b159203f615d8abc81a3001403a8513098a1444219810301a20234388817f0236075c3b240d1820603b4055800500ea292c06882af015a36dc048863d01fa2acc1a58a7681a3040c21980ab057e292c28580d0820703b4055800514960a8c14e8abd156a2a7407ec4c7098a0d041f98a0081db01d407680d2811b2a8456484a9094a131455c842f0119034e52580b901a503b60558a4b01da0aec05d808281db0d5400280751496131c289850b098a14440598a6903561f141f98a6b01a3364c04140ab9496144c28880d105e202aa068cdb1149502ae5258029149601d405980b9000a144c07d805f098a20840f78a6d06b220aa002c0ab063603440028dc681a302ac0688091011e01d40eb8a4b015a11fc1d580ed10620c6c25284ad0a8207540c88073020225742bc408f949601d405680b90a26142c2628ca51b76023a076c0ab00ea144c28584c503b2000c2a08db481cb01d452580b900522992071c3611b6d034603a8a4b098e144c28584c50a22034402f80b3088a114c0d540d180ea034407180ab1496144c28584c5015a03940ec80030a8208c465240e581c601d40688a6d01560eac23f8a4b0a26142c28881ab10620aec1e8835e81c701d405c8a4a81a702cc53640d18166292a055c09b00ea292c28580b9079901d65548a4b098e12a425284c5019e0aec1518aaf00ea292c06782bb155e0abc55282b9155a00940558a98819f131c26282b4818b131426380ce8177142c62140b18c662b02055c3f3098e131431340a9886a0eb2053c12b01e9029621a814e8143131c25484a5098a10ac31940058a26131c2888005191e191a046c4150f95022e3e2879b04b61e2a044c3d10135020e262835680eb10bc3194065898a19b202ec4810429016e03181ff00b9013e004828c809b08d404d40338a8e1a3a017c04f00a22a12002c00506420a4a013cad30069005e02a834e802b13643014013864e01da004c02f001232542e94009805e004c00a8027011611dc27180170106140c26383dd0342130c03b85a70b162fd4001809b009a19f40328127080604e467e81b309421824004814700660c1c182830905960e2c17e84608013002408a805b060e0c14184838b05c1019628184c707ba138c0d084c3066e11dc206826b04fe050c0b5815f03c206dc0c58d470b6a30fc370404d89c6005c28184c707ba06842618201045a27845d482b10485009e0178015002e01dc2d38bf50036049c0d980910822336c013402f89c60f7403a80171b96131c0d08089028e11e40418003009a00bc04080a70842019410580a5070d01966e581ff0a06068426180651996028407e808d1872190c18240a7810206846e5804d0a06131c261800304860234666820b070e1084052c5b704420ecc05283a70cc5029624189f0811304b4137402f805e005400d8c3909c60f7403a80171b96131c0d0812d028e049c03b85a717ea0c540ff8ad501f500be27183dd002e06846e584c70a0601d400d812d028e004c23c84c303fe07e40508607011a091c1bd818301c6082c2718089174600ba044c1bf01a501360ff8503098e0132041c0170342140c00983dd098e138c01e8dc1100a07fc026c15d160a2a6c0858c7f04f9005e00980c9002e0134040808307321c12041c01500ee169c0418bf51852049c2e980770b4e005400b804d010611dc1ee8bf51852049c206809b01122fd461680910ac208141438d2905ea093c0dd4089802e013404080890a021c22044c04d08ee0f7400a80770b4e2fd40418c29024e10341118561002e004c040826b0116131c27180890ffa051c0a1816b029a05a45f1841d05b6031c6c1848c8113013400b80810e25020e026801701021bf2026c01500ee169c5fa801b0093049c6148c5c802f005403b85a717ea005c00d8127185203141d283a8802f005400b80490bda013203ec0d11b99013623b83dd024e1034111826b098e1d2432f839d09c601dc2d3856117ea30b40768be3029a05ac0a387908093182c00a80770b4e2fd40248c2d000616b4298804d1b8232442e6404d874e0e64024865908ee0f7400b8127081a088c00a826b098e01dc2d385610cc6138c0a3814302d6053448b820b015501261d38656802f005403b85a717ea30a427183dd002e01d40d68197098e012409681b305ca051c3534049802e) (ReplayFast.packedGroup 6 0x11cc03b85ad0a6200f46d3403787de1bfc02a8129026601dc2d385810006139c1fb8b5507a6113c6ae8037167a15bc20f8c810e1d00de37f805507de139c001813316aa113c271845300ee169c2c083f707a616b4298813d006e00f623f8352806f04a4099817516a6168c0a44023804606d459e854517c6245c0638079041603a447b83d9195a309c199804c80530e340264027836a1b2c49d402187360e643be400b8136000610280690042009c005802904e604ec0004029804e0084005826d00d2032c2298b42804f008429384791b9a020404c80ab018203340298029004e123c1918a58804f075c0dc402180d2168c01080a7007e1e6c1d2878a80430db41b8802103363732010c04706da0dc41d585eb0b460eec18f8069014e3264102808b01920a540138035037a00dc5b980210232045c089803d173a31d4257820b04320174150842d162228e201ec205006e0eac0538c990a4e02840428135064a368406684a70416019c58884c9007a24645fb88928117049c01a808a81931f140b285890d79011e2f58527008e2e840e18af4808f2ba40238bc91685031606c815d02da0e0423785c28177140c05cc09b016311ec0504019985230b40938232800b001400c4043800a010a057c0050b5502b60028dfa815700146e840a5800a1242051c005185d02860028b5e810b00140bc407b800a0f1a033c0050985019606e8166802f01940008017013600140078205003611dc6e880850d8212e425784b709760134166806702120e644c386eb0b8a039c63a83170cba095c051843080cb0004032804d0732005c04d82350ead0196000820f0d4a13ac00083df0036005c04080d7041e33a423f809b046a16945cd835d0e25005e000801701920d8c35283df003633a423f8cfe802f005c32a800100be005c0f4809b000a006c3528367001e11dc6e883a70cde1a5432b4017800a000400d847703d2003c399871d0f3a134409f8483013616f41b28dd10e91000602f8025002e1d5c12c836700f635940008443001e004413684e9074a169c44f893b0b0215842ba893106560d146778091126e336c10f88eb0d96308c0328b5b16ee031c28a8c1880f7005c026803387321d5a012c01700be00cc01282c28067003c3ab895b06ce01ec0a08c4712aa0eac019407b801e0e9449a80d7015500ce23f8399009a076c333401780aa0b0405080ad014a017c057801709a201545fe84ed03e6169c5778bf5006611146b6809b000a149c10887c2802f029405784d1015a005c02a807b0142017c1d58bfd09da07cc2d68531088a07c424d847f03b620e2057c05501420b0a00bc017014302b405284e70196114c050867f00aa1ce40028055040a0a043ca809101f6026c04282ff06862c2a056c07b025102ae1cc804c80f7026c00280ab00160ddc01f85270406029403d87a70b4e2fd405780b119f20014048837700aa02b447040b1800a140c0058527040603ec0bc8034815f00140558377007e01ec0058527019a082c2478b1107560c8c1e740ad855a06c2005c00506ee149c101847b04f2124402c81e70d82002c5cf8137030d01ee05580a5000a015447184d106ee00fc27585a71932149c10180cd041601ec48c80ad009a03640e282ea815b0e6450140ab814a0154053803f0156238c0cc84d103e62b62055c005014a029c05582030c8e11ec36086e2815700fc02a869d0de206643d385a70b4a2e6c32380050ac2132c293820308f601f436086a9009a329c5f0820d1a5e115c1bf40a7800a0dda052c0550e45028627380a101720292050c0a10052365c58e40a588a605ca050c05f06ce01543ca409d876e036c364404d8eb600ac026408d8876017a026c75b0e1200143d9804d0f6a0d8c04e87b105f60ddc3a587b3009a015403b85a70ac2000c3da83630e3e02346188127012203e44d7409d80aa01dc2d385810006327c0cf82ac811f00141bb809a809b0d8c3d7804d0f661ed401f8363040a026c2938cf90f6102363d987b50e3e30ec3a540658f4e169c2b08ca700ca34ba044c2050e4a00fc6bb852719f1020e1008d0c80fb00146f6407580fa191a032c47f05b100960da800112921ad442e8bf90ead00165258075004a0d5428580b3000a0f4404140058112019401280051496131c289850b098a144415d82a318de18cc55d8a7b0c7206aa044c065004a0d54525850b011a0aec044408d800a019452584c70952129426280ad155e026c3198aa70175019652580651742131c2628db30196033c52580b300be009426385130a1613142888ab703560a440718abb04aa00a40c54065898e13146d980cb1581009626384c500ca114c032802514960af40568aac80cb0014046806514960ae4560800514960a9c050408d804a292c05784c7098a0272012c4c7098a0094046808f013b032c564408f9b6602360128a4b01fa00940028065959612645644025804a001452584c7098a01940468c6f01620f14544408d94960af46d9406594960a9c05c80ce804b009452580b9151d00960028065004a292c26384c5011a0ae4151808f1591023606280659496009415d80e4804b292c26384c500ca2af4012808d000a292c26384c5054e2aec047cc6f0c650196002827700ca31bc0478acb14f22b1c564834d08261e92047ca4b01722aa2046c50b098a)) (q (ReplayFast.packedGroup 6 0x261f2802f00da058405e40078512017a001c1df0022193c003800b00ee169c5fa8011000600242d284e7002e195c32f80130cc219a46148015024e0f4c1458038802f005c003800b00ee00242d6853101261e746ad8796802f002c03b85a717ea00440018017185a0e9c3a4401780ce194a001c01700221964008864700320e9c00580770b5a14c400181e50f390066003801700163704085804f0e2e002c03b85a717ea049c0d980930e09005e281800703fa0894009c0110c8d001e003809f0023001c008875f000e004404d800b0006081429380010f8e04a40118cf90f85004604d800b00ee169c5fa8011040a149c00082350f3e0074009804d0a020a1c0248034802708d4293820500060e643cc8cf90f39004600586ff040e020400d80110342004c06c8bdd187203da009c04d0dfe020401040118dfe020400d8127001601dc2d38bf512bd003e1008d630e0d002e00780110016006404d82050a4e004c11a803f003a011400b8d8d006a049c6dc84f8803b00fc17c87288033002c007801101361be402280170b46191a00bc05f002e111409381ad1b7215642bb87408027001c00e400b801e001c005809b00ea00942d180188017002c0074011801e001c009802901d6000400887b68053004c007809b0a0602c43234019800e02fa009c00f000e004c04d801d03fa140c14386468027003c04d80070026006400ec0250b4604a200cc52703fa27ac11a8035007e049c6dc874119f21cf2009c0070e461ca411a80888023003c008800109ba1efc01f8d550f7500463378011007e3554335401188f2016a007c0110e2e1cb43ab800f00be005c22286b2801f003c13281271a3a0d6c3ac40118ebe001e0088007002601543aa4011874a0042009c011074a006400e8011002611d40318029000e1d1a014c013000e0e6402680c50c8d00660088399009a01dc2d38581000e000c00e8029006e0fd41a1801307ee191c103825304ba0e942c58bf5191e00f44758013040e03641a8820b003100f6103890b13b621dc0d080d9035e2f740ce8159021a101201bc3a5000e01dc2d38bf509420f5c48483a70db2200466d8091074100a600883a5000e00d4003800300ee169c2c08011005200740938c9f12120e6402682f3074e1b62014c08f00250076009801d09fe11d401480a1013500a600883a5003a004c03b85a70ac22fd400383a3040e00a40c0814d10ae30b46038be28053049c6148856803b0044003801d074a1e2400180770b4e132c2d28b9b0b160cec63181e308b900760038011003a0e944ed401d800e000c03b85a70b0200445fa86231b7e0d0c61688768033030c1d58031008100460088013013600043ab40118c8e001e00980190136007400380110006184409381a103fe372c014847b006e05640aa827b030e015c01e80df05a602d41758064807b01341cc8378806f11ec65d401d800e00440018611024e006400981ff00ee169c2c5858108f6188c128817f01360f5c2df847b03fe372c281814d02b205545e982cb04720c1403d85a100ae01841b140198032004403b85a70026160400e805f14ce00dc280809b01621d5a00cc007002201dc2d380290ac22fd400981e900321d3a01bc007002201dc2d38bf5006e1584009801906c500de00880770b4e01341cc80290b16160400180131226245426586af0d4d00a6003801100ee169c001801307de00a40938ced07f202441288ad3007a00dc00981ff03420bec0ae89ef01fe31b4154403787de004c00380290022000c03b85a7024e0fe4128803d19da02446368036807b02642fd8057026d00de026801100ee169c0038029024e2fd46148dc28053004c13d806f0eae0e9c32c401d803a001c00880770b4e2fd42c08003002611ec014804b00ae00dc01e8127008e016416d809901be0b5c1c98c4f00862eb405b83d300ba1d5c1fa83a70686019e616865680bb075c08f4059803a0d8a023c01308f6087201ec011000618440034037803a004403b85ad0a62000c0f48c910c3500a6014801d002201dc2d385810006004c04d808704a2188c0f440298026007404d847b06420c0c16d8362803b004c6368013000e004403b85a70122025404b8ced024e061404d8059040e03dc23d832115260984181864d1bfe118c56e40078136022c03c80670022004c1f7801d03fe00a4649816f000e138402e4029802600740ff808b00ce00440018c97000e2b740ad81a307da049404c847f02d604f40268237073a1a2a003c037002611ec01e8007034a0f2419b802905b632b4627804302ae2eb417480470d5611aa00ec08b00f2019c008801300ba007404cc15b09c1007600983ef195e007423d803d0052055c0a8408b81de004a03cc06700df13fc05c801280cf004400180770b4e1604392862304a20e7c093858b00260f5c2df85ad0a6232441c1405d809a0e743424047896201ba01ec0770b5a14c400183c901c212f46ab8ce8806f0b5c1e44029800e037c04e80b4803b004c00e83c88047081405740138dfe015403b85a51736169c2c581b500260f5c38984cb0906361422e8c6308fa0eac08882cb09460ca41be802880271bfc02a81d707de1bfc02a812900ee169c2b08bf50b4a00dc389870f0996004c6ae86fd0e1a00f437c8023185900f637f80550e1e35742b783ef0252) (q (ReplayFast.packedGroup 6 0x164c000801d0062010c24180050055000e018801b008610cc105806914ba140c0158003090609d412d8021029a15a2004c043086600a423c80250d62028c0344007803e01fc01a801b003a0004219809b07320e94696806f009a00cc2ab8551075601542988b9b1922260c5f085a1005600940048022800700c405280328003026c0018041003e00740038127001e000403e864680030004264804700320034005400f800212bc0208085007e00540528207037a03ec317807700f5002e020800b0aa22e6c642851e801b006402b8027000200fc00c8061090a015c2578041002a0294031821700e5000e00084af003e001c093801902660034001801b0092002c0288471074e019c009400380320034017801f000e000401f8bff002e30dc64a8bcd0266294c26484b10966011c020801d00de0134315800300aa003c0798071045206542d083c10645003e0268065075601bc00b8127001e017404880770bfe06cc03d8da10aa20bbc5cd8c570d0d000e0038bcd009a019400f800d000200fc5ff8017186e04cc25880470082049c00e8019000601b4080822b001e02440d980130732015a007c04700820d1c5218586801b011c0208007002200b4007800d009d00b60038133000200fc5ff8017186e006403a85b90662082c00f81270036004c69680790365004e264803f003a15445cd80130a3900460038001007e2ffc00b8c370262367c008801a802f00b401d807a802b0004257806a800f00540038045086a026c0298024802b020401b801b000e00940468dd5074a00ca003c09b000212d400e8019000e082c034801b07320054008c3a70061001e00b801101360004257803f008e010400c805f00fa0294017801b16fa0cfc590859d00ee01646f28006802f026c000803f003a005c323805b00bd004604d8001007e00743ba801701360104023804b08ee082c00084b50032006c1d283990c8e00e400a8010810300fc000809a80ff006401e4077816601da021c04300ed01ee023800680f3154c38a401783a2005c2c9407780ee026a032c10500c9009e1d3806680230044013400189ea000203bc07f000101d6008856a80e70044365406f9bee0002035c25f000101a60088ade80cf00446e240659bea0002031c0110281018600888aa80bf004437f405b8a76000202cc6130001015e008895680a7112c00040519a220002026cc670001012e62d800080930044104404786de0002021c4f3000101062918000807f137c000403d80221cb201cc011113d00de008875e806b00442f0403380221d52018c0110cb100be008821e805700443b14029888e0002012c0110ec1008e00887428043080402781f6803f004438b401d80221d9a00dc0110ead00661878000802f134c26a87a4802b013c6c3401383a207343e6400180020046015809a801b36b40014001806a006c01186ff0002007413d81271852154460481e7018e10945f1400180020092001c3cd0c5619da000c021002a000c02780010065000e0f38039040203dc00a8001001a0804029801100ae000c02a801680070054000800d00a6004402b8201020e000c29a805f0bdd0046008801300960722001c2cb002a0004006802900c2000c100817b00ae2dcc5f381070032347c29a824d00e60f5c630818f096a10c4054803d08b5005601780610052000c01f801907ae00bc02780370062349c2bf80430416007c026805d07560ca42608beb03f205345ed801d0332005200fc043041600bc02780310426349c01f8019006e0b2c0288d1f187e34ac2e1804100b20c4c00f8011096612f40e48cd30861010e018803f003200bc0278037040215b40fa84c100ba004c00f82cb075634d40204031805e013c1008529014600c402181f6806300fc017804f006e0804018804382ee03da018c20b0032013c1008bdd098212d425f81a100ba004c1658d1f006201ac695818f0862010201fc02f009e08040ae8123000a07dc028805b0b8614a2017c397005d007e109820104ce349c02e80131a3e30fc5b98313003e0f9c69b80f0806f00fc05680bb0a5100a60148081007100c61008bdd03ee041c0f64029806e003426e80190402140c027806319660eac294805500ae00c4039815500862f740fb81c9098212d45f3818f00ba0b2c12280411a6a00a201bc201000200dc02780631a4e3724023831300ba1304025804903ea0a940e480530241011e0318001009e084c6e4820100e6011c2e18083098212fc0d481a703ee00c40b8805d047e312a01bc001010200da031c04f04020134008801300a212f4125847903920a940e0840c809b013c0264061809e079a01cc39b073200e202fc04b00b900ae02f802b0069017e0348001004100de1cb839b006d01361c8804c80bb0e4c026405b85be013202cc2dd0099015e1da804c80ab0edc026404f81b20132025c3350099012619b804c808f07f40be40438402010a00dc3a5003500d601a83a700350116220805e800f16cc003404383520352001c0030f89010600187ca807f000c0b1403d800628fa01cc003137100de00189d2806b000c336402f80061ef2014c0030fa5009600187508047000c3c5402180061c4200ec0030e4d006e001879a8033000c3e740179a8601ca00ac00311ce120c4744013871e0132008c8810099002e6968c2905cd) (ReplayFast.packedGroup 0 0x1900be007401e84d70036001c09380010866002401b83a70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20118 : (runProg 6 (evenMask 217) (s20118,get4 s20118 0) p20118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h46 h56 h64 h76 h80 h84 h90 h106 h107 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u24 (R u8 (R u7 Z337 7) 8) 24)
  have u4 := (R u24 (R u8 (R u7 Z340 7) 8) 24)
  have u16 := (R u24 (R u8 (R u7 Z342 7) 8) 24)
  have u40 := (R u24 (R u8 (R u7 Z344 7) 8) 24)
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u56 (R u24 (R u8 Z1198 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1202 8) 24) 56)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s20118 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z5246 u22 22) u32 32) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u126 Z1536 126),(R Z5777 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2599,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R (R Z5380 u90 90) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R (R Z6312 u16 16) u28 28) u80 80),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u56 Z2826 56),(R Z4935 u22 22)⟩,⟨⟨(R u71 Z746 71),Z5526,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1971 u110 110),(R (R Z6845 u4 4) u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5061 u20 20) u22 22) u84 84)⟩,⟨⟨(R Z1125 u88 88),(R (R Z5671 u106 106) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2310,(R Z7811 u40 40),Z2310,Z2310⟩,Z3776,(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5275 u22 22) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1602 u127 127),(R (R Z5806 u107 107) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2649,(R Z4300 u90 90)⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5433 u32 32) u106 106),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1850,Z6434,Z1850,Z1850⟩,(R u57 Z2946 57),Z4967⟩,⟨⟨(R u65 Z854 65),(R Z5587 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2067,Z7143,Z2067,Z2067⟩,(R (R Z3235 u61 61) u64 64),(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨(R u121 Z1274 121),Z5694,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 (R u46 Z2362 46) 62),Z3837,(R (R (R Z5158 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5315 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1694 65),(R Z5868 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2678 56),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u76 Z596 76),Z5456,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1866,(R Z6682 u40 40),Z1866,Z1866⟩,(R u121 Z2963 121),(R Z4993 u107 107)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5613 u32 32) u106 106),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2151,(R (R (R Z7463 u16 16) u40 40) u80 80),Z2151,Z2151⟩,Z3443,(R (R (R Z5101 u20 20) u84 84) u127 127)⟩,⟨⟨Z1375,(R Z5721 u107 107),Z1375,Z1375⟩,(R (R Z2453 u107 107) u127 127),Z3886,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5352 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1739,(R (R (R Z6044 u6 6) u16 16) u80 80),Z1739,Z1739⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨Z646,Z5495,Z646,Z646⟩,⟨Z1914,(R (R (R Z6780 u4 4) u16 16) u80 80),Z1914,Z1914⟩,(R u121 Z3048 121),(R Z5014 u106 106)⟩,⟨⟨Z1064,(R (R Z5652 u32 32) u127 127),Z1064,Z1064⟩,⟨Z2250,(R (R Z7743 u28 28) u40 40),Z2250,Z2250⟩,Z3591,(R (R (R Z5122 u20 20) u32 32) u84 84)⟩,⟨⟨Z1447,(R (R Z5754 u106 106) u107 107),Z1447,Z1447⟩,(R u121 Z2541 121),(R (R (R Z4140 u20 20) u32 32) u84 84),(R (R Z5212 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5251 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1547 u90 90),(R Z5784 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2608,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1814,(R (R Z6328 u16 16) u80 80),Z1814,Z1814⟩,Z2863,(R Z4944 u90 90)⟩,⟨⟨(R Z754 u80 80),Z5538,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u71 Z2007 71),(R Z6859 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3199 126),(R (R (R Z5065 u20 20) u22 22) u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z5676 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,(R Z7826 u40 40),Z2336,Z2336⟩,Z3789,(R (R Z5144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5281 u22 22) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1633,Z5818,Z1633,Z1633⟩,Z2657,(R Z4388 u107 107)⟩,⟨⟨(R Z545 u107 107),(R Z5437 u32 32),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1854,(R (R Z6550 u28 28) u40 40),Z1854,Z1854⟩,(R u121 Z2951 121),Z4973⟩,⟨⟨Z873,(R Z5592 u32 32),Z873,Z873⟩,⟨Z2083,Z7171,Z2083,Z2083⟩,(R (R Z3315 u120 120) u127 127),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127)⟩,⟨⟨(R u121 Z1280 121),Z5703,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 (R u46 Z2368 46) 62),Z3860,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5319 u90 90),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u65 Z1701 65),(R Z5968 u4 4),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2695,(R Z4582 u106 106)⟩,⟨⟨Z609,(R (R Z5464 u106 106) u107 107),Z609,Z609⟩,⟨Z1870,Z6694,Z1870,Z1870⟩,Z3018,Z4997⟩,⟨⟨(R Z966 u84 84),(R (R Z5619 u32 32) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2196,(R (R Z7472 u16 16) u80 80),Z2196,Z2196⟩,Z3505,(R (R (R Z5105 u20 20) u84 84) u106 106)⟩,⟨⟨Z1381,Z5727,Z1381,Z1381⟩,Z2497,(R Z4060 u90 90),(R (R Z5183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5356 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1754,Z6114,Z1754,Z1754⟩,Z2767,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z651,(R Z5508 u127 127),Z651,Z651⟩,⟨Z1922,(R (R (R Z6785 u4 4) u16 16) u80 80),Z1922,Z1922⟩,(R (R Z3092 u58 58) u64 64),(R Z5021 u107 107)⟩,⟨⟨Z1073,Z5656,Z1073,Z1073⟩,⟨Z2259,(R Z7757 u28 28),Z2259,Z2259⟩,Z3620,(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5760 u106 106) u107 107) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2548 121),(R (R Z4148 u20 20) u84 84),(R Z5218 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5260 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1580,(R Z5791 u107 107),Z1580,Z1580⟩,Z2613,(R (R Z4216 u22 22) u106 106)⟩,⟨⟨Z440,(R (R Z5402 u90 90) u127 127),Z440,Z440⟩,⟨Z1820,(R (R Z6336 u16 16) u80 80),Z1820,Z1820⟩,(R Z2874 u120 120),(R Z4953 u32 32)⟩,⟨⟨(R u1 Z828 1),(R Z5545 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2016 71),(R Z6867 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3204 126),(R (R (R Z5071 u20 20) u22 22) u84 84)⟩,⟨⟨(R u71 Z1174 71),Z5682,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u110 110),(R Z7844 u40 40),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3823,(R (R (R Z5149 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5290 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5837 u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2665,Z4506⟩,⟨⟨(R u76 Z582 76),Z5443,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1858,(R Z6564 u28 28),Z1858,Z1858⟩,(R u121 Z2955 121),(R Z4980 u32 32)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5599 u32 32) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R Z7283 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3335,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5710 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2407,Z3864,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5330 u90 90) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1712,(R Z5996 u4 4),Z1712,Z1712⟩,(R (R Z2717 u84 84) u120 120),(R (R (R Z4904 u20 20) u22 22) u84 84)⟩,⟨⟨Z628,(R Z5471 u106 106),Z628,Z628⟩,⟨Z1898,(R (R (R Z6721 u4 4) u6 6) u28 28),Z1898,Z1898⟩,(R u57 Z3022 57),(R Z5002 u106 106)⟩,⟨⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R Z5628 u32 32),(R (R (R Z1046 u5 5) u22 22) u23 23),(R (R (R Z1046 u5 5) u22 22) u23 23)⟩,⟨Z2212,(R (R Z7485 u16 16) u80 80),Z2212,Z2212⟩,Z3563,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z1390,Z5734,Z1390,Z1390⟩,(R (R Z2506 u80 80) u110 110),(R (R (R Z4122 u20 20) u22 22) u84 84),(R (R (R Z5189 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5362 u90 90) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1762 u106 106),Z6164,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u126 Z2803 126),(R Z4922 u22 22)⟩,⟨⟨Z686,(R Z5513 u32 32),Z686,Z686⟩,⟨Z1953,(R (R (R Z6789 u4 4) u16 16) u80 80),Z1953,Z1953⟩,Z3102,Z5043⟩,⟨⟨Z1108,(R Z5662 u127 127),Z1108,Z1108⟩,⟨(R u76 Z2288 76),(R Z7764 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3651,(R (R Z5131 u20 20) u84 84)⟩,⟨⟨Z1490,(R Z5764 u106 106),Z1490,Z1490⟩,Z2564,(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z5230 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1590,(R Z5797 u107 107),Z1590,Z1590⟩,Z2635,(R Z4260 u90 90)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z5420,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1845,(R Z6362 u28 28),Z1845,Z1845⟩,(R u56 (R u24 Z2885 24) 56),(R Z4957 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5576 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),(R (R Z6997 u6 6) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3231,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨⟨(R u57 Z1239 57),Z5688,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 (R u46 Z2354 46) 62),Z3829,(R (R (R Z5153 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5299 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z1666 1),(R Z5856 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2671 56),(R Z4516 u106 106)⟩,⟨⟨(R u76 Z592 76),Z5452,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1862,Z6638,Z1862,Z1862⟩,(R u121 Z2959 121),(R Z4987 u32 32)⟩,⟨⟨(R Z915 u90 90),(R Z5604 u32 32),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z7357 u28 28) u40 40),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3424,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R Z1363 u28 28),(R Z5715 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2448 u107 107) u127 127),Z3881,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5342 u32 32) u90 90) u106 106),Z293,Z293⟩,⟨Z1726,(R (R Z6012 u4 4) u40 40),Z1726,Z1726⟩,Z2735,(R (R (R Z4908 u20 20) u32 32) u84 84)⟩,⟨⟨Z635,(R Z5479 u107 107),Z635,Z635⟩,⟨Z1903,(R Z6757 u4 4),Z1903,Z1903⟩,(R u57 Z3032 57),Z5008⟩,⟨⟨Z1054,(R (R Z5637 u32 32) u127 127),Z1054,Z1054⟩,⟨Z2244,(R Z7673 u40 40),Z2244,Z2244⟩,Z3570,(R (R (R (R Z5118 u20 20) u32 32) u84 84) u107 107)⟩,⟨⟨Z1427,Z5748,Z1427,Z1427⟩,(R u57 Z2515 57),(R (R Z4132 u20 20) u84 84),(R (R Z5206 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1773,Z6218,Z1773,Z1773⟩,(R u126 Z2816 126),(R Z4926 u22 22)⟩,⟨⟨(R Z703 u110 110),Z5521,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1962,(R Z6794 u4 4),Z1962,Z1962⟩,Z3120,(R (R (R (R Z5057 u20 20) u22 22) u84 84) u90 90)⟩,⟨⟨Z1119,(R Z5666 u106 106),Z1119,Z1119⟩,⟨(R u46 Z2299 46),(R Z7777 u40 40),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3716,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z1498,(R Z5770 u106 106),Z1498,Z1498⟩,(R Z2584 u58 58),(R (R Z4166 u20 20) u84 84),(R (R (R Z5237 u22 22) u32 32) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5248 u22 22) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u126 Z1541 126),(R (R Z5778 u106 106) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2602,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1794,(R (R Z6316 u16 16) u80 80),Z1794,Z1794⟩,(R u56 Z2827 56),(R Z4937 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5530,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1974 u110 110),(R (R Z6846 u4 4) u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5062 u20 20) u22 22) u84 84)⟩,⟨⟨(R Z1126 u88 88),(R Z5672 u107 107),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2321 u61 61),(R Z7823 u40 40),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3778,(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5276 u22 22) u106 106) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1603 u127 127),(R Z5807 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2651,(R Z4308 u90 90)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5434 u32 32) u107 107),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1851,(R Z6456 u28 28),Z1851,Z1851⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4968⟩,⟨⟨(R u65 Z856 65),(R (R Z5588 u32 32) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2079 u72 72) u120 120),Z7162,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u126 Z3302 126),(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R u121 Z1276 121),Z5696,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u46 Z2364 46) 62),Z3854,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5316 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1695 65),(R Z5871 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2680,(R Z4560 u106 106)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5457,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1867,(R Z6684 u40 40),Z1867,Z1867⟩,(R u121 Z2964 121),Z4994⟩,⟨⟨Z958,(R (R Z5615 u32 32) u106 106),Z958,Z958⟩,⟨(R u46 Z2154 46),(R (R Z7466 u16 16) u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3446,(R (R (R Z5102 u20 20) u32 32) u84 84)⟩,⟨⟨Z1376,(R (R Z5724 u107 107) u127 127),Z1376,Z1376⟩,Z2454,(R (R Z4050 u20 20) u84 84),(R (R Z5179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5353 u90 90) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1741,(R Z6056 u6 6),Z1741,Z1741⟩,Z2761,(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z647,(R Z5498 u127 127),Z647,Z647⟩,⟨Z1919,(R (R (R Z6781 u4 4) u16 16) u80 80),Z1919,Z1919⟩,(R u121 Z3059 121),(R Z5015 u106 106)⟩,⟨⟨Z1067,(R Z5653 u106 106),Z1067,Z1067⟩,⟨Z2253,(R (R Z7749 u28 28) u40 40),Z2253,Z2253⟩,Z3596,(R (R (R Z5123 u20 20) u32 32) u84 84)⟩,⟨⟨Z1458,(R (R Z5755 u106 106) u107 107),Z1458,Z1458⟩,(R u121 Z2542 121),(R (R Z4142 u20 20) u84 84),(R (R Z5213 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5254 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1553,(R (R Z5785 u106 106) u127 127),Z1553,Z1553⟩,Z2610,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R u65 Z430 65),(R Z5390 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z6330 u16 16) u40 40) u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2864,(R Z4947 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5541 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),(R Z6861 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3200 126),(R (R (R Z5066 u20 20) u22 22) u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z5678 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2339,(R Z7834 u40 40),Z2339,Z2339⟩,Z3803,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5283 u22 22) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5828,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2660,Z4470⟩,⟨⟨(R u76 Z575 76),(R Z5438 u32 32),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1855,(R (R Z6552 u28 28) u40 40),Z1855,Z1855⟩,(R u121 Z2952 121),Z4975⟩,⟨⟨Z884,(R Z5593 u32 32),Z884,Z884⟩,⟨(R u57 Z2086 57),(R (R (R Z7197 u16 16) u40 40) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R Z1282 u90 90),(R Z5707 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2401,Z3861,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5326 u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2700,(R Z4584 u106 106)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5465 u106 106),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1871,Z6698,Z1871,Z1871⟩,(R u57 Z3019 57),Z4998⟩,⟨⟨(R Z967 u84 84),(R (R Z5620 u32 32) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,(R (R Z7473 u16 16) u80 80),Z2198,Z2198⟩,Z3519,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨Z1384,Z5728,Z1384,Z1384⟩,(R (R Z2502 u80 80) u110 110),Z4068,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5357 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1757,Z6138,Z1757,Z1757⟩,Z2769,(R (R Z4917 u20 20) u84 84)⟩,⟨⟨Z652,(R Z5510 u32 32),Z652,Z652⟩,⟨Z1923,(R (R (R Z6786 u4 4) u16 16) u80 80),Z1923,Z1923⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5029⟩,⟨⟨Z1074,Z5657,Z1074,Z1074⟩,⟨Z2285,(R (R Z7760 u28 28) u40 40),Z2285,Z2285⟩,Z3633,(R (R (R Z5128 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R Z5761 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2550 121),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z5221 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5261 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1581,(R Z5792 u107 107),Z1581,Z1581⟩,Z2619,(R (R Z4220 u22 22) u107 107)⟩,⟨⟨Z459,(R (R Z5407 u90 90) u127 127),Z459,Z459⟩,⟨Z1821,(R (R Z6340 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2875 u120 120) u127 127),Z4954⟩,⟨⟨(R u65 Z840 65),(R Z5547 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),(R (R Z6874 u4 4) u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126),(R (R (R (R Z5072 u20 20) u22 22) u84 84) u127 127)⟩,⟨⟨(R u71 Z1175 71),Z5683,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2346 u110 110),(R Z7845 u40 40),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3826,(R (R (R Z5150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5291 u22 22) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5841,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2666,Z4508⟩,⟨⟨(R u76 Z586 76),(R Z5444 u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1859,Z6602,Z1859,Z1859⟩,(R u121 Z2956 121),(R (R Z4981 u32 32) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5600 u32 32),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2100 57),(R Z7285 u40 40),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3337,(R (R (R Z5092 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5711 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2413,Z3868,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5339 u90 90) u127 127),Z290,Z290⟩,⟨Z1720,(R Z5998 u4 4),Z1720,Z1720⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨Z629,(R (R Z5472 u106 106) u127 127),Z629,Z629⟩,⟨Z1899,(R (R (R Z6733 u4 4) u16 16) u80 80),Z1899,Z1899⟩,(R u57 Z3029 57),Z5004⟩,⟨⟨Z1050,(R Z5630 u32 32),Z1050,Z1050⟩,⟨Z2213,(R Z7527 u28 28),Z2213,Z2213⟩,Z3564,(R (R (R Z5115 u20 20) u32 32) u84 84)⟩,⟨⟨Z1391,Z5736,Z1391,Z1391⟩,Z2507,(R (R (R Z4124 u20 20) u22 22) u84 84),(R (R (R Z5192 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5363 u90 90) u106 106),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1763 u106 106),(R (R Z6176 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u126 Z2806 126),(R Z4923 u22 22)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5514 u32 32),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1954,(R (R (R Z6790 u4 4) u16 16) u80 80),Z1954,Z1954⟩,Z3115,(R Z5046 u127 127)⟩,⟨⟨Z1109,(R (R Z5663 u106 106) u107 107),Z1109,Z1109⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7767 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3663,(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z1495,(R Z5766 u106 106),Z1495,Z1495⟩,Z2576,(R (R Z4160 u20 20) u84 84),(R Z5231 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5269 u22 22) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1591,(R Z5800 u107 107),Z1591,Z1591⟩,Z2643,(R Z4272 u90 90)⟩,⟨⟨Z493,(R Z5421 u106 106),Z493,Z493⟩,⟨Z1846,Z6374,Z1846,Z1846⟩,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z4959⟩,⟨⟨(R u65 Z849 65),Z5577,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),(R (R Z6999 u6 6) u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨(R u57 Z1242 57),Z5689,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2356 46) 62),Z3830,(R (R (R Z5155 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5312 u22 22) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1672 1),Z5858,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2672 56),(R Z4520 u107 107)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5453 u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1863,Z6646,Z1863,Z1863⟩,(R u121 Z2960 121),(R (R Z4990 u32 32) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5607 u32 32) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u46 Z2141 46),(R Z7383 u40 40),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3425,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5716 u106 106) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2450 u107 107) u127 127),Z3882,(R (R Z5174 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5344 u32 32) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1729,(R Z6016 u4 4),Z1729,Z1729⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z638,(R (R Z5480 u107 107) u127 127),Z638,Z638⟩,⟨Z1905,(R Z6760 u4 4),Z1905,Z1905⟩,(R u57 Z3033 57),(R Z5011 u127 127)⟩,⟨⟨Z1056,(R (R Z5642 u32 32) u127 127),Z1056,Z1056⟩,⟨Z2245,(R Z7733 u28 28),Z2245,Z2245⟩,Z3572,(R (R (R Z5119 u20 20) u32 32) u84 84)⟩,⟨⟨(R u76 Z1430 76),(R Z5749 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u57 Z2518 57),(R (R Z4134 u20 20) u84 84),(R (R (R Z5207 u22 22) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5374 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6226,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u126 Z2818 126),(R (R Z4927 u22 22) u106 106)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5522 u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1963,(R Z6806 u4 4),Z1963,Z1963⟩,Z3121,(R (R (R Z5058 u20 20) u22 22) u84 84)⟩,⟨⟨Z1121,(R Z5667 u106 106),Z1121,Z1121⟩,⟨(R u46 Z2304 46),(R Z7782 u40 40),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3735,(R (R (R Z5137 u20 20) u84 84) u127 127)⟩,⟨⟨Z1499,(R Z5772 u106 106),Z1499,Z1499⟩,Z2589,(R (R Z4168 u20 20) u84 84),(R (R (R Z5238 u22 22) u32 32) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5249 u22 22) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u126 Z1542 126),(R Z5779 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2605,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R (R Z5382 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1797,(R (R Z6320 u16 16) u80 80),Z1797,Z1797⟩,(R u56 Z2830 56),(R (R Z4939 u32 32) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5531 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1975 u110 110),(R Z6856 u4 4),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3195 126),(R (R (R (R Z5063 u20 20) u22 22) u84 84) u106 106)⟩,⟨⟨Z1127,(R Z5673 u107 107),Z1127,Z1127⟩,⟨Z2332,(R Z7824 u40 40),Z2332,Z2332⟩,Z3780,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5277 u22 22) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1604 u127 127),(R (R Z5810 u107 107) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2652,Z4380⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5435 u32 32),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1852,(R Z6538 u28 28),Z1852,Z1852⟩,(R u121 Z2949 121),(R Z4969 u106 106)⟩,⟨⟨Z859,(R (R Z5589 u32 32) u107 107),Z859,Z859⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z7165 u40 40),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u126 Z3303 126),(R (R (R Z5084 u20 20) u84 84) u90 90)⟩,⟨⟨(R u121 Z1277 121),(R Z5697 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u46 Z2365 46) 62),Z3858,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5317 u90 90) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1698 65),(R (R Z5956 u4 4) u6 6),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2683 56),(R Z4566 u106 106)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5458,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1868,(R Z6688 u40 40),Z1868,Z1868⟩,(R u126 (R u121 Z2992 121) 126),Z4995⟩,⟨⟨Z961,(R (R (R Z5616 u32 32) u106 106) u127 127),Z961,Z961⟩,⟨(R Z2160 u58 58),(R (R Z7467 u16 16) u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3500,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨Z1377,Z5725,Z1377,Z1377⟩,Z2485,(R (R Z4052 u20 20) u84 84),(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5354 u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1744,(R Z6086 u6 6),Z1744,Z1744⟩,Z2764,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z649,(R Z5502 u127 127),Z649,Z649⟩,⟨Z1920,(R (R (R (R Z6783 u4 4) u16 16) u28 28) u80 80),Z1920,Z1920⟩,(R (R Z3069 u107 107) u127 127),(R Z5017 u106 106)⟩,⟨⟨Z1070,(R Z5654 u107 107),Z1070,Z1070⟩,⟨Z2254,(R Z7752 u28 28),Z2254,Z2254⟩,Z3610,(R (R (R Z5125 u20 20) u32 32) u84 84)⟩,⟨⟨Z1461,(R (R Z5757 u106 106) u107 107),Z1461,Z1461⟩,(R u121 Z2544 121),(R (R Z4144 u20 20) u84 84),(R Z5214 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5257 u22 22) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1566,(R (R Z5788 u106 106) u127 127),Z1566,Z1566⟩,Z2611,(R (R Z4192 u22 22) u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z5396 u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z6332 u16 16) u40 40) u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5542 u106 106) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),(R (R Z6864 u4 4) u40 40),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3201 126),(R (R (R Z5068 u20 20) u22 22) u84 84)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5679 u107 107) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2342 u110 110),(R Z7835 u40 40),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3805,(R (R (R Z5147 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5284 u22 22) u107 107) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1654 u88 88),Z5833,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2661,Z4490⟩,⟨⟨(R u76 Z580 76),(R Z5439 u32 32),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1856,(R Z6554 u28 28),Z1856,Z1856⟩,(R u121 Z2953 121),(R Z4978 u127 127)⟩,⟨⟨Z897,(R Z5594 u32 32),Z897,Z897⟩,⟨(R u57 Z2089 57),(R (R Z7201 u16 16) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321,(R (R (R Z5089 u20 20) u32 32) u84 84)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5708 u106 106) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2402,Z3862,(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5327 u32 32) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5972 u4 4) u16 16) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2706,(R (R Z4588 u106 106) u127 127)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5466 u106 106),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1879,Z6702,Z1879,Z1879⟩,(R u57 Z3020 57),Z5000⟩,⟨⟨Z1023,(R (R Z5623 u32 32) u107 107),Z1023,Z1023⟩,⟨Z2207,(R (R (R Z7479 u16 16) u40 40) u80 80),Z2207,Z2207⟩,Z3521,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨Z1387,Z5730,Z1387,Z1387⟩,(R (R Z2503 u80 80) u110 110),Z4108,(R (R (R Z5186 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5358 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1759 u106 106),Z6154,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2770,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u46 Z659 46),(R (R Z5511 u32 32) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1924,(R (R (R Z6787 u4 4) u16 16) u80 80),Z1924,Z1924⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5030⟩,⟨⟨Z1075,Z5659,Z1075,Z1075⟩,⟨(R u76 Z2286 76),(R (R Z7761 u28 28) u40 40),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3644,(R (R (R Z5129 u20 20) u84 84) u107 107)⟩,⟨⟨Z1485,(R Z5762 u106 106),Z1485,Z1485⟩,(R u121 Z2551 121),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z5223 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5263 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1582,(R (R Z5795 u107 107) u127 127),Z1582,Z1582⟩,Z2623,(R Z4232 u22 22)⟩,⟨⟨(R u76 Z467 76),(R Z5418 u32 32),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1826,(R (R Z6342 u16 16) u80 80),Z1826,Z1826⟩,(R (R Z2876 u120 120) u127 127),Z4955⟩,⟨⟨(R u65 Z843 65),(R (R Z5550 u106 106) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R (R Z6876 u4 4) u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3208 126),(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1177 u88 88),Z5685,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,Z7850,Z2347,Z2347⟩,Z3827,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5294 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5846 u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u56 Z2667 56),(R Z4512 u127 127)⟩,⟨⟨(R u76 Z587 76),Z5446,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1860,(R Z6610 u40 40),Z1860,Z1860⟩,(R u121 Z2957 121),(R Z4985 u32 32)⟩,⟨⟨(R Z913 u84 84),(R Z5602 u32 32),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2126 121),Z7291,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3339,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z1341,(R Z5712 u106 106),Z1341,Z1341⟩,Z2429,Z3875,(R (R (R Z5171 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5340 u32 32) u90 90),Z291,Z291⟩,⟨Z1723,(R Z6004 u4 4),Z1723,Z1723⟩,Z2719,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z631,(R Z5473 u107 107),Z631,Z631⟩,⟨Z1900,(R (R (R Z6749 u4 4) u16 16) u80 80),Z1900,Z1900⟩,(R u57 Z3030 57),Z5005⟩,⟨⟨Z1051,(R (R Z5631 u32 32) u127 127),Z1051,Z1051⟩,⟨Z2242,(R Z7529 u28 28),Z2242,Z2242⟩,Z3566,(R (R (R Z5116 u20 20) u32 32) u84 84)⟩,⟨⟨Z1393,(R Z5737 u127 127),Z1393,Z1393⟩,(R u57 Z2509 57),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z5197 u22 22) u90 90)⟩⟩,⟨⟨⟨Z387,(R Z5365 u90 90),Z387,Z387⟩,⟨(R Z1764 u106 106),Z6178,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u126 Z2807 126),(R (R Z4924 u22 22) u32 32)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5515 u32 32),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1957,(R (R (R Z6791 u4 4) u16 16) u80 80),Z1957,Z1957⟩,Z3118,Z5047⟩,⟨⟨Z1110,(R Z5664 u106 106),Z1110,Z1110⟩,⟨Z2295,(R Z7768 u28 28),Z2295,Z2295⟩,Z3708,(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z1496,(R (R Z5767 u106 106) u127 127),Z1496,Z1496⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4162 u20 20) u84 84),(R (R Z5234 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5270 u22 22) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1600,(R (R Z5801 u107 107) u127 127),Z1600,Z1600⟩,Z2645,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5422 u107 107),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1848,(R Z6382 u40 40),Z1848,Z1848⟩,(R u57 Z2939 57),Z4960⟩,⟨⟨(R u65 Z851 65),(R Z5580 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2058,(R Z7032 u6 6),Z2058,Z2058⟩,(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106)⟩,⟨⟨(R u57 Z1245 57),Z5691,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 (R u46 Z2358 46) 62),Z3833,(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5313 u90 90),Z87,Z87⟩,⟨(R u65 Z1689 65),(R Z5859 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2674,Z4524⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5454 u106 106),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1864,(R Z6674 u40 40),Z1864,Z1864⟩,(R u121 Z2961 121),Z4991⟩,⟨⟨Z917,(R (R (R Z5608 u32 32) u106 106) u107 107),Z917,Z917⟩,⟨(R u46 Z2147 46),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3427,(R (R Z5098 u20 20) u84 84)⟩,⟨⟨Z1369,(R Z5719 u107 107),Z1369,Z1369⟩,(R Z2451 u127 127),Z3883,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z5346 u32 32) u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1732,(R Z6020 u4 4),Z1732,Z1732⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z641,Z5481,Z641,Z641⟩,⟨Z1908,(R (R (R Z6764 u4 4) u16 16) u80 80),Z1908,Z1908⟩,(R u57 Z3034 57),(R (R Z5012 u106 106) u107 107)⟩,⟨⟨Z1058,(R (R Z5646 u32 32) u127 127),Z1058,Z1058⟩,⟨Z2247,(R Z7737 u28 28),Z2247,Z2247⟩,Z3579,(R (R (R Z5120 u20 20) u32 32) u84 84)⟩,⟨⟨(R u76 Z1439 76),(R Z5752 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2535 121),(R (R Z4136 u20 20) u84 84),(R (R Z5209 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R Z5375 u90 90) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z6236 u16 16) u80 80),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R Z2821 u120 120),(R Z4929 u22 22)⟩,⟨⟨(R u71 Z742 71),(R Z5523 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1966,(R (R Z6839 u4 4) u28 28),Z1966,Z1966⟩,Z3123,(R (R (R Z5059 u20 20) u22 22) u84 84)⟩,⟨⟨(R Z1123 u88 88),(R Z5668 u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2306,Z7792,Z2306,Z2306⟩,Z3756,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨⟨(R u126 Z1530 126),(R (R Z5773 u106 106) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2590,(R (R Z4170 u20 20) u84 84),(R (R Z5239 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5250 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1546 126),(R (R Z5782 u106 106) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2607,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R Z5383 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1813 u107 107),(R (R Z6324 u16 16) u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2836,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z5532 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1976 u110 110),(R (R Z6858 u4 4) u40 40),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z3197 126),(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107)⟩,⟨⟨(R Z1128 u88 88),(R Z5674 u107 107),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2334,(R Z7825 u40 40),Z2334,Z2334⟩,Z3783,(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5278 u22 22) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1605 u127 127),(R Z5812 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2656,(R Z4384 u106 106)⟩,⟨⟨(R u76 Z522 76),(R Z5436 u32 32),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1853,(R Z6548 u28 28),Z1853,Z1853⟩,(R u121 Z2950 121),Z4971⟩,⟨⟨Z864,(R Z5590 u32 32),Z864,Z864⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z7166 u40 40),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,(R u126 Z3306 126),(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨(R u121 Z1279 121),Z5700,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 (R u46 Z2367 46) 62),Z3859,(R (R (R Z5161 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5318 u90 90) u107 107),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u65 Z1700 65),(R Z5964 u4 4),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2694,(R Z4576 u106 106)⟩,⟨⟨Z599,(R Z5463 u127 127),Z599,Z599⟩,⟨Z1869,Z6690,Z1869,Z1869⟩,(R u126 (R u121 Z2996 121) 126),Z4996⟩,⟨⟨(R Z964 u84 84),(R (R Z5617 u32 32) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2194,(R (R (R Z7469 u16 16) u40 40) u80 80),Z2194,Z2194⟩,Z3503,(R (R Z5104 u20 20) u84 84)⟩,⟨⟨Z1378,Z5726,Z1378,Z1378⟩,Z2488,(R Z4056 u22 22),(R (R (R Z5182 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5355 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1750,(R (R Z6112 u16 16) u80 80),Z1750,Z1750⟩,Z2766,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z650,Z5504,Z650,Z650⟩,⟨Z1921,(R (R (R Z6784 u4 4) u16 16) u80 80),Z1921,Z1921⟩,Z3071,(R (R Z5020 u106 106) u127 127)⟩,⟨⟨Z1072,Z5655,Z1072,Z1072⟩,⟨Z2256,(R (R Z7754 u28 28) u40 40),Z2256,Z2256⟩,Z3613,(R (R (R (R Z5126 u20 20) u32 32) u84 84) u127 127)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),(R (R Z5759 u106 106) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2547 121),(R (R Z4146 u20 20) u84 84),(R Z5215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5258 u22 22) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R Z5790 u107 107),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩,Z2612,(R Z4196 u22 22)⟩,⟨⟨Z436,(R Z5398 u90 90),Z436,Z436⟩,⟨Z1818,(R (R Z6334 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2873 u120 120) u127 127),Z4952⟩,⟨⟨(R u1 Z823 1),(R Z5543 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R Z6865 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3203 126),(R (R (R Z5069 u20 20) u22 22) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z5681,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2344 u110 110),(R Z7843 u40 40),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3806,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5288 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1655 u80 80),(R Z5834 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2663,Z4496⟩,⟨⟨(R u76 Z581 76),(R (R Z5442 u32 32) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1857,(R Z6562 u28 28),Z1857,Z1857⟩,(R u121 Z2954 121),(R Z4979 u32 32)⟩,⟨⟨Z909,(R (R Z5598 u32 32) u106 106),Z909,Z909⟩,⟨(R u57 Z2095 57),(R Z7255 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5709 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2404,Z3863,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5328 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1706,(R (R Z5992 u4 4) u28 28),Z1706,Z1706⟩,(R (R Z2714 u84 84) u120 120),(R Z4590 u107 107)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5467 u106 106),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R (R (R Z6716 u4 4) u6 6) u16 16) u80 80),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z3021 57),(R Z5001 u127 127)⟩,⟨⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R (R (R Z5624 u32 32) u107 107) u127 127),(R (R (R Z1044 u5 5) u22 22) u23 23),(R (R (R Z1044 u5 5) u22 22) u23 23)⟩,⟨Z2210,(R (R (R Z7482 u16 16) u40 40) u80 80),Z2210,Z2210⟩,Z3522,(R (R Z5111 u20 20) u84 84)⟩,⟨⟨Z1389,(R Z5731 u127 127),Z1389,Z1389⟩,(R (R Z2504 u80 80) u110 110),Z4116,(R (R Z5188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5361 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1760 u106 106),Z6162,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2771,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨Z683,(R (R Z5512 u32 32) u107 107),Z683,Z683⟩,⟨Z1951,(R (R (R (R Z6788 u4 4) u16 16) u40 40) u80 80),Z1951,Z1951⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5035 u127 127)⟩,⟨⟨Z1107,Z5661,Z1107,Z1107⟩,⟨(R u76 Z2287 76),(R (R Z7762 u28 28) u40 40),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3647,(R (R Z5130 u20 20) u84 84)⟩,⟨⟨Z1487,(R Z5763 u106 106),Z1487,Z1487⟩,Z2560,(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z5225 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5267 u22 22) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1585,(R Z5796 u107 107),Z1585,Z1585⟩,Z2634,(R Z4248 u22 22)⟩,⟨⟨(R u76 Z477 76),Z5419,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1832,(R (R Z6348 u16 16) u80 80),Z1832,Z1832⟩,(R Z2877 u127 127),(R Z4956 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5565 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),(R Z6879 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R Z3210 u110 110) 126),(R (R (R (R Z5075 u20 20) u32 32) u84 84) u90 90)⟩,⟨⟨Z1235,(R Z5686 u127 127),Z1235,Z1235⟩,(R u62 (R u46 Z2351 46) 62),Z3828,(R (R (R Z5152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5297 u22 22) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z1663 1),(R Z5852 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2668,(R Z4514 u106 106)⟩,⟨⟨(R u76 Z588 76),Z5448,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1861,Z6622,Z1861,Z1861⟩,(R u121 Z2958 121),(R Z4986 u32 32)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5603 u32 32),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R (R (R Z7302 u16 16) u40 40) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z1358,(R Z5713 u106 106),Z1358,Z1358⟩,Z2431,Z3880,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5341 u32 32) u90 90),Z292,Z292⟩,⟨Z1724,(R Z6008 u4 4),Z1724,Z1724⟩,Z2732,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z632,(R Z5474 u107 107),Z632,Z632⟩,⟨Z1902,(R Z6756 u4 4),Z1902,Z1902⟩,(R u57 Z3031 57),Z5006⟩,⟨⟨Z1053,(R Z5636 u32 32),Z1053,Z1053⟩,⟨Z2243,(R Z7668 u40 40),Z2243,Z2243⟩,Z3568,(R (R (R (R Z5117 u20 20) u32 32) u84 84) u106 106)⟩,⟨⟨(R u76 Z1426 76),Z5741,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u57 Z2512 57),(R (R Z4130 u20 20) u84 84),(R (R (R Z5198 u22 22) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5372 u90 90) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,(R u126 Z2815 126),(R Z4925 u22 22)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5516 u32 32),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1960,(R Z6793 u4 4),Z1960,Z1960⟩,Z3119,(R Z5053 u127 127)⟩,⟨⟨Z1112,(R Z5665 u106 106),Z1112,Z1112⟩,⟨(R u46 Z2297 46),Z7772,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3713,(R (R Z5134 u20 20) u84 84)⟩,⟨⟨Z1497,(R Z5768 u106 106),Z1497,Z1497⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4164 u20 20) u84 84),(R (R Z5235 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5273 u22 22) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1601 u127 127),(R Z5803 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2646,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5432 u32 32),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1849,Z6386,Z1849,Z1849⟩,(R u57 Z2941 57),(R Z4966 u32 32)⟩,⟨⟨(R u65 Z853 65),(R Z5583 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2061,(R Z7135 u28 28),Z2061,Z2061⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R u57 Z1248 57),Z5693,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u46 Z2360 46) 62),Z3835,(R (R (R Z5157 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5314 u32 32) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1692 65),Z5864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 Z2677 56),Z4530⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5455 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1865,(R Z6676 u40 40),Z1865,Z1865⟩,(R u121 Z2962 121),(R Z4992 u106 106)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5609 u32 32) u106 106),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u46 Z2149 46),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3430,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1372,(R Z5720 u107 107),Z1372,Z1372⟩,(R (R Z2452 u107 107) u127 127),Z3884,(R (R (R Z5177 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z5351 u32 32) u90 90) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1736,(R Z6024 u4 4),Z1736,Z1736⟩,(R (R Z2743 u54 54) u61 61),(R (R (R Z4911 u20 20) u84 84) u106 106)⟩,⟨⟨Z644,Z5488,Z644,Z644⟩,⟨Z1911,(R (R (R Z6779 u4 4) u16 16) u80 80),Z1911,Z1911⟩,(R u121 Z3046 121),(R Z5013 u106 106)⟩,⟨⟨Z1060,(R Z5648 u32 32),Z1060,Z1060⟩,⟨Z2248,(R Z7740 u28 28),Z2248,Z2248⟩,Z3589,(R (R (R Z5121 u20 20) u32 32) u84 84)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z5753 u106 106) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2538 121),(R (R (R Z4138 u20 20) u32 32) u84 84),(R Z5210 u22 22)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5377 u90 90) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z6304 u16 16) u80 80),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,Z2825,(R Z4933 u22 22)⟩,⟨⟨(R u71 Z745 71),Z5524,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1969,(R (R (R Z6843 u4 4) u28 28) u40 40),Z1969,Z1969⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R (R Z5060 u20 20) u22 22) u32 32) u84 84)⟩,⟨⟨(R Z1124 u88 88),(R Z5670 u106 106),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2308,Z7793,Z2308,Z2308⟩,Z3775,(R (R (R Z5139 u20 20) u84 84) u107 107)⟩,⟨⟨(R u126 Z1535 126),(R Z5775 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2596,(R (R Z4172 u20 20) u84 84),(R (R Z5243 u22 22) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20118 ok20118)
