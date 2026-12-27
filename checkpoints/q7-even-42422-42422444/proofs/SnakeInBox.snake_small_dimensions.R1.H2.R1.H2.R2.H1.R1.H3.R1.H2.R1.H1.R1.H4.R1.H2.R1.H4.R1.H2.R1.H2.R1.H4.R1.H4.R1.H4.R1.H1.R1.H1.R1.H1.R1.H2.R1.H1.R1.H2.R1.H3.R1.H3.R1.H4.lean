import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39230 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026937269984591879) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 12482723892) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 139654620758136) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410180968632) (lf 101165136805910) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11611021453) (lf 8043681219631762702360) (lf 11611021453) (lf 11611021453)) (node (lf 35737416572945) (lf 8265060181606887161914) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321755) (lf 1130500273559961622) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 1044936280431722544) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 981886979388424232) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893935505438) (lf 954873079279550536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134604257418583777316) (lf 1130531061630828592) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3522881)) (node (node (lf 12819095703) (lf 8043618180232095678508) (lf 12819095703) (lf 12819095703)) (node (lf 15638077641) (lf 8486511196778003169364) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 8560081958509419560968) (lf 15906676909) (lf 15906676909)) (lf 3391869))) (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1008918473160097844) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1103475376321282056) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 8781397866791225835556) (lf 2105589) (lf 2105589))) (node (node (lf 1433745) (lf 8486457120597125791768) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 8412724206189379584058) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 1130514567479771162) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 130854232637528) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346069) (lf 1008918473160097832) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866527) (lf 125357748158536) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777123) (lf 138002265997386) (lf 131407277777123) (lf 131407277777123)) (lf 3391835)) (node (node (lf 2617548835) (lf 9371846803936382615596) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 139652204838996) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 5682263784414951669772) (lf 131407076245678) (lf 131407076245678)) (lf 83569997447179))) (node (node (node (lf 1220741) (lf 10200875032) (lf 1220741) (lf 1220741)) (node (lf 1062946280693907620) (lf 119853881704500) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728663) (lf 1103463281961631756) (lf 1728663) (lf 1728663)) (node (lf 1153061709118554334) (lf 8781695104366632828964) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 9731940489) (lf 1026904285038542872) (lf 9731940489) (lf 9731940489)) (node (lf 12819161239) (lf 8265060184905422045248) (lf 12819161239) (lf 12819161239)) (node (lf 14967070927) (lf 1130534359360454692) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 50031738740763) (lf 123152416636968) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248559281) (lf 9371900864724097204300) (lf 17248559281) (lf 17248559281)) (node (lf 66527500754985) (lf 5460866824533992112136) (lf 66527500754985) (lf 66527500754985)) (lf 3391845)) (node (node (lf 55528357437477) (lf 9371900847131911159852) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906513101) (lf 1144034160576118874) (lf 15906513101) (lf 15906513101)) (node (lf 679987) (lf 828753600296828940) (lf 679987) (lf 679987)) (lf 11543863340))) (node (node (node (lf 109960827576452) (lf 981868287690702872) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 1144040757645852724) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905947) (lf 1130488178797658132) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 1044926379995103270) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 1008900880973791272) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 1026926275271098432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305041) (lf 1130507971483648042) (lf 15101305041) (lf 15101305041)) (lf 3473717)) (node (node (lf 1810573) (lf 17046683688) (lf 1810573) (lf 1810573)) (node (lf 125358017413252) (lf 126457528238156) (lf 125358017413252) (lf 125358017413252)) (node (lf 136355080077512) (lf 828752500516749320) (lf 136355080077512) (lf 136355080077512)) (lf 3285391)) (node (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972619) (lf 139653010145376) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 6493992585651732906004) (lf 2040053) (lf 2040053)) (lf 1144016569262653498)))) (node (node (node (node (lf 548871) (lf 14228217940) (lf 548871) (lf 548871)) (node (lf 90067113590792198824411146) (lf 12885426228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322191048) (lf 134705744666728) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007707) (lf 8191291199919214952470) (lf 1007707) (lf 1007707))) (node (node (lf 13758734477) (lf 109961363914776) (lf 13758734477) (lf 13758734477)) (node (lf 11215908654132681310224) (lf 9150503897146556252218) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321741) (lf 1130514567211335702) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 1044931877553242160) (lf 3244303) (lf 3244303))) (node (node (lf 10256524826167014998022) (lf 12482723880) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405487) (lf 8265123239698251857992) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789605) (lf 138002669437008) (lf 15369789605) (lf 15369789605)) (lf 3457357)) (node (node (lf 1843359) (lf 9371783753541599313964) (lf 1843359) (lf 1843359)) (node (lf 14027399305) (lf 9371954912317672259668) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324327) (lf 999900281473581064) (lf 69826438324327) (lf 69826438324327)) (lf 3506557))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1144026463994478644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 134702523547656) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 8560054952304818077732) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 9371900836136794882072) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703188) (lf 125356808634426) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825364451359) (lf 1130531060154433562) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293467) (lf 1044939574134636606) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275853262856) (lf 1008922871206674472) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 13422641224) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 1071967769841221706) (lf 131407277777063) (lf 131407277777063)) (lf 3211615)) (node (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 119860593516682) (lf 1008926170412744794) (lf 119860593516682) (lf 119860593516682)) (node (lf 974965) (lf 6493920523659648335884) (lf 974965) (lf 974965)) (lf 94567328481320))) (node (node (node (lf 319495) (lf 7822194189957278826520) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1026943867054456884) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 1130493675819008012) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555359906676926) (lf 792724799788285990) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1187977) (lf 9371981900930087698456) (lf 1187977) (lf 1187977)) (node (lf 104465954029718) (lf 9150503900445091135552) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202699612319) (lf 134702523793446) (lf 140202699612319) (lf 140202699612319)) (lf 3309867)) (node (node (lf 85232590957989897410068490) (lf 1035953265466703912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867593) (lf 981896876067078220) (lf 14295867593) (lf 14295867593)) (node (lf 57731139051561) (lf 6493920521460625080328) (lf 57731139051561) (lf 57731139051561)) (lf 3539301)) (node (node (lf 125905692565667) (lf 981879283881033772) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8560054939110678544396) (lf 2007219) (lf 2007219)) (lf 125353654517812))) (node (node (node (lf 106507) (lf 10200973336) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 16643981364) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357895706) (lf 1130500273425743892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3449251) (lf 792726998811541546) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 1116987273641295912) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 12885770304) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 4228112411) (lf 918828887084269612) (lf 4228112411) (lf 4228112411)) (node (lf 15503843529) (lf 1144026463994724428) (lf 15503843529) (lf 15503843529)) (node (lf 109412288176133265261609034) (lf 8781388844198808289288) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359091)) (node (node (lf 126455515504802) (lf 9150620983040286703660) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040845519) (lf 15301689444) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 747678907909849108) (lf 8121147495) (lf 8121147495)) (lf 1026930675532202056)))) (node (node (node (node (lf 548883) (lf 119856096428122) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 1008916274136809524) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322158224) (lf 1130484879457419272) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056379) (lf 936849887898239002) (lf 2056379) (lf 2056379))) (node (node (lf 253963) (lf 8412634115505134338072) (lf 253963) (lf 253963)) (node (lf 105564995961004) (lf 116560715481146) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853197) (lf 1103509462121775126) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 1044939579503476798) (lf 3227925) (lf 3227925))) (node (node (lf 10268893331) (lf 1026926274868150312) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 9371927884122838220872) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 138004682702958) (lf 15906676901) (lf 15906676901)) (lf 3342673)) (node (node (lf 1843353) (lf 105564659515436) (lf 1843353) (lf 1843353)) (node (lf 58829979623499) (lf 9371972926716181774420) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538450182190) (lf 8560145008904202862600) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 136348770959466) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1035944469373550644) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 1130514566271811592) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826975227999) (lf 792723700276658212) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 927837191354318986) (lf 119856968712216) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12416606375) (lf 1144016568390074426) (lf 12416606375) (lf 12416606375)) (node (lf 12913288357382577569822) (lf 1103478676735262756) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 1071984262045827160) (lf 3162407) (lf 3162407))) (node (node (lf 10268893321) (lf 1117009263874179112) (lf 10268893321) (lf 10268893321)) (node (lf 106115691389105) (lf 9372062992111659581512) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 1130534362313244752) (lf 15504007335) (lf 15504007335)) (lf 3342687)) (node (node (lf 12013854883) (lf 9371864818334892130348) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 8486529214475047567450) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947)) (lf 9329000488))) (node (node (node (lf 40134926082057) (lf 8486276976612030644248) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 1117015860944044084) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 138001058463756) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018081) (lf 909828290939273254) (lf 17249018081) (lf 17249018081))) (node (node (lf 1712273) (lf 136349643374616) (lf 1712273) (lf 1712273)) (node (lf 16711622809) (lf 9150539929242110165056) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 14698111123) (lf 1144039658134208552) (lf 14698111123) (lf 14698111123)) (node (lf 14295834757) (lf 8412724216084984234060) (lf 14295834757) (lf 14295834757)) (node (lf 128108608659657) (lf 8559955857719852957704) (lf 128108608659657) (lf 128108608659657)) (lf 3342697)) (node (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 9371972933313251541088) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 936849886958714892) (lf 1859795) (lf 1859795)) (lf 139647305891892))) (node (node (node (lf 1155211) (lf 102264782405656) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 1130525562193559572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 1071957877793341482) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 119852807651368) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126002723126591642) (lf 7822338331533634011208) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789603) (lf 138001058758704) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 6375858207) (lf 1026915279751774252) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 8265123246295321624660) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 747672310840082440) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 26940786663433) (lf 1144008871808679980) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 139653278580836) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 855765298966937620) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 981896878281670732)))) (node (node (node (node (lf 1204357) (lf 1144034161448697946) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 1117002666804314164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586627) (lf 1103472077786349576) (lf 6107586627) (lf 6107586627)) (node (lf 1711434936395595868) (lf 6494001601647080685604) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 647215) (lf 9371864807339775852568) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 981886980462428218) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 1130496975293464602) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 999913478834339920) (lf 3293463) (lf 3293463))) (node (node (lf 1237139) (lf 109958276907048) (lf 1237139) (lf 1237139)) (node (lf 12819325103) (lf 123158724870216) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365607) (lf 1130525565012131902) (lf 61029808365607) (lf 61029808365607)) (lf 3473749)) (node (node (lf 15100747921) (lf 8043681230626878980140) (lf 15100747921) (lf 15100747921)) (node (lf 99740291179273090748661770) (lf 14227947604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 1044909887320686600) (lf 140203773452495) (lf 140203773452495)) (lf 900803497686532120))) (node (node (node (lf 10000375941) (lf 83566373699608) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 1144030862041055284) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916693) (lf 1130525561388253192) (lf 14295916693) (lf 14295916693)) (node (lf 14093884496544902398014) (lf 101166076330020) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5435957261) (lf 8486511163792654336024) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 8265042170506912530496) (lf 12416508055) (lf 12416508055)) (node (lf 15101321423) (lf 1130507971080994852) (lf 15101321423) (lf 15101321423)) (lf 3309863)) (node (node (lf 12416393365) (lf 14630469672) (lf 12416393365) (lf 12416393365)) (node (lf 17248559295) (lf 8486457149184428113996) (lf 17248559295) (lf 17248559295)) (node (lf 66527500755045) (lf 138004682096728) (lf 66527500755045) (lf 66527500755045)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 8486457131592242069548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323595) (lf 126458467762266) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007699) (lf 8781316788803793485836) (lf 1007699) (lf 1007699)) (lf 1008900883859898412))) (node (node (node (lf 79791760605869319544422404) (lf 9371720692151699734552) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228243495) (lf 1117018059967332404) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 1130525561656688652) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 1044936279760633894) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 864785690750451752) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 119859653066816) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457348688) (lf 1103509463195516966) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309873)) (node (node (lf 1269901) (lf 868392) (lf 1269901) (lf 1269901)) (node (lf 15369609349) (lf 9150593979034708475980) (lf 15369609349) (lf 15369609349)) (node (lf 136355080093924) (lf 828744803935240200) (lf 136355080093924) (lf 136355080093924)) (lf 3457387)) (node (node (lf 1368103) (lf 9150593961442522431532) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 15033253984) (lf 1712335) (lf 1712335)) (node (lf 991349) (lf 6493929535256949604372) (lf 991349) (lf 991349)) (lf 1035930178205564986))) (node (node (node (lf 1155085) (lf 864774698452910104) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 8265042167208377647162) (lf 35737416622125) (lf 35737416622125)) (node (lf 9224371956933029609626) (lf 1130488178931875862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 909828291610361904) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 136347495333928) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956079) (lf 8043735289215570313288) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604257418583777378) (lf 96765278355504) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3408193)) (node (node (lf 1826975) (lf 1144008871808237612) (lf 1826975) (lf 1826975)) (node (lf 57730333745161) (lf 119860995244116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 828759097586614280) (lf 7315693645) (lf 7315693645)) (lf 3539321)) (node (node (lf 57727649128485) (lf 954865381221548084) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502259728) (lf 9372063008604333998182) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956185273) (lf 828753600967917590) (lf 141303956185273) (lf 141303956185273)) (lf 13690830855))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591883) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 981890277923356724) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724066449) (lf 138000521404464) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056315) (lf 1044936278686892054) (lf 2056315) (lf 2056315))) (node (node (lf 13758505101) (lf 8265042148516679974936) (lf 13758505101) (lf 13758505101)) (node (lf 91880723694654925561987088) (lf 8486421110491804434490) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869909) (lf 134702523662358) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 1071957878195994672) (lf 3326221) (lf 3326221))) (node (node (lf 954846693886673028) (lf 1008908577555300392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11732696719620923834398) (lf 116561655005256) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15638241507) (lf 1130534360165761072) (lf 15638241507) (lf 15638241507)) (lf 3547567)) (node (node (lf 14966841503) (lf 8412553061706957799468) (lf 14966841503) (lf 14966841503)) (node (lf 14027399305) (lf 1008922871877861460) (lf 14027399305) (lf 14027399305)) (node (lf 15906480301) (lf 8781442887394336833544) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 89070240874628) (lf 15301959780) (lf 89070240874628) (lf 89070240874628)) (node (lf 26941055131685) (lf 112157300195380) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 1130496974085505032) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 828755800930730020) (lf 2105581) (lf 2105581))) (node (node (lf 1695889) (lf 954846691000483864) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 123157785346106) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701915) (lf 1130517866014703642) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 1044957171689521246) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346057) (lf 112157300195368) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325167) (lf 9150611991234194735176) (lf 17114325167) (lf 17114325167)) (node (lf 15638257891) (lf 1130525565817438282) (lf 15638257891) (lf 15638257891)) (lf 3440987)) (node (node (lf 2885984291) (lf 7822338316140471222316) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532298) (lf 9372062998708729348180) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654017433774) (lf 6051198665889813790732) (lf 139654017433774) (lf 139654017433774)) (lf 83572212711448))) (node (node (node (lf 1351813) (lf 774702702281457688) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907596) (lf 14630469684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1826967) (lf 1130484879725854732) (lf 1826967) (lf 1826967)) (node (lf 1153061709118554302) (lf 828755801064947750) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1187981) (lf 125354526933016) (lf 1187981) (lf 1187981)) (node (lf 104465954128038) (lf 8412634137495366893632) (lf 104465954128038) (lf 104465954128038)) (node (lf 17114587355) (lf 1130496976098770982) (lf 17114587355) (lf 17114587355)) (lf 3195179)) (node (node (lf 10404224882845061103626) (lf 15033172008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1153027620231119024) (lf 8265123241897275113548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273269289) (lf 828739306377019400) (lf 57731273269289) (lf 57731273269289)) (lf 3424613)) (node (node (lf 55528894308389) (lf 8265123224305089069100) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027432077) (lf 136354072559706) (lf 14027432077) (lf 14027432077)) (node (lf 111830139851395718072385586) (lf 828755799320117260) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116987274916986924))) (node (node (node (lf 109961364447364) (lf 1008889885857579032) (lf 109961364447364) (lf 109961364447364)) (node (lf 12819243183) (lf 868404) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 1130493676355878932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 1035922479140667432) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 125357211287616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248821457) (lf 1130514568553513002) (lf 17248821457) (lf 17248821457)) (lf 3506485)) (node (node (lf 120956615032972) (lf 837764092583641132) (lf 120956615032972) (lf 120956615032972)) (node (lf 125358554284164) (lf 9150621000632472748108) (lf 125358554284164) (lf 125358554284164)) (node (lf 61030211084363) (lf 7674584199774221926408) (lf 61030211084363) (lf 61030211084363)) (lf 3309935)) (node (node (lf 11745419427) (lf 9150611975841031946284) (lf 11745419427) (lf 11745419427)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 738671708655091732) (lf 2007269) (lf 2007269)) (lf 1026926277485690944)))) (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 918844280247222324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8265082710607389065360) (lf 138004682154094) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007675) (lf 1044917583902081046) (lf 1007675) (lf 1007675))) (node (node (lf 7527046280383705464964) (lf 9150485864056349065240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 8265096210403906191418) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820749) (lf 1130517865746268182) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 1071953475720118320) (lf 3260687) (lf 3260687))) (node (node (lf 1252013892092182534) (lf 1116994970222805032) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 106115691405471) (lf 981894677043822664) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906709733) (lf 138003608961118) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 15100797081) (lf 8043645201829859950636) (lf 15100797081) (lf 15100797081)) (node (lf 15638012041) (lf 1026937270387376212) (lf 15638012041) (lf 15638012041)) (node (lf 61030076833871) (lf 1044936277747367944) (lf 61030076833871) (lf 61030076833871)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 15436177510) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 981901273039798324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076821) (lf 138001058430984) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941725) (lf 828759099465662500) (lf 1941725) (lf 1941725))) (node (node (lf 1433759) (lf 8265123213309972791320) (lf 1433759) (lf 1433759)) (node (lf 11363716796102272647188) (lf 126456320278586) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913153249393756454942) (lf 1130534358689366042) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 1044946171204403274) (lf 3326235) (lf 3326235))) (node (node (lf 1261056275853246472) (lf 1026937269984591912) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 1144024264971468872) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257831) (lf 1130534361910591562) (lf 15638257831) (lf 15638257831)) (lf 3277151)) (node (node (lf 12013838499) (lf 918828889097732140) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 123159932829786) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 828743704692031500) (lf 958563) (lf 958563)) (lf 9328558120))) (node (node (node (lf 1122313) (lf 8043555118842196099096) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1035951066443415604) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 1130494775330652172) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067257) (lf 8560081975002093977638) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456905) (lf 10201415704) (lf 11879456905) (lf 11879456905)) (node (lf 104465551376534) (lf 8265096213702441074752) (lf 104465551376534) (lf 104465551376534)) (node (lf 17114587343) (lf 138001058676774) (lf 17114587343) (lf 17114587343)) (lf 3391789)) (node (node (lf 10671579283) (lf 125351439925288) (lf 10671579283) (lf 10671579283)) (node (lf 15369609417) (lf 119860458373196) (lf 15369609417) (lf 15369609417)) (node (lf 66527500509225) (lf 828743704423596040) (lf 66527500509225) (lf 66527500509225)) (lf 3359079)) (node (node (lf 125905692565637) (lf 119858310889516) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1026943867457142880) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 7010555458514021908492) (lf 2056419) (lf 2056419)) (lf 126453166161972))) (node (node (node (lf 221195) (lf 7822257240352062128152) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 17046683700) (lf 16040452267) (lf 16040452267)) (node (lf 104576584816600607743361050) (lf 1130507970007253012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 8560081977201117233194) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1144008871808172072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 1116998268758081600) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 1103509463463952426) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 6375596059) (lf 954857684640104492) (lf 6375596059) (lf 6375596059)) (node (lf 1892553) (lf 136353133035596) (lf 1892553) (lf 1892553)) (node (lf 109412288176133265261609002) (lf 6494001586253917896712) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3252619)) (node (node (lf 26940786663461) (lf 9371981911925203976236) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 1117018059967381604) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 792714904183635988) (lf 8523800679) (lf 8523800679)) (lf 109960491778120)))) (node (node (node (node (lf 548899) (lf 14630871130) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 1035937872303685684) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229187940496) (lf 1130485978969063432) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007725) (lf 101165405241370) (lf 1007725) (lf 1007725))) (node (node (lf 253959) (lf 918817893981454360) (lf 253959) (lf 253959)) (node (lf 97318457409680) (lf 9150539925943575281722) (lf 97318457409680) (lf 97318457409680)) (node (lf 1810651) (lf 1130534358420930582) (lf 1810651) (lf 1810651)) (node (lf 3162391) (lf 936859785516154954) (lf 3162391) (lf 3162391))) (node (node (lf 10268893331) (lf 12885426216) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 8412724213885960978504) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 1130514569895690302) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375445)) (node (node (lf 1581201) (lf 9150449846254446313516) (lf 1581201) (lf 1581201)) (node (lf 58829979639883) (lf 1035944469642133588) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 936823495189987336) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 139647305891946) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 116555346772020) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308438262509879316) (lf 1130517864806744072) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826438225983) (lf 8560081973902582349860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 9150566928849641881624) (lf 1187857) (lf 1187857)) (node (lf 12416606359) (lf 136351925076026) (lf 12416606359) (lf 12416606359)) (node (lf 15101321435) (lf 792723702625468452) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 12416393367) (lf 1144030862041055272) (lf 12416393367) (lf 12416393367)) (node (lf 12953575609) (lf 8043735291414593568844) (lf 12953575609) (lf 12953575609)) (node (lf 16040911015) (lf 138003608223832) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 15235080355) (lf 8043735273822407524396) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285802504266) (lf 1026940568922259546) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 974931) (lf 666609716570521612) (lf 974931) (lf 974931)) (lf 1138728))) (node (node (node (lf 79790579942186610048679940) (lf 774702705905336344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1144037459110920244) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 1130507969470382092) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 936849888703545382) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 139648178307096) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184537) (lf 8265123235300205346880) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018385) (lf 91267720216614) (lf 53332690018385) (lf 53332690018385)) (lf 3178801)) (node (node (lf 14698373275) (lf 126450951569448) (lf 14698373275) (lf 14698373275)) (node (lf 15369576581) (lf 8486511192379956658252) (lf 15369576581) (lf 15369576581)) (node (lf 136904835915977) (lf 6051207670890045292552) (lf 136904835915977) (lf 136904835915977)) (lf 3359083)) (node (node (lf 125355399856260) (lf 8486511174787770613804) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 126458870415456) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1044936278015803404) (lf 1859763) (lf 1859763)) (lf 918836587893719098))) (node (node (node (lf 1269899) (lf 9371783742546483036184) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 9150449853951027707962) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245001371) (lf 1103509461987557396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 909820589123387434) (lf 3227913) (lf 3227913))) (node (node (lf 10182836929063844724740) (lf 123151745187880) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 8265060189303468556360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504007331) (lf 1130507971886301232) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 1302683) (lf 94565113954348) (lf 1302683) (lf 1302683)) (node (lf 57730333810761) (lf 8412697198885266473044) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742821) (lf 8560036922513145774088) (lf 7315742821) (lf 7315742821)) (lf 3449251)) (node (node (lf 57727649128487) (lf 136350985551916) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553310987325458780586000) (lf 15435907174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 936830092259754004) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335429) (lf 1035951068926492768) (lf 1335429) (lf 1335429)) (node (lf 837765199746654346) (lf 1144024264971190324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107586579) (lf 1130493675550572552) (lf 6107586579) (lf 6107586579)) (node (lf 2105595) (lf 828753601907441700) (lf 2105595) (lf 2105595))) (node (node (lf 81605370723245044590002182) (lf 8043735262827291246616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 1130500273828397082) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 1044949475108126800) (lf 3408153) (lf 3408153))) (node (node (lf 1302679) (lf 13422362664) (lf 1302679) (lf 1302679)) (node (lf 12819325087) (lf 9150593976835685220424) (lf 12819325087) (lf 12819325087)) (node (lf 65428391780391) (lf 1130531062570352702) (lf 65428391780391) (lf 65428391780391)) (lf 3490133)) (node (node (lf 15101075601) (lf 8265042159511796252716) (lf 15101075601) (lf 15101075601)) (node (lf 99740291233317385855918090) (lf 1117009263874359380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452463) (lf 1071931485487562760) (lf 140203773452463) (lf 140203773452463)) (lf 981868290979348504))) (node (node (node (lf 11074117765) (lf 837753097467265048) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1008926169741606964) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 1103509461182251016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544365527102) (lf 1044936279626416164) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473609) (lf 1008889886529028120) (lf 3288473609) (lf 3288473609)) (node (lf 12819259559) (lf 109964048269376) (lf 12819259559) (lf 12819259559)) (node (lf 17114603743) (lf 1130514568150859812) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 12416393353) (lf 1144034160575987752) (lf 12416393353) (lf 12416393353)) (node (lf 12953526449) (lf 954875278302806092) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498697) (lf 1130534363252768862) (lf 57731273498697) (lf 57731273498697)) (lf 3514795)) (node (node (lf 1351717) (lf 954857686116761644) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 9150621008329054142554) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 7010501415318493364236) (lf 1007667) (lf 1007667)) (lf 1026915282369413164))) (node (node (node (lf 79791760605869320014209030) (lf 900803493190074392) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 1144039658134208564) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 1103509461450686476) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 900814488306286632) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150566950839874437184) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401323098192) (lf 1130534359494672422) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375413)) (node (node (lf 10403094669) (lf 136347495776296) (lf 10403094669) (lf 10403094669)) (node (lf 15369674885) (lf 9371954907919625748556) (lf 15369674885) (lf 15369674885)) (node (lf 128108541542600) (lf 7010438362724686807048) (lf 128108541542600) (lf 128108541542600)) (lf 3539307)) (node (node (lf 10846892702916925472774) (lf 9371954890327439704108) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14966989007) (lf 1117015860944126048) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 828744804740546580) (lf 958565) (lf 958565)) (lf 102263910383674))) (node (node (node (lf 9887652990688889487364) (lf 105563317338136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 109963645616186) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224362949183415074970) (lf 1130493676490096662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 936849889374634032) (lf 3178765) (lf 3178765))) (node (node (lf 10268876933) (lf 139646432870440) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956063) (lf 8265096218100487585864) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280612) (lf 138000521166896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 10671579287) (lf 7379535393577343860780) (lf 10671579287) (lf 10671579287)) (node (lf 1712329) (lf 9150566961834990714964) (lf 1712329) (lf 1712329)) (node (lf 7315693613) (lf 7010555456314998652936) (lf 7315693613) (lf 7315693613)) (lf 3187075)) (node (node (lf 57727112224777) (lf 981886979388424244) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858317001) (lf 16643981418) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200461544) (lf 747680007421476886) (lf 140754200461544) (lf 140754200461544)) (lf 13691347020))))) (node (node (node (node (node (lf 286725) (lf 116557561544788) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 1026926274868150324) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556881) (lf 138001460928574) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040507) (lf 855766398478565398) (lf 1040507) (lf 1040507))) (node (node (lf 11610988677) (lf 8412616101106624823320) (lf 11610988677) (lf 11610988677)) (node (lf 11215841098488869093392) (lf 918836585679126586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869901) (lf 138001058545686) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 8560145030894435418160) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1026922976333217832) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 9150539933640156676168) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15906676963) (lf 138001461477438) (lf 15906676963) (lf 15906676963)) (lf 3162443)) (node (node (lf 1302681) (lf 837764095804915756) (lf 1302681) (lf 1302681)) (node (lf 15638012041) (lf 123159530176596) (lf 15638012041) (lf 15638012041)) (node (lf 130307430383788) (lf 936849886690279432) (lf 130307430383788) (lf 130307430383788)) (lf 3441021))) (node (node (node (lf 1089541) (lf 1144039659006836836) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 13690830900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 1103478674856214536) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 7010528450110397169700) (lf 2105565) (lf 2105565))) (node (node (lf 1302667) (lf 116558433779736) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 9150593969139103825978) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701855) (lf 137999044771866) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 1071984267011932264) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 13690830888) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325151) (lf 126457259802696) (lf 17114325151) (lf 17114325151)) (node (lf 128108608643239) (lf 1103509465611436106) (lf 128108608643239) (lf 128108608643239)) (lf 3473755)) (node (node (lf 2886000675) (lf 8043699245025388494892) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 8412724223781565628506) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 6124985642184786214924) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94560953106439))) (node (node (node (lf 73735) (lf 7084324427007554584600) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 1117012562409111604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14899888278) (lf 1130485979237498892) (lf 14899888278) (lf 14899888278)) (node (lf 1153061709118423230) (lf 828759099599880230) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11879456909) (lf 9371972893730832941080) (lf 11879456909) (lf 11879456909)) (node (lf 104465954128022) (lf 918839884214009920) (lf 104465954128022) (lf 104465954128022)) (node (lf 14967070879) (lf 1103478676869480486) (lf 14967070879) (lf 14967070879)) (lf 3244331)) (node (node (lf 10404368998033136959498) (lf 1117015860944044072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5570650179) (lf 8412697194487219961932) (lf 5570650179) (lf 5570650179)) (node (lf 66527500738633) (lf 6051198663690790535176) (lf 66527500738633) (lf 66527500738633)) (lf 3457381)) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 139652607492186) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 7010528436916257636364) (lf 2056437) (lf 2056437)) (lf 102263909990452))) (node (node (node (lf 109961364504713) (lf 1026904284635496472) (lf 109961364504713) (lf 109961364504713)) (node (lf 16040468655) (lf 136347495776308) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825608357357961290) (lf 1130494775867523092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3350935) (lf 828759099868315690) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 94565113888808) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 9371972915721065496640) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564942032) (lf 1130517867088445482) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522869)) (node (node (lf 1302559) (lf 864785690750517292) (lf 1302559) (lf 1302559)) (node (lf 125358554316932) (lf 13691076684) (lf 125358554316932) (lf 125358554316932)) (node (lf 61030211084331) (lf 738665111585325064) (lf 61030211084331) (lf 61030211084331)) (lf 3342703)) (node (node (lf 15503515811) (lf 9371972904725949218860) (lf 15503515811) (lf 15503515811)) (node (lf 1827023) (lf 126459138850916) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 6494001592850987663380) (lf 2007253) (lf 2007253)) (lf 981894679258415176)))) (node (node (node (node (lf 286731) (lf 1008926172627337306) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 954873077803057204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 941365585509941392) (lf 1103458883646619656) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089211) (lf 828753601236353050) (lf 2089211) (lf 2089211))) (node (node (lf 253969) (lf 9371846792941266337816) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 8412670162993851039802) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305051) (lf 137998776336406) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 8781695110963702595632) (lf 3293455) (lf 3293455))) (node (node (lf 1252017190694215686) (lf 1144016568389681192) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 140200686117051) (lf 119860189937736) (lf 140200686117051) (lf 140200686117051)) (node (lf 130307766132901) (lf 134705745166440) (lf 130307766132901) (lf 130307766132901)) (lf 3178833)) (node (node (lf 1253521) (lf 8412580083304722071596) (lf 1253521) (lf 1253521)) (node (lf 1663051) (lf 125358553464916) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1071957875511640072) (lf 69826438324303) (lf 69826438324303)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 1144040758518464614) (lf 1409392645) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 1008922871206674484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262711230546) (lf 1103486371437723656) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153058959936815324) (lf 7010555471708161441828) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1695903) (lf 8412697165899917639704) (lf 1695903) (lf 1695903)) (node (lf 1387172460461588500) (lf 12483117114) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 105785658228184424664121374) (lf 1130494776941264932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227941) (lf 1044949469739286608) (lf 3227941) (lf 3227941))) (node (node (lf 10268893333) (lf 1035944469373550632) (lf 10268893333) (lf 10268893333)) (node (lf 21475369022) (lf 136352864600136) (lf 21475369022) (lf 21475369022)) (node (lf 16040911075) (lf 1130525566220091472) (lf 16040911075) (lf 16040911075)) (lf 3293535)) (node (node (lf 15235063971) (lf 112161729380396) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140427) (lf 9150593986731289870426) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 7010429357724455305228) (lf 958547) (lf 958547)) (lf 125353654517800))) (node (node (node (lf 22541666230281) (lf 8264916047727113371672) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719399) (lf 123152416636980) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 1130496974353940492) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249067233) (lf 8781442903887011250214) (lf 17249067233) (lf 17249067233))) (node (node (lf 14026940553) (lf 1116976278525526040) (lf 14026940553) (lf 14026940553)) (node (lf 12953526425) (lf 8412670166292385923136) (lf 12953526425) (lf 12953526425)) (node (lf 17114587295) (lf 1130507971215212582) (lf 17114587295) (lf 17114587295)) (lf 3440941)) (node (node (lf 12550660251) (lf 15301640232) (lf 12550660251) (lf 12550660251)) (node (lf 13758963845) (lf 9150566957436944203852) (lf 13758963845) (lf 13758963845)) (node (lf 13282196222757367775272) (lf 7010429355525432049672) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408231)) (node (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 125359358771296) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 792710506137124876) (lf 2056403) (lf 2056403)) (lf 1138740))) (node (node (node (lf 352267) (lf 8264979098121896673304) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 1144050653250650164) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825607806998102042) (lf 1130514567077117972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 101166478983210) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 105557411659816) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 136352327729216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 1130531061228175402) (lf 7181492323) (lf 7181492323)) (lf 3211583)) (node (node (lf 4228112407) (lf 981879282806980652) (lf 4228112407) (lf 4228112407)) (node (lf 1892559) (lf 139651667968076) (lf 1892559) (lf 1892559)) (node (lf 109412288176133265261412394) (lf 828753600028393480) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375481)) (node (node (lf 22542605918217) (lf 11543593004) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523156041) (lf 1144039658134257764) (lf 44535523156041) (lf 44535523156041)) (node (lf 2039929) (lf 936849887495585812) (lf 2039929) (lf 2039929)) (lf 13422911560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012563684425818) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 109958276907060) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 1103466580228128776) (lf 1728595) (lf 1728595)) (node (lf 1007709) (lf 1044936278955327514) (lf 1007709) (lf 1007709))) (node (node (lf 385055) (lf 112160387203096) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 9371900854828492554298) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305045) (lf 1130493676758532122) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 1044946176573243466) (lf 3227927) (lf 3227927))) (node (node (lf 1253527) (lf 954873077803057192) (lf 1253527) (lf 1253527)) (node (lf 140200686117039) (lf 8486511190180933402696) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 1130517868430622782) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 1843345) (lf 7527172396562072010796) (lf 1843345) (lf 1843345)) (node (lf 58829979607107) (lf 126458065109076) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538449985582) (lf 8191291192222633558024) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 14227767348) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230484) (lf 74775045799944) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 14093884496544902529118) (lf 8781442902787499622436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1140957193) (lf 9371927857734559154200) (lf 1140957193) (lf 1140957193)) (node (lf 12819308711) (lf 139650460008506) (lf 12819308711) (lf 12819308711)) (node (lf 123710025195727) (lf 1130500274499485732) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 101715094462601) (lf 1008926169741606952) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575601) (lf 8265096220299510841420) (lf 12953575601) (lf 12953575601)) (node (lf 1071984270166999206) (lf 134705744511064) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408225)) (node (node (lf 12013887651) (lf 8265096202707324796972) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285601153036) (lf 125358956118106) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974899) (lf 8191020978444014092300) (lf 974899) (lf 974899)) (lf 94567328546860))) (node (node (node (lf 79791760533807327459983364) (lf 94568200896536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 125351439925300) (lf 4228243499) (lf 4228243499)) (node (lf 53332287234073) (lf 1130514566540247052) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 101166210547750) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 9372062965723380514840) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 8412697187890150195264) (lf 136352328261784) (lf 136352328261784)) (node (lf 12986944728738600517712) (lf 137999850078246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569)) (node (node (lf 8043618172539877081226) (lf 15435874344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369674957) (lf 1008918473831350348) (lf 15369674957) (lf 15369674957)) (node (lf 136904835899593) (lf 6124994647185017716744) (lf 136904835899593) (lf 136904835899593)) (lf 3391851)) (node (node (lf 1026915284114751620) (lf 1008900881645305900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 9150621011627589025888) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1044912086343942156) (lf 1728691) (lf 1728691)) (lf 981886982677020730))) (node (node (node (lf 1400971) (lf 7527136356769936703512) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 1130531059751780372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 999892582073565226) (lf 3260681) (lf 3260681))) (node (node (lf 10268876947) (lf 125351036878888) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 126459139874978) (lf 1130514568956166192) (lf 126459139874978) (lf 126459139874978)) (lf 3350935)) (node (node (lf 1302679) (lf 11543150636) (lf 1302679) (lf 1302679)) (node (lf 48933703852041) (lf 8486484175180238897236) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 8781397851398063046664) (lf 7315742797) (lf 7315742797)) (lf 3473785)) (node (node (lf 57727112241161) (lf 139649520484396) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396576851988690042896) (lf 136354877866086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 8191291198819703324692) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1035940073810214988)))) (node (node (node (node (lf 1204363) (lf 125353654567012) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 954875276826345524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1745107) (lf 1103473177297993736) (lf 1745107) (lf 1745107)) (node (lf 2056429) (lf 747687704002871332) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 8265096191712208519192) (lf 1187979) (lf 1187979)) (node (lf 1532083) (lf 9150566947541339553850) (lf 1532083) (lf 1532083)) (node (lf 1810645) (lf 138001058578458) (lf 1810645) (lf 1810645)) (node (lf 3424537) (lf 1071971072872398928) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 1117002666804314152) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 9371954905720602493000) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012188368994) (lf 1130534361105285182) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539285)) (node (node (lf 1008911880251703440) (lf 109962706092076) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 99740291233317385788735498) (lf 1144030862041235540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017630414) (lf 8781695088973470040072) (lf 139654017630414) (lf 139654017630414)) (lf 1008889888743620632))) (node (node (node (lf 1155205) (lf 1026904284635398168) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 1026940568519524404) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827027) (lf 1130531058946473992) (lf 1827027) (lf 1827027)) (node (lf 141304358756543) (lf 1071957877390688292) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (node (lf 12819259543) (lf 9150485886046581620800) (lf 12819259543) (lf 12819259543)) (node (lf 15101321375) (lf 1130525563267301412) (lf 15101321375) (lf 15101321375)) (lf 3424553)) (node (node (lf 828746454143238280) (lf 1026943867054456872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197695665) (lf 116561923440716) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498665) (lf 1103512766159634536) (lf 57731273498665) (lf 57731273498665)) (lf 3539297)) (node (node (lf 29139809902627) (lf 116559775957036) (lf 29139809902627) (lf 29139809902627)) (node (lf 15906480331) (lf 14630600794) (lf 15906480331) (lf 15906480331)) (node (lf 811091) (lf 738667310608580620) (lf 811091) (lf 811091)) (lf 94565113888779))) (node (node (node (lf 83572548509828) (lf 918817891967991832) (lf 83572548509828) (lf 83572548509828)) (node (lf 7449600047) (lf 15435874356) (lf 7449600047) (lf 7449600047)) (node (lf 52233044189259) (lf 1130534357749841932) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 8560145025396877279270) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 954857684640038952) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 123158187999296) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321425) (lf 1130500274902138922) (lf 15101321425) (lf 15101321425)) (lf 3391797)) (node (node (lf 1220749) (lf 139646433312808) (lf 1220749) (lf 1220749)) (node (lf 125358554317000) (lf 1026932872340865100) (lf 125358554317000) (lf 125358554317000)) (node (lf 1117020816129425608) (lf 6125057697579801018376) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244399)) (node (node (lf 88859811084653856798556166) (lf 8486529189186280128556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 1144037459111002208) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 7010438369321756573716) (lf 958549) (lf 958549)) (lf 12483387450))) (node (node (node (lf 9887797105876965343236) (lf 7527172385566955733016) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055115281) (lf 7822338323837052616762) (lf 26941055115281) (lf 26941055115281)) (node (lf 9224371956382669815962) (lf 1130494776001740822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 101166881636400) (lf 3195149) (lf 3195149))) (node (node (lf 14295441557) (lf 918836583665713192) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705583) (lf 8412670170690432434248) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134604255219359170596) (lf 1130525564072607792) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473729)) (node (node (lf 12819095707) (lf 7527109346167288709164) (lf 12819095707) (lf 12819095707)) (node (lf 1908937) (lf 9371927890719907987540) (lf 1908937) (lf 1908937)) (node (lf 7315497005) (lf 7674638242969750470664) (lf 7315497005) (lf 7315497005)) (lf 3219847)) (node (node (lf 57727649128457) (lf 1008908577555300404) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 17046683754) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200461496) (lf 792716003695263766) (lf 140754200461496) (lf 140754200461496)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 548869) (lf 14227767303) (lf 548869) (lf 548869)) (node (lf 58827831861283) (lf 105560230330420) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085524113) (lf 138002266234954) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007723) (lf 936831191771381782) (lf 1007723) (lf 1007723))) (node (node (lf 13758472325) (lf 900803495471939608) (lf 13758472325) (lf 13758472325)) (node (lf 11215908654132681342992) (lf 112162668904506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 1130507970141470742) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 936845485422542896) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 102261695397928) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575611) (lf 9371900862525073948744) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 138002266783818) (lf 130307497681061) (lf 130307497681061)) (lf 3195211)) (node (node (lf 1581215) (lf 102266124582956) (lf 1581215) (lf 1581215)) (node (lf 15638077641) (lf 9150593983432754987092) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 101164197281800) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 872488965) (lf 126453166194790) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1117004865827602484) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 765702102512386084) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 9150539907251877609496) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 1026922976736215098) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 936853182003937342) (lf 3244315) (lf 3244315))) (node (node (lf 1261056275853262868) (lf 981901273039798312) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9371810785588751483038) (lf 9371981927318366765128) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040927463) (lf 1130531063375659082) (lf 16040927463) (lf 16040927463)) (lf 3490139)) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 119860459298954) (lf 8486511200076538052698) (lf 119860459298954) (lf 119860459298954)) (node (lf 1144045712428351662) (lf 6272559594774731063308) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94560953106443))) (node (node (node (lf 188423) (lf 7527046284777389129752) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1144034160575987764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332425) (lf 1130488178260787212) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099197104318) (lf 7010555472807673069606) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14026940557) (lf 126454038577176) (lf 14026940557) (lf 14026940557)) (node (lf 101167016493206) (lf 112163071557696) (lf 101167016493206) (lf 101167016493206)) (node (lf 140202699612367) (lf 1130500274633703462) (lf 140202699612367) (lf 140202699612367)) (lf 3260715)) (node (node (lf 10404369013426501148682) (lf 1144037459110920232) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 6644392003) (lf 8486484170782192386124) (lf 6644392003) (lf 6644392003)) (node (lf 66527500738601) (lf 6124985639985762959368) (lf 66527500738601) (lf 66527500738601)) (lf 3506533)) (node (node (lf 88255274378863047984037892) (lf 8486484153190006341676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132620) (lf 9372063002007264231514) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007251) (lf 765688908372852748) (lf 2007251) (lf 2007251)) (lf 105562444922932))) (node (node (node (lf 1138699) (lf 83569997676568) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 139646433312820) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 1130496974890811412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3416479) (lf 7010555475006696325162) (lf 3416479) (lf 3416479))) (node (node (lf 12013756563) (lf 11543085096) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 126456722931776) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 138000118513706) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 2080595991) (lf 900814488306352172) (lf 2080595991) (lf 2080595991)) (node (lf 1695945) (lf 1117004865827848268) (lf 1695945) (lf 1695945)) (node (lf 61030076604459) (lf 8560027915313891016712) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)) (node (node (lf 15503581351) (lf 126455380754476) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 9371981942711529554020) (lf 1958095) (lf 1958095)) (node (lf 8523817079) (lf 828753600833699860) (lf 8523817079) (lf 8523817079)) (lf 1008916277022687304)))) (node (node (node (node (lf 286739) (lf 1035947770391609434) (lf 286739) (lf 286739)) (node (lf 96218878664867) (lf 981894675969933364) (lf 96218878664867) (lf 96218878664867)) (node (lf 1008921229322190992) (lf 1130480481410842632) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 765696604954247194) (lf 2056411) (lf 2056411))) (node (node (lf 647185) (lf 7822338305145354944536) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 954865382698156090) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853205) (lf 1130525562327777302) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 104465953390654) (lf 3326223) (lf 3326223))) (node (node (lf 1252017190627065862) (lf 981890277923356712) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953575599) (lf 9150566955237920948296) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 138004280049768) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 1581209) (lf 864785693569187884) (lf 1581209) (lf 1581209)) (node (lf 50033081294923) (lf 9150611997831264501844) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 855758701897170952) (lf 69826438291535) (lf 69826438291535)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1138794) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1026937269984591924) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 1130507969201946632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 981868288764755992) (lf 1695919) (lf 1695919)) (node (lf 12819308723) (lf 1116994970223198266) (lf 12819308723) (lf 12819308723)) (node (lf 12913288357932668928030) (lf 1130496975964553252) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309861) (lf 1044957166320730200) (lf 3309861) (lf 3309861))) (node (node (lf 84122774184073) (lf 14227767336) (lf 84122774184073) (lf 84122774184073)) (node (lf 21475369008) (lf 139651399532616) (lf 21475369008) (lf 21475369008)) (node (lf 131407143526567) (lf 1103509466014089296) (lf 131407143526567) (lf 131407143526567)) (lf 3318163)) (node (node (lf 11476983971) (lf 9150503889449974857772) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162635) (lf 9371954915616207143002) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735)) (lf 126453166161960))) (node (node (node (lf 40134926016521) (lf 8412490000317058220056) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259887) (lf 15033172020) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 1130500272888872972) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067201) (lf 855785095410728998) (lf 17249067201) (lf 17249067201))) (node (node (lf 1450129) (lf 1143997876692402200) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 1130514568285077542) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3457325)) (node (node (lf 12550627475) (lf 1117018059967332392) (lf 12550627475) (lf 12550627475)) (node (lf 15369674953) (lf 9371927886321861476428) (lf 15369674953) (lf 15369674953)) (node (lf 136904835916005) (lf 666607517547266056) (lf 136904835916005) (lf 136904835916005)) (lf 3457383)) (node (node (lf 125355869642914) (lf 9371927868729675431980) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 9150612004428334268512) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371)) (lf 136348770959412))) (node (node (node (lf 614411) (lf 837753100688637976) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 8043645209526441345082) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 137998642118676) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1044936280029069354) (lf 3178761) (lf 3178761))) (node (node (lf 29138736029701) (lf 116553870114856) (lf 29138736029701) (lf 29138736029701)) (node (lf 1126004372998013082) (lf 139650862661696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504023779) (lf 1130534359763107882) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 6375596055) (lf 1008900880973856812) (lf 6375596055) (lf 6375596055)) (node (lf 15436726472) (lf 9372062994310682837068) (lf 15436726472) (lf 15436726472)) (node (lf 109412288167125515646877738) (lf 7010510420318724866056) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)) (node (node (lf 57727112241189) (lf 1116987273641803820) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412365) (lf 136354743648356) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528440295513) (lf 101165002588180) (lf 66528440295513) (lf 66528440295513)) (lf 954875280517398604)))) (node (node (node (node (lf 1138821) (lf 1144034160575987719) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 13422362676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 1130488177992351752) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 936833390794637338) (lf 893021) (lf 893021))) (node (node (lf 647199) (lf 9150503878454858579992) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 8265123232001670463546) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305037) (lf 1130494776270176282) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 114361558040656) (lf 3277079) (lf 3277079))) (node (node (lf 10671546515) (lf 1008916274136809512) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 1008916274808094792) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616103) (lf 138001460691006) (lf 61029942616103) (lf 61029942616103)) (lf 3424597)) (node (node (lf 1843393) (lf 7822320301741961707564) (lf 1843393) (lf 1843393)) (node (lf 99739700883462732043010058) (lf 9371981933915436531796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 999873890375893000) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327))) (node (node (node (lf 1122437) (lf 774702701744554008) (lf 1122437) (lf 1122437)) (node (lf 130303739125925) (lf 1117009263874179124) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832804051) (lf 137997836812296) (lf 14832804051) (lf 14832804051)) (node (lf 14093884496544902529086) (lf 936849888569327652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473613) (lf 8412724187497681911832) (lf 3288473613) (lf 3288473613)) (node (lf 12819308695) (lf 7822320312737077985344) (lf 12819308695) (lf 12819308695)) (node (lf 140202833862875) (lf 138001058660388) (lf 140202833862875) (lf 140202833862875)) (lf 3260711)) (node (node (lf 10268876937) (lf 119853881704488) (lf 10268876937) (lf 10268876937)) (node (lf 141300197744817) (lf 8412670172889455689804) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 138004279394392) (lf 1908841) (lf 1908841)) (lf 3440993)) (node (node (lf 15235113123) (lf 8412670155297269645356) (lf 15235113123) (lf 15235113123)) (node (lf 14027432139) (lf 9371972930014716657754) (lf 14027432139) (lf 14027432139)) (node (lf 1007715) (lf 8559955859918876213260) (lf 1007715) (lf 1007715)) (lf 837764092583575559))) (node (node (node (lf 79791760605864921497911300) (lf 9150359763266782461976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 15301640244) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 1130517865075179532) (lf 66526963769369) (lf 66526963769369)) (node (lf 1157564758855778496) (lf 999900283486847014) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1543675923) (lf 837764092583575592) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 981890278997311552) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348696) (lf 1130525563401519142) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244337)) (node (node (lf 1269909) (lf 1144040757645852712) (lf 1269909) (lf 1269909)) (node (lf 14295867525) (lf 123158993305676) (lf 14295867525) (lf 14295867525)) (node (lf 1117020816129425608) (lf 6493929528659879837704) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441003)) (node (node (lf 125355869642884) (lf 123156845821996) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027448523) (lf 9371981940512506298464) (lf 14027448523) (lf 14027448523)) (node (lf 1126034062429536434) (lf 6124994653782087483412) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 1026922978950807610))) (node (node (node (lf 1663115) (lf 8043645190834743672856) (lf 1663115) (lf 1663115)) (node (lf 26941189365801) (lf 8043681238323460374586) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956933029675162) (lf 1130534358286712852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 1044928579018358826) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 426024) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 9371864833728054919240) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 1130517867491098672) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 1564831) (lf 1116987273641361452) (lf 1564831) (lf 1564831)) (node (lf 57729796874249) (lf 981901274113589332) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 828755799051681800) (lf 7315742765) (lf 7315742765)) (lf 3506553)) (node (node (lf 26940786647049) (lf 9372062976718496792620) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292496) (lf 139653412798566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988130267224) (lf 1044916484390453268) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 112159515033676)))) (node (node (node (node (lf 1335435) (lf 15301640199) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 981896874993221684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698586323) (lf 1130494775062216712) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413))) (node (node (lf 1302673) (lf 8412670144302153367576) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 9371927876426256826426) (lf 1466531) (lf 1466531)) (node (lf 1810637) (lf 1130507970409906202) (lf 1810637) (lf 1810637)) (node (lf 3490073) (lf 127555697705048) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 981896874993221672) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866543) (lf 8486529204579442917448) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 1130517869235929162) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 1335331) (lf 9150485875051465343020) (lf 1335331) (lf 1335331)) (node (lf 120410416455883) (lf 136353669906516) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654017630382) (lf 5534689831825006821388) (lf 139654017630382) (lf 139654017630382)) (lf 83569997447175))) (node (node (node (lf 11074183301) (lf 83569997578264) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 1035947767908483124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967005335) (lf 1130534357481406472) (lf 14967005335) (lf 14967005335)) (node (lf 140203773386943) (lf 1044925280483475492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5436219409) (lf 9150593950447406153752) (lf 5436219409) (lf 5436219409)) (node (lf 12013854871) (lf 8043699256020504772672) (lf 12013854871) (lf 12013854871)) (node (lf 140202833862863) (lf 1103509463061299236) (lf 140202833862863) (lf 140202833862863)) (lf 3457321)) (node (node (lf 1269787) (lf 1035951066443415592) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 9150539935839179931724) (lf 17248559289) (lf 17248559289)) (node (lf 66527500755017) (lf 1130534363923857512) (lf 66527500755017) (lf 66527500755017)) (lf 3375461)) (node (node (lf 29140078370853) (lf 9150539918246993887276) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980237) (lf 1117012562409242714) (lf 13758980237) (lf 13758980237)) (node (lf 811059) (lf 8560027917512914272268) (lf 811059) (lf 811059)) (lf 94567328989228))) (node (node (node (lf 900803498022609028) (lf 954846689523826712) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702699) (lf 1117019159478976564) (lf 11879702699) (lf 11879702699)) (node (lf 52233044189211) (lf 1130485979774369812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 936839987864404006) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 981879282806915112) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 9150593972437638709312) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248821471) (lf 138001058709546) (lf 17248821471) (lf 17248821471)) (lf 3424565)) (node (node (lf 1810581) (lf 16643981352) (lf 1810581) (lf 1810581)) (node (lf 116561924391044) (lf 125358016593996) (lf 116561924391044) (lf 116561924391044)) (node (lf 136355080093896) (lf 6493992579054663139336) (lf 136355080093896) (lf 136355080093896)) (lf 3260783)) (node (node (lf 10847144907794660253702) (lf 1026915280154820652) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1695947) (lf 136354475212896) (lf 1695947) (lf 1695947)) (node (lf 958517) (lf 6125057704176870785044) (lf 958517) (lf 958517)) (lf 1116994971498381370))) (node (node (node (lf 81000834017446539126980612) (lf 7822320290746845429784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 8043699252721969889338) (lf 35737416605713) (lf 35737416605713)) (node (lf 1810525) (lf 1130496975025029142) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 999900284157935664) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235077) (lf 954865381221548072) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705567) (lf 8486457146985404858440) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134604257418382426148) (lf 1103509463866605616) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3506497)) (node (node (lf 14966579355) (lf 7822257251347178405932) (lf 14966579355) (lf 14966579355)) (node (lf 1646729) (lf 8412724220483030745172) (lf 1646729) (lf 1646729)) (node (lf 15906676941) (lf 792708307113869320) (lf 15906676941) (lf 15906676941)) (lf 3375485)) (node (node (lf 10920940892388331913224) (lf 102261695397940) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123709085573321) (lf 1144050653250650218) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905574121656) (lf 936849887629803542) (lf 136905574121656) (lf 136905574121656)) (lf 1144026464867303500))))))
set_option maxRecDepth 524288 in
private def p39230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efe0298f7f81363dfc3374fbd84da18443068327056a030c0c7805d1f7732dc7dcccf103ee30aa471c60d11ca23ac2c488e29f6f18440d7821e9f6b0ca478d4fb381361a247d8c65f0d6a1982049c0931f3a340a32cc3d90161024e32c80930c3a09d412082691f3234427d7c24d1f5b0124102809a8cb305dc32c438987121ac27d4c167020d3e1e13682c68cb33ea4049823b1a063eb461f80bb008a08d4677824b0c2218347c3832704da057466d8c7703e2198401486b10cb219bc0298d11023e0adc6494fad9f5200ec77b8d109e370a0c78d81da9f571dec3584fa981263e9e7ce8fa29f4b1df43524fa38c3a1844121824700ea09a47cf4fa1848e3e7e0d4821e9f3b05dc308860d1f37098c19a83268127024c6884205840a1a32049c0931f331844306817706660c9a7cbc0db1f2b026c7c9c6890cbe1a540844f8f82fa3dba049cf0119de024c1318d03044633041128c5d04da336c05582b7192600ec0e680211ede05747c74f918d2e1d8435b4f8f9956036c0b3804918ee3bdc61f811f005207c405d8f89820e014c34983898ef619ba049cf891a220cc46818093071203cc66081eb056a336a7c4c1770c2218341938093071209b41318cdb1a0607ac0798cc09ecf0eac1cb4f018c22073e03a81ce87770eec1d2420780ee3c02102c1db03af198c35c40938c1e237c049818302fa34ec65584631ef5024e7b388e50c22235c3d481d719de0814103838913c215cc27587a50f4e183c46f860d11d6024c2e782f51f0e0c9c050826d04c6336c1638d0303b61ad432f86891f12026c05b80bb18ba30fc7c6c13b006201727c4c6031efa0e4c31d85690f221d563c187549f0f0ccc6884f858d72026c331868c8d2318443078f8483af18440e7c2690435024e0498f87195503ce0e7801b03ad024e0b28091011a0e244f086110c1e01cc0aa815702b2006401080d501ca31dc62e8c93005a01ec33e867f0cb6197c36a86910126074466081c31f1203ca049c165012a0234308860d01260c9c19483350506340a7c5c0731f0919860d281da8127059404a80930c22183c053826d04d2336c67781a503b61adc33086971f0e32ac0aa80d501ca037c6498c7702163e260908d389f0f059c7b38c929f0b03940aa4f8385063e0604d86d31eff1dec3424f7d8c1e0f447bdcf211a553de62e684449eef09b4605c1a703d117f630689f4874f179c31b8ebb0be10e2630e861b0b96171469c8c0b074e17f428985fb1a7e010c4cf837306f234c41c48c3e8bfb3ddc60583a70c3617142fe854f1edb0adc7b64f77981627ca7bac0c100c10e9e1d3855513e53dce2f586370cdb1e34336877f8efe18621d3c61b0c1e17142fd834b13de27343e189af074e0e446954c0b9ece302a7b8c0c900b93dbe308860f1ed301cc0aa4c0b9ed21874308860f0c1a173c2e685cb0b8a0bd41638c0b0a2614d4021844503060f947908edf1a560dbc698834b06660c9c05080a7011631741d889ac9817302c30686030a6e3af44f88f6f134215444f584ed0bd217cc3b6866d0e9614727b7c60d1a72116422688591e8e270275ec5e71d793db62e68f6b86de0f942224f69856a34427b3c2b71a213d9605683269ec70b3408a829f05893d067a086e69ec317942fe4f5f836206cc2eb466b8bc2154c2fd45f5885e1c6c2fa866b0eed3d7608a82c69eb717a429f85f09eb3179c7a24f399e721b9a7abc76f0dbb1e0c36e4f498c3213647a487809eab178432982cf0bf93d4e39c866b0dfe0cb27a8cf0500453d3e33686f69e9b13547a5c7151e931e0c39a4f478bca107424e80fd08753d1630286388dbf1b7c19686698cd21bea7a1c78d1e831e3c36d4f3f85523c1e30c8f070dbd3cf62ec85f48e2f1dcc38b46438c1a190a34fc66b0d3d3cee389871f8f1e1c7a79cc78f0ed93cde30882ed05de0a8c10c4f358ee61b7a799c02109e93cc60db826b04313cbe13382189e5b1354209c7710ee61cda204c4090146104a795c01906bd3ca60d581a905e13c9e17682f11e4b01d40d4826904313c8e065805c9e4301dc1ef83a89e3f2d7c5b5853916c13c761428f1b8d621dec36942f18c220bc278cc60d0c9e18b278bc0c9026e017a78ac7610d2d3c4e1ef8f1186de3c3e29185d69e1b02a40114f0b8bb61404784c6190e863c1e3b987849e0b06ac0d685d69e0701dc61c8f0187c20ea277fc3e901613bf624b83c69df717442224ef98946136277bc0c90276017277ac45b0c1a3b7477046018bc21802779c5e10bf93bc61ed84109ddf18343088ab09ddb032c0304eeb87160182774c0cf1dcf0cec14a4ee584ca16921d0c07707be0e82771c4e309c218b2770cc3108c630e276bc0771dad3b7e1ec837b06dd0e26066838900c13b760bc84dd07b6133a76dc0cd1db30e2402f4ed7876e0f5c1d04eb58c320cac3c087830df1199e3c286690dbe1e04333876f1d693b5624f862c9da7121430483910aea1194768c6190e3e3b3e3c7877e9d9b09ac10d4ecb8c1215d41c8856c9d9317642f984fb1d8f1dbc3a0c7830e813b1630484850afa3b0e11586190d9e1d9c3c34ec1892e18b2236c609094e11b41e986349d7f1824242839108d5101e240846687ff0ffc20380b09d7b17cc31b8ebb8eda3ae63c7878c9d6f10840114eb58bea16d41534eb38aee25622f8c5d90be1) (ReplayFast.packedGroup 6 0x3dba819c19f043940c6100833b02b2312462782271969199e3338618a05f14e4764469182f61a42815c0270052314c0ad8c6aa0071834138900187ba168a687c78f0f1a3d6213ec27d11cd1e9664c8567194109f613a87a5033609f466581eb03e207cc65b8c2b1a1e032401a8eea9fcb0324098805c8f4b09f42e7827120560b1c3d28ccb03d607c465b8c2b006a04c48004ee19dc2305a3d2cf011fca173c30682710c2209f481582c70d223f2c80183270652183c47588d711be1e942d183c907c60f741f4902d1f0602fc6968d1f08c6328a816c1410952329a815c2710c1a14cc2cf50298c1a0fa42d14fe584e209f430680ad0302169c2998fe4a0430f74058500384960934661427d84ea09f48018f8ca02b0f4480a501f83ee32b2808c271201b18342d1500b834e073213ec27d200709c47cc46d58bbe1b52800c60d00ba028c2d148e3815a168a2c7c3c90b4509f613e81650b1e1e9c7b780191ded1e9e7f58ef68dab0a6c808458f84fa059430786110b1e2724472898503e207cc80e8141187a305c7b780210032143c0e8458f84fa024404680931e020adc7cc80a7015e163c7e28c2303e21b522c7c24d03b2012430785670b1e07c447185150bfb3c847f7458f8c1e0ea4618427d84ea024c12680491e020adc13e811d0bfa1e9c0f8813b0272304c6118c1100da069406b81070d2e1d84363858f0416403480f4ffd820e036c06b8c608b1f012434586b70136163c0f047a784ea09f42fe8093049a012430788e50f4e163479087690276407a360c77b0d8131268058c4918993f26060805c9eeb00c47ba4fb38c1e3c846714faf809209447d9427d9f1a09f40494ef580ea09a4308821f033e3eba13ecffd056e09443078f990666029c0578269200609f47d1808902b20e94810900101763f246118c171dea159c56b8281126d40067e59000a0433f2c6508c891862036c05d8fd0a007183c30683cf07a60f54804865f9a3e3b74691427d8c1e3c847cc82690092094413e8c3119c602ec0f8806d1f65196e3b586b484fb3e6413482b700920944037865b02b2197c2b3827d200340840f88c13182e3f4e06d8fd084fb183c05d8fc9182e3bd449b827d1391197e63f8fd32002400a32dc06f00920944811809b0d0e1a2432d865f0d861a5435a902918fe3f4c8018157204d40a6037804904a20694330856703e2082c1128c0ea04f31fc6338c23204b047c0835023817602dc60750219f96012404d86890cbe1ad43308c7f1fa6400c671501f817640042b38c30a03b07ac0f88c1aa01708a41128cae9ffb05dc064805d1fd600647b74135826a0172339c76b0ce53f8e02481f11ff93e3615b819b1fc63e34049860f18fa402c0b38c971f3201cc0ac80af04d23e8c6258cc307520894667856713d93f8e308806700d601b464b8cc302fa3f8a7c6c0b31f19402e0cd8c7d2016024c80b82511fa1406e0238108a033159c66750178c1e0f4c80acf21199d3f460238fd09f1b02ec05b8c1f1f1a312a805c0d501b6402a809c0bf013540461538f4105c1403e3c786e6a01b02ec05b8fc90776303a805cf8f192d40263078f20a00f177c15390059eae17ca801c06f1f8a3f42800cf01016602fc05d80b719ca308c6268177066604ec018805f00e2022c200819c8dab3c040be8f6f01be319c1288159189a00b403d86d50cf93ffe36186d58daa0a12624c22318913c5e0198f169ffb00a40294f818b9e3e641634ecf8efa19f23b4cf810509170e2e186191d9e1da2336c66d0c713fee2218d2c9ff3110c62c4ed980de3b64024844319d205ac7fbcff701353b6605980bf017602dc6728c231db231327fbc6890cbe1ad40ef4ff58d663fce3be86c29db304c40188ed89fe301247f34fef999e30c47f380bb1e393fb6342877b0cf53fae30f80310066058a1ddc3d70775199604d86650d1d3fa6344809a9fcf06940ee43bb80e2183c1dd4fe58b9e0b1a7f1cf6f04d23f86010821e9fbf09a410f4fdd832e133a7edc60f07a63f667908cf48d2301cc3484fd7918e234c36cc5891195066e36c8fa31e020ad40cd8cde9fa7035406d8f8f193131467908ca083373f4c04986d9056a3e8c13686110c1a05dc19382c103363142642c959040624223dfc0530006041a0cdcc85044a095c0368fd702ce036c02380b7044a095c03687bf033602c41e48fd08337183c30680a30336133c68589f51396128c4eb47bf80ee1efc2b38d069faf0ca464e8f6f003200840c7819300ba073465b80b7005e3ee47eac07b050619f436ac77d0da93f4e15a8cf09f9f00cc02e4fc380ee0f5c05846d9856a05dc36c4fbb8ed61a527dbc6950ed61a2236cc26d01863eec0d3803b00e23edc04986110c1a0c9c0588329058205647e182211f9607a47e78cf107920f641b48061190a011c36c4fd181361a2432f8695021d1b661288fc901361a34143c2870cc7198c36c4fcf990a059c64e4fcd9f9a329c0b78c789f9b059c0b58c8e9f9701ac0368c989f9302fc05d8c329f87069c01d81cc9f7709b40388fb7012618443068177064e0ca415a82c1018602c40ac8fbb1f86337c6428cf1193a095c0b3806b0792011c7c180bf07b234227e3cc9b02ce32027e2cc9902ce31fa7e1ccf1196e088c66f4fbd8ef61a4a7ddc2b51f7a00c47dd4fc1838625d27cbc0471f2d)) (q (ReplayFast.packedGroup 6 0x3e2612a8f88a1470ad468550a18ce61c3a1cac25505b600440098149072a083284fc633060942763079030a137026c84cc68b0ec21bc418250978446262284acfd318fd424e106800f02854246342809aa11f410c1278ce098a3183c1e88c50a11b149c680508b8c1e0f44844cf211a25421e843825b04ba3332843ccdb04b23472842c3d32061420e1108284a0e73e1434285150ef619bc83950818c66118c258507f8ace41e41ce507d8c660b6c182507b8ace2a627c2cf8503b941e60088144a0ef02ac2d150758ace3382839c36f06e2015a835c07b20d61ae2838c04503da00ac029430185b60c02836c6730dad3dfe7bf805aa0bb009c03d505399de1e34660504384aa092c67950319e42348a80ac5671a453f2e01380291896056c6324fb98c1e40527c4c25d19dd233e30688ce8607059404f80ab0c660c0c19482948f7f01143df872f0d72076c00780051f111efe02286770d321efa7bec3d51ef93e7e3b086f09edf027c05582948e43050c3908fbb0d4d3d3e34682090d931cbc3644cb78c2232d466e80751f3d32be6578caa8f1b06a43c64caf85b633ba354c16900d61aa2656c1a9048531ee03886110462086a631c2650b451aa618081430de61cbc3544c619fda026a62fc03b046a263e0d481cc90f31a1c04d47bd80ea10623c6c61100ea08bc10e47718ce619fa390c0db020d1ba616d820885ff033c17f46d58c1a18440be86bd84c60c9a17fc6910b9e3e7483682ca802b08ec00a869100e6173c30e81591f4e0bfc162446d8bb2417217ec2630481005611d8691002a11b463d903512b2173c0ac815718c6047c65b86bd031e063436a82cb1972410c62482fd19691b567ce82b5196a07c465646bd847640d4657886710a640c443c446d847611b40e686910b9e00840d38f8f059519a6092812318bd18e613d832e88db01cc3078611003205cc0aa441b8cd21af217fc2cb0832090c067833b20d90bf6130828e802b08ec03989590c1a06ec00a81731ede056401086c514ce06fc4f841bd85ee0caa00ac95903f618e42ec905d0ee21dcc37d81f7037608ec3488073009605cc2368f6f02b200843629035002a06fc1978a0720620cec66e4015847601cc0dd817302b23dbc01086c50c1e184402589590d2211b40fd86390bb241743b6878f0f1a1dbc3c187210dd2179c01580450c0625cc4e487bd130a06f414d841b05c20b8c4c782ff05fa082c1668015009a214a31cc95903ee06ec11d869100e6012c301860d0c2205cc7b78159004211b431c81bf0d8a27c44c289ef08360b3c4c746c58c3a184412382450cbb097c10f463984761a44301860d0c22299c53289ff20a60b3c503832f05ee1be438087830e061ba43cb82e10b6a18e2236c5cf058a3e747dc441b85ee1b5220cc61120e1005636286c30ed61df432e8687013611b420c841b00291b5614d86d505c207dc7a748cf8a66169a363c7830dd1171604f829484773f2c3638c610476305c0198f7084773f2c11d8c9b12b2183c30685cd03e2327464b88cf0572327c63c8ca5088a048c0bc83e51fba17127e5c6c718c204e464e423b8d8e318411d8033019604dc02e423b982e08ec81f823b0b9e3f2c19d82c49f9708ec2e78fcb20bf0cec1614fcb85723272791c0cf052932a638886f50d05171630686111e4508ee11d860d0c22173413183270302417a11dc5c519521b1c6308959193e033c8368c9703da096464a803f0a1e03cc0e98221047608bc0cf8c4719323f2c05a8027041601ec837c6c920d71cbc34045c58d8e31842e2861b0a6e17ec64e8ffd82720b52363c95901da1b1c08e8c9d059a04cc09d8c79182e32940238029119e327c820816d1ffa1a4c3bd866f20d6326c067906d84c20a52835c1fd017632a402a8375194641562958ede919f0ad47ce906c8f3f3e7464d46c7993a03b4363879f182d1e8682786fa8ccb199438846c78f421b1c306861113fe299c503886705ee047c82a8c9e8f43233c3d08c16919f41ac3638879024a329243cc6030c1a1844467886f10f20bdc36a506b8d8e25643068611193a1e8460b81ed192e0ad415c8c9f18f2047c791c8cf10de0bdc43c47a181da1e7e30f81631fd63f22363c959193a1b1c3cf88668d8f32744ac86c70f3f1e7c64a833b193607ac64b82b918f20484652479fa0de305c8358c9c8d8f41bc60b8c9d0d8e325c3cf906b19291e7e4ac81eb193600dc79146c78f42184443787a30f3e1834467906f182e3274076895905720ad463c8c9f02da3ff417e86970ec21b1c8358c95037a06fc1058c9920e306bc133821ea0d741ac77b506f993a2564465811f18f20ae419d906d992e07c464d506b81da187c834c03b02c5419e1f284cea0cb17cc831c6190ede1e0c3c046bf8ece1afa2fac5d9082e114424185f4a0c3104c26b505f8306111282ec5e70be5416e7ce8f8f02b2008400c8fa303993e367c68cc6a0b31e0c39050578702103282ac2b718f1414e2e684a10889414609181211821413e3b98770a09b1a3404d504b993e1a4464350498d22327238ac7830e29411e2ef829b055141163088aaca0871834308898513e20bdc4c750418b9e0b2a81fc33119393d3e19586e79e9e1b9a81ec20d0d8a1dac35a8fe7207714542ce503985360a9a81bcd1307a6347281ac0730c22087410d80210156) (q (ReplayFast.packedGroup 6 0x5a4035856721253e661ed83e91a61301e3078f21009a183c3068f99180e0f3c1e98edd1a3d301e7cc825d02d20134035804501361a243b58695180e1ef482ec44318fe036c084812319cd301e7cc804d205a4174026816904ba01ac022809b0d121dac34a8c0719ab01142218c7d01b604240918cd4980f01d412e804501361a243b586950d0a1dec3698611088633ec0f88c0721060872603c6890ed61ad40228c0699f7011467d8c8102460432839c1f10509417603a804d1ef2097c829c3e5207b033c058502d84ba01ac0b4844321293e66026828305ea173c677807508323e3622182ca997b1a243b586b519de01d420c8cdb05ea421c022905303da06840ed42838c1a0fa41418c7b84de168a141c3e902d20a0c4ae84432176330c6738cdd18fe048c0f887be92bb093c12c8cc690e70fa40b4806b088642ec84a42838c1a0fa4631404d8c1e3c847cc804d1a76348c14180bb016a33f462c8f9d1a321ac4674856705b64112358c25f18f50a0e7cc804d1a76348c1e988731a320a0c67485670d62428c66b46b19f32013469d828319d201ac09f860d0c221ac467e81f112ba3ebc81689068d633de4306861104c6434419342839ef20114306861100ea10641348f0119ae087c193822104b6067c0d48329197a07b40ed86b10ef61b4c1418f9d19f921ce7cc804d1a760f4c035804502d2097404d86870efa1a9436188730f7a33a42b382db212521ce7cc804d1a760f4c0358169008a097404d86870efa1b0c66b887319d2159c16d81a5041921ce0268cd71f3234ec1e9806b02d2011412e809b10e633f40f8807504ba347604d86890ed61ad4308876904420874603c19f03b521ce03a86850ef619ec026806b0c22097c63d821b18b21bc6110905c8a373e34665446180ee0f5c06980b085b3024c68e404d8c1e3c840264205804e01fa026c4631f323df40b5806b1a56081416c8ce3009a344c13682630fc2146a026c46305b2338c10282491f3234ac7be816b00d6011416d8633009a098467a80bb213501367cc84631a5618cc16c8ce305b608141248f7d02d601ac0228ccf034a118404d82f5008a173c3068611060a0b2c16186ef02661dac43986b5009a076a230c63305b605ac84c42d99f323df4035816b040a0924022846304be33d405d8d2b04d2344c31982d908c2165628a8ede88c3026c346872f0ec6165a102c2d91f32118c6958f7d02d601ac7bc8045040a338c12b84610b2a344c3f0809b0d121a2c3b587610d6a1bc4862907c8fc302ec856459599c6183430882db0c661f8406880b088c30f6416c445f81460a52102cf9908c634ac7be816b00d6117c102907288bf02ec05a8cf518f6315216ccf9908c634ac22f84611efa05ac0358d1f017a40f416c8ce32186344c13682630a37333c67a851983e23eba16ccf7d00d605ac68f80bd008a092404d868d0e5e1d8c0538d2b180e180c306861104d2106412f8d13199e33d431981f10b2a2ad42cb876905b2146c28c85770b8540f62318d1f017a3e646958f7d02d601ac02290cd20e6338c12b809b0d121a2c3b587610d6a1bc483e903d1a2643167ce819aa0fb095c7bc860d0c22333c83e8d13218a0c9a83ec25702d641f2839c0450c2201d420c821f199e067c0d4825b1976026c0f6802b20e543362318d1f017a3e646958f7d02d601ac7bc80450c1a18441028ce304ae026c344876b0d6a430c8578327218a333c15a8d06a18b011433081f11a0e0cc467a50c388c640f669582db0c6618343088ab4840b02a47cc84631a563df40b5806b008a184420c821f199e067c0d4825b1976026c0f682049f33183c79090cd1f3201ac022860d1a4643141ee90c304920994137827104d633f466b8d1919d202ec0d281f102d2434c1c9903ca1a70f7402290c98c1a4322861d0c3218b4334691806b008a183469680bd07964314057824904ca09bc138826b19fa335c68c8ce903e206940b490c8a1a30cc468550b7808a184420c821f19ae06a412c90b719794336862846302d63e64035860f1e424332867c0bb016a313a866c26b04de099412480af008a338c67a8ccf017607c40d2860d0c22167428a8f85094e2ad285ad0b50135432e38683f4a19340ec7c250c58c1a43061f385a2a15b3e7467a40c78c3a184403a821b043e02c40d480c69f3305048568f9904e2430468c4f99a18234647cc8d0aa1870f7480650ada15a430c13890aea187430c86250c7844609f2862d0ad08c6344c1388f991a0d4306035860d0c220b6c6748075083209ac860821f19ae348c0cf81a904b232f40f690c5200234b2862c0450c1a02f41e58f850a2a0f9c2d350c387c6403285fc2710b4542b6231814100d6183430882db215a01d420c826b043e067c0d490c1200242fa063c0c7048d430603a860f07c60ea285fc0450c1a347c6678cbb07ce02f41e6825903da169c28a8f84a17b09242d150bb8c1a42e613585a2a16f026c0f6802b216b1a2433980569ef305e40ba8f78872b321c64483950739405631990148d1f1a3c04d48cf8f7a233c85850b3a166095412b88cf1a3942ce3de8ce1119e3e22858cfb307a633ba855cf8921553dee3078f7aa15f183c68c8f2108c6344a856cfb308c633a2855cce104ae3472258c633096142a604f80ab0525429e00a90a58f4a32aa1cec5670739) (ReplayFast.packedGroup 6 0x1a243b58695180a18c48189074980b345416c80d308c2301405850318c1e184416d90790faa40c283ac60f0c1a33bc6708ce50c66034c40c80b0a0bb0f941f3905d20ea1bc41cb90798c1e183430882db0c662a7a83ac3e707b234c282ec3d919c940c605880d31a6140561f483dd1a590d161a2816902ce3e74643cd17068f110c64343459f3a0d1c0038261009a01ac7bc80450c1e42cc04d86890ed61a541a290c50c620b6468c8f2120a6301680a8d128c6309843de804d1ef2183c3088397075a180e16d87d520a50eb6022905c872f183c3088ce91a763c8416d907b1a450d160358045068e001c13090b301361a1c3be87070f7a013430786030c1a18441cb83ad180a338416c8f21068a344a1d6c347000e09843de804d027e3de4307860d0c22033c05887d5103218cc6574397868e430c00343479f3a0d1c1f28d16868f001c3de83e72156013403580450c1e180c306861101361a1c3be87072062301467082d91e420f946898d19068b159c1cb8a9917820e6c1a2834705ba18c41d683af0b8540c600387bd07ce42ac035804501361a2c3b0872b009a183c30890b7096240c416d8a9aa0630f946744d1782d205ac68c40079f3a001a1cac2530cc1001e3078395000e0f2463190d6800f001c1ca8d17205b437468c4d17800e0e5468a80d3009a01ac7bc80450c1e05ac68b8c63210e0b6404d86870efa1a943838f211a264054058825f20fe338280ac60f00ea41d44084d17800e0e54378c3d91a290e562e783951f1a183c3788f7d210a34ea378c3c918c50e56849816900d60114003839518c6421c04d868b0ec21cac026860f0c1a184479086f11a2e0b6c54c9015153d345e7bc8d17205334b467480d31f5d345e0b48cbd809a12c2378c16900d6011404d86870efa1a940269078872b05a4003804d00d60114307860d0c2202a405783e7210e026c342877b0cf60f646968d310c662a7c16d8ce520fa1bc410d4007997a0e54003806b008a0f9463190871a2d3fee3be8706872b0e5465ec3c9079e0f2c6318f7a872b05a4003804d00d63de4022860f197a318c843809b0d0e1a243be876b0d4a1b0c383869521463c84221909b072a40b40678faf80ea097c05843a580ee0e9265ec3e5000f013403580450c1e001c6998cbd1a3205ac7908d1318c6421c16c809b0d0e1df435287071f5e0e5a699c60f079a0f2c8184cbd800e318c843806b02d2011404d86870efa1a940b4804d00d63fec0a3860f1e421a1c3be8707009a01ac3068cbd20520e763198bc48023011404d86850ef619bc02b80051f09001e026806b008a183c301860d015202bc1e48d331a3230140b58f2107ce344c84382d901361a14343877b0efa19ec35286c30e0e0e5c003801100260d141a38149073a338416e85671782082c1cd86310afa0eb42e1439d8c221ac410d8c5304420ec403f4397873a0e5c67083b10d62314a814cd2319d20e5c35883b118b134ce022804d07ce0f240358169210e026c85b868b0ec21cac814837502d20f242588d32a0533fec81450b78d0e1df43528169009a01ac83cccbd028f0b6c0a350298c1e3c8434587610e561a1c3be8707009a18448148cbd05b60d9c53b502982d20f2405780a9009a01ac25890b71a460e746744ffb8d0e1df435281691f5f0134035907899cf330c3588c4a8e43314c3588ce0809b01343908ce7017602f486e8f9d21993dfe1ed80b099cf013467390e11efe09b4814819a99cf339c307804d0c1a128485e90df21c23b74035860f19a233dc7fd81f11e42059c68f83d31f5e3bd467250e199ce013439090daa1bf42f42c387210c1e437c86bcf21206d42f686b872105b240447bf4fd3a0220b627bfc04d0e424374673d0d70e42339c86282d9079e3dfc0cd8cf304a242f27bfcce704c23e7439090d719ce431416c83cf216642f2673c60f009a18347bc90d7099e134439086111efe0b641e790df1f3a43442218f8104d23f4c6738167028231f40f8890899cf0f3c035804501361a14344877b0ed61c3434a83f919aa0dd40f88faf19cd3f4e035813f1f8e3f4c64050dfa10e42f6026872100d6011468bc443190e345c06d816702463e527bfd0d70c1a42f439090d718c6183c8088f7f1e420f2c6894f7f809a1c840358045199a33cc0f88443190e345c0b3812306ea3dfa86ec60f0c1a3b7468a50db8c1e183476e8f9d1a290ea603b83a8a1b31c341fc50d787ca013286ac95512b216244b050d184a2096c6634721809a3de42e782f50e4202cc05d80b5017a4334868807107ca3e34869c26101614346307860d1dba315a866c60f0c1a3b7467b50998c1e183476e907d98ae1ac46724d2199de1ac462e47218c1e3c843904c7b8c1a0f3c63d8f7a980f01dc30783a88e43301c16d8169009a01ac022907d0886322469080db02461c8283ecc0720fa0b6c30883931559318e3068c62a0fb301c12a8169009a01ac022809b0d0e1a243be876b0d4a1b0c34a909920fa110c64480db0212048c6905099980e09540358169008a026c344876b0d2a01341f290a3213243163068c7aa147011485180db0212048c69c50c384c2403284cd099009942b6846859c9ff73fec645508d808a14547c281f103ea4232851c4431925426e0b4806b1fa5426617a90938b9e3e32841c0a3015e0a4a83ec2db04aa)))) (q (q (ReplayFast.packedGroup 6 0x134307860d009e07d4588838119d9146e0268007017602d405e80c707b20d16307861119ee3454698907d05b62a642b38706818f001c05e80bb016601347bc860f0c220d141ee8c63018e433c679807105b602c41378cc71202001c05d804d0c1e184402781f514ee0e761c08d00868b001c05e80b5017602cc7bc8cf718ae0994038828387ce02c2003c04d1ef2001c1a283c901320a0c1ce80930336146c4679017197a42c40f885fc873b0a0c1a283c920210a0e1a2804d0c1e18343088283073a3df44678cb705b62a6454f858d180532de1a2839d0c1e435a1cec345073a163e137860d0b1d0e761a2839d196e422c8164cb78b9e3e3466f86110c1e013414182db196e335c0f8890099bf0d1465b8fb903e20a0c16d8611009a183c4804cd5844a260265bc3450792431400383450b9e0eb41e88f8d19f90a0e1a285cf05063df44678c8707a642c403a84191f1a4272643c60f0c1a300e76e8d3a919f0d141ce860f1a620f4c383cf211a3d146e7ed8d0285070d1428d8ce11f660f441418ce88a370f2485d40c799ee337413580c6868b001c0268c030e0e321c049819b068a233c28d85fd808a012c307860d0c22240449d89370b12080c2b385fc919f001c3838c8703360d140498c03073a0134035813f1ef20114307860d119e32dc65e8cc303e224ec49b85891f663b647e28ff6996f1c1c1ce8c0307b2233e6728269119d321e306870704e20e746018c87049632dc800806b19a20b0464580db02ce3f4265bcc03190e092c306870704e20e74035804503e2198435c872f0d1a026c0b590150b45321e601839d0e0e09c480188cf9ef21834308832706520114672807508323c0410f8cd10442067c0f8824d1e351c1e601839d000e013403580450c1e32dc64387bd211e026c343877d0d4a1c1c66a8cdf119e0b64790907f1a25233e16d88ce99bf321c3de8cdf190e1ef41ce8cb71806001c84787bd00d60ae484a4cd5873a32dc03580451806001c64387bd211e026c343877d0d4a33c467d8cd51a2933ee026806b028d33c63de8ce519ab0f748624c87873a32dc601806b008a321c843809b0d121dac35a8cd519e2345466681f10b2a3f9a678c04d210e183c30882db15324024678901919b533c602281f10cc133561ce8cb700d6011464390871806001c0268f790c1e335468a86f1199a338479080c703e2344c0508edf01361a1c3be87070b96145429a8f85070233c266ac39d196e01ac0228c87210e026c34587610e561a243b58695009a345c66d8cd519f5345e1ce8cb700d601146439087180601340f88d170b2a3fda68bcd311fee14543184cfb8962335a643c39d196e001c035860d07ce321c8218cfb2146333267dc06b008a026c343877d0d4a01340a34c8787ce321c85d8ce0990f321c1ce8cb707ce300c12790bb1f66330c81d837100d6011404d86870efa1c1c1f38007009a18342d1859d01424234678c40d00263d9a65bc16921ba345a643cc03073a18446688ce51a2a096403a826b043e05a40cf90c298070e74003804d1ef2183c306861119ee300c6438cb71a06066c66383ad07b232f466e856715322f0449b82dd03ea07b46808cf107022c2c02888af05a229045df82a70bce401265ec269018d32de64382f5073a001c67b858707ba3f4a643c00700d6011467981692166340c12e809b0d121a2c3b587610d2a1cac6798d0302d2013467d84b119f90e762e7839d07920f3c1e58d331ef631ec8088f8c875b183c7ec439d800e01343079085073a066c1d689390a3707c428d43ad800e42141ce819b01260d14035813f008a331c1d6809b02d63f1c2218cfc875b011430886890ed61ad41d68cdd00ea09a410f8cb7033e07b40ed43ad8c1e3c8467a804d20b90e76842804d00d601143078611190e1ef4855907b02d2026c344876b0d2a32f41ce8a9b072e0b6c1d64cbda10a321c3de804d20f604fc8184c87990e42148438cbd009a01ac02286111a720b64666907b0c6207c403a85150ed23e1411090329a734214843806b008a026c344876b0d2a1a143bd86d3197a0134307860d0c2234e41ce8bc515360bdc14481f119aa335a69cd085210e01ac022809b0d0a1dec3378cbd19b607c4868805706ea34e2868c005218541ee30782d919c23c8483d50c380d6011404d86890ed61ad40f881daa06332bc818439d8c1e18341ce4cbd800e4214035804519e6340c0b4825d01361a243b5869519f632f467e4cfb888633ea65ec16900d6011412e809b0d161d843958cbca10b421485ec3e72021421684290b787ce4312842d085190f05a40b38c86a10b42cc1f3800700d618348428ccd217609348518ce0a10b42cc12790850c1a42cc1f3859d0b4609ac81d852706ee33b2859c00700d61834679816907ce42ec8628cdd198e2574851c1a52159421616d9030a07701ac3068cc303e240ec008507b9a2641762b38bbca0630134467c60f0c222a6a318c60f0c1a2f145de85891771180e67990791a050d1684390d10125001e0268f790c1e183400387bd04c20d141e48631119e403430182d907a640c406980b11032163440846039efa01347bc860f0c22180c1cb5031980e347a318c3c9079e0f2c8628f7a868b0d1431881691f3a436c68b46319f3a0d1400382610f7a01340358f79008a417480690b30136) (q (ReplayFast.packedGroup 6 0x422400380c72096327c307861100e63de40aa80df18d6047c06a804f0c0600540378109199a1ef4670839d0ace0b642c783ad02de346420cc3e921890eb602283ad013504260378007018e412c64f860f0c2201cc7bc815501be31ac08f804f0c0640ac6798fe30ce21df433e810902de346486e815918a60ec403e4109809e031c67980072096327c307861100e63de40aa80df18d6047c3018fe30cde1dec34980d5008a0422063c60f1e42031a083c3e32189031e00380150bfa031c3de83db0d22146c2fe80c70f7a0f6c307861100e63de40aa80df01aa013c30186911f1201143068107191231b4671811f00da0eb404d83c918f63df432f43ad808a3e4a083c5fd018e1ef41ed860f0c2201cc7bc815501be035402786030d223e24022860d00de041c04d83d107a60f2c69d8edd1a61041e00380150f7a106402286890ed61a5408385670f49041e344876b0d2a011437840c78bfa013c0038f790c3e183c306861d0c22421c3f080730d22055406f80c702da013464483e5099e3b740ac819119160f1c6228c8d076219a444a40c7809e17f484387e10c1e18440398f7902aa037c3018691018e1a5c1d640c78bfa421c02787e100e61a44301860f0c223de40aa802101aa037c06381070d1a0f441e983cb190e34c2346d035044201bc307861100e63de40aa80df01aa180c348804501361a14344877b0ed619ec33786950d1a233c7e58c7d18ca01ec08f8c4b00a608d480f48cf80de011404d86850ef61b4c11090728d1b0114640902518d1041e307861100e63de40aa80df01aa1a44083868c8fc3001c65583db1936328464b806f07a61f840b6804d088631e23f0c1f1017601d40228d1c8f4b409463344198832324a390ccf519ba159c68140c78c2202bc10f80c68bfb0f9c86285fc8e0f236446b82f711d517f61f3804f0bfa25740038c9b1942325c05d81f10e0e110c63c8ca502da048c3df4707800e42ec64c81a500de326c05d860d009a329c62890ac8d2f333c6448c6d03e2047c3df460382b2433a1a2c60f0c2201cc7bc815501be1a4466e8c6718fe0d14661439da086423c66e4345823e3f8a027c007002a183c1dd834505b2013c2b39088809f0d14027825f19c10d161dd8f790c1e0d1430187bd04c20e741d483da8c07183c79083bb210e0d1400380151ef2011430786110c0601cc3488155073a035406f825f0d1a1c1c2b38ccf191231b40d2811f02161a5c3b086b703c2145428b836f06fa349a383c69119c631fc0b681068d1b01146498cef19b605b40d287070d2e1d8435b81e10cc214540fa836f06fa34fa083c60f0c2201cc7bc815501be03543488007002a011403783d30ace319c63f811f020e1a5c3b0868b013602d40ac8c4c8c07001c7bc860d1956325c1ed80750f1a097c8298c95194e07b4319896087b7001c85343458c060d1405783bb0f7a0f6c34885cf058a02bc77443db800e00547bc8ca3195611843d24345800e180c1ed804d015e02a41dd8f790c1e1844843868d0d22055401080d501be087c79080c707b20d12346c3d919450f6e05780a9000e00547bc860f0c220f6c7cc83e11946347c0aa85670042087c6724603815e02a41dd80071ef2183c30883e5009a1c843de8f890c061a440aa802101be07a428a87bd1f12001c02680bd07920054022852b06d21f84036809b0d0a1a343bd872f0cde1d8c4678567213a18cc2cb48cf817a01146498c771a7e00a408f837700a91f863068cef19d233b43198377165d1c8600383e5009a0eec84380bd015e02a47bc860f0c22180c34881550042035406f821f1e42031e1e48007002a0114063806d01361a243b586950e0e159c644902518d91c1e0228c930de3409463b40c7879202bc05480450096031c037809b1f6e409a301c0bd079202bc0548007002a0114307861119563c843d28ca10f1a1ac410d806f192a311c110809b00560ec47f6807e8bfb1a44820451b82da324c64484198ace31fa1ddc60d04ca43021cec07320790d1600380b5017a315c0ac8ca2809f001c7bc860f0c22327c6708073009d031e0038f790c1e18446508ce3009f3f840aa404d82da05c46478691194d001e7bc860f009a001c05980bb017a031c1a290cf19ee01c41dd87e1072e024c0cd8cc707b232f466e8567126e013c0fa839d16150e5e1389020868b3e74063c007017a02ec02680c708320d14866860319f90d160268007018e0d1405e8f79072e09843788c04868b106416d8f79009a001c05d80b5017a031c1a280b3072e184430787d507b2434a1cbc419009a001c05d80b5017a031c1a2860f072e314c16c8ccd0776344c2b389370832031c16c804d000e02ec05a80bd068a314c1dd8d130ace183c02781f516160e0468d4397883208040268007017602d405e80c7068a183c306851b20f23b741cb451b8c1e1844026841905b6031c66d8901009a001c05d80b5017a031c1a2860f0c22013c0fa8a77070234fa20cc04d000e02ec05a80bd018e0d14307860d0a36433c8668cf31a0633740388cfd083218cc663893b000e02ec026860f0c1a013c0fa839d1621146e7bc804d000e02ec05a80bd018e0d1484c87210a361ef41308ce907b241d228dc007016a339c05e9099018e34847bc804d01760d14059860f0c1a146c8148633103202c412f893b000e) (ReplayFast.packedGroup 6 0x146c0038ee1187218cc307860d1276317c80e44a787a60d1403a895d02d201ac30e861104120284253813b07b6091c10e801b00b9146611480b71f05129e0038ee11872408c04d868b0ec21cac258423b868a0ca44ae816900d6001c61f8d3b02760f6c7be823b002a317211dccc1016e08a411d434580ea001c3088c27019204ec1ed8345071f006c01886c504390d16003805d184d050e30d80c70686037c0038281068a0e3c0258c1f1986335c16c8419028641e21c7c5cf020f05d4165404b818e037c14083450b9e0b2c1e9804b018601c406f80c704e6183c30880b1071e041c16d856705b20fb60a18a98871f001c61183d905b1012e02480c70502037c4ae816900d6410420c8c4d016e012c04d4345800e183c30e8611187e33bc6578d3b07b6118c1208cc104462602140c007184e33742c682d88477336c660804903d63e0a104c0750c3a18447d0821a81bf082406f826b0c1a238a104c61d018e037c03a826b0c22086c10f81a9048e030c14140df8c1a037c056907681bf031c4ae816900d6001c06f8c31199e338c02481a505b608240188ef71a0d08266718cf5000e30c430f860f0c1a1874308824318aa089405b898104122624361877d0d0e026c2538d231dba347c1e3897d07da0dfc4bd40df818e183c306823b1dba14642c68419068a037a0a1c58d05b6183c3068edd12ba05a4035846319ae01240a1877d0d0e1acc376838f01360a040b48300871f18441c9838f07862a120a1c06b0d4a050a06fc2db0c1e183476e80c712ba05a403580070c22307c7708c3900920f4406f877d0d0e1acc376809b0b1e29bc140c2810cc1163e0b483290601106616d80c712ba05a4035860f0c3a1844121858f0832089405b89810f6e2614231839319ae026c0d28f4e8b1f001c30786111dc23354607458d85b6183c3068edd000e18743088c2719fa118c1ce813b07b6090465a8981044e313c0188eda8a3314641ce451b80623bda28cc0070f4e308a11dc0c70476146466182db0a3600c477b8cca8a37331c6618cd10c3e18743088243078e312c1d8822512f91466063823b0c1e183416c83e9099e146c28c458b8796404a28dc031019206441bf805e8a330fa4307860d099e1344250895d0c3e18743088243078e146416d851b19ee315c112898513020e444be451b8796146c62780bf21363fe4622451b87960b6c064804902d201ac30880b90762026c84d897d0d0a0894113877b190232d43868131006a0fcc1b8805e8a33257466e8c4d19ca02dc1e5887285b30d1416c414382ba050c638434580620e7409d8fc885b3187c307861d0c22090c1e382d905b610641a28cf71a5a0894231898088331874121860f0c22313c62c8463130231241ce83db806a3bda1cec5cf05850d163078611076225f453f822508c633f216cc61d0486183c2e78cdd189a33a467284630762269462480351dee0b0a11dc95d02d201ac0038c1f1866308c6138049017e0f2c16d81a501361a1c3be86a50d8608241128c0f02ba30440a1c0d9028504d60ba8444818f173c165811b0b9e0b2c11d8007182e1844063807504be087c09a8c9c84770d1430880c700ea097c10f801b000e08ec61782d9019602c482983db215e18c211dc06b068a1844063807504be086c11086b10f1a05a41dd839d04750f6e065836900c108ee003823b18610eee0698658873b031c03a861104be087c00d80cb01620d9c030423b800e30fc1e98c1f009208ea09ac0cb02690d1606383e704be403209ac01b026908ee0038c1f1866306c6078259005e0ec405c8c6100fd066e7f5805c818f173c16580c70776051c04a8106828f429411d41098ace2ab2083c0070c1e18446178c31187e0b6c2b38a9908863b8206fc6a508c6001c0a38c2e818f001c61180959fd63f92025c68b0ec21cac025844319d1012e6718cef07a6012c64c404f825e0172025d08119c100560188fc8800f013c7ce8015000e041c0274015809e001c3de801501be05647d1804b04fa416c624404b800e013c06f819b1ef20054039826d0c221834193819301620fa4160804b190205bc67e4015809e001c16087bd00963f3420c83da800f183c790804f1ef2183c308809500e605540108fdf0c1e184404a80731ef2055400c8021018e013c003801502121c840ac8fa304fa07346244109809e1a441388f80812b031c025808d012a013c0038f79008a18343088c97193607c408480751e0209a410f8221064e067c7da4109809e18341ed82712181041e083819a80974024027804b01be066c85e804e81bf3e74027404b809e173c02580df0d22180c36a8331058d037e05d804f000e1e7a025c04f0096092406f86911f01037e308804f1ef218341248327000e325c126903f1935012e0278f790c1e184406f807302aa00847ef8109018e013c0038015008a012c3068611068a024c39083d3202e162c2c68fb303e224341018fee868b04241e49011009d042606f804f021209a41a2806d00de338a1a2c007002a031c02780df021209a413887210126011404d86850ef619bc1a285670a32333a084c6911f02013a06fc0c7009e0bd40038c9b1942325c06f83c907a63f4a06fc1f1000e3284037804f008a026c77a86891f623262063c04f000e3de42e7860d0c22098c193833120920b1a027c60f018e))) (q (ReplayFast.packedGroup 6 0x1cbe32684bb0c811cb63378fbd20351cae2428686826f032409b8fce8e2302dc01782290e211c9e35b8f15021d1c867dd810e8e37036c087471180d23f5204dc06901351c2e0248f848e1301247fb466d8c0a19b2182c04906091ba603686e889630f5425847078c0a3af2382c6111e4d081603482048e07001c77043a78c0a0e9a380c60f1e05015e022805680a701140294059808a016202ac04500a9016e022805a8adb181c2b6456f8c0e15ba2b5c6070ad515a6303856888d3182423444658c12119227ec5db09f913fe2ed84fe83b701240ed407f80d201fa105c06d041505160358144829301ac0a4407b80d201ea1ccc06f0731078602481e083bb01240ee41df8092077a087c047021d042e023810a821b011c086439b80de0e6a03ec06900f90aae2ef82aa8553177c15442ad8bbe0ab2218c5dd086110d62ee843488671774219442f8bba10ba153c5df054d0836036820c8be717642f946358c0a18d216fc60b05bd11ae304846a88cf182423344078c12101a171c60b05c50b8630582e08bef17642fb442d8bba10b231bc6050c6d18ee302863a8a03176c28044f98bb613e227dc5db09f51a763b9869c8deb1dcc3a146878f061a1a365c7830d951ab63b586ac8de71dec84846f18ef61c12377c7030e011bae38186ea8dcb1c0c37246d18e061b42350c7030d411bb639d87388dab1cec39346cf8e761c6a362c73b0e151b0e3b387588d731d9c3a746b58ece1c22358c7670e891abe3c787528d571e3c3a546a58dea1d92351c6f50ea11a5e37a87308d2b1bd438846938e5e1d8a346c72f0d5d1a2e3b0872a8c331e2c30c46898f121862343c7810c311a163c386188cfb1e1430c439580920e52334c0db008e3ea2330c5df2071197e03a8f308cbb01d4797408b80e2022a289c5e30a250e8e03b83a2843f01d410f421780ea085a10cc0750431086e03a821a843b01d410e46498c1a1922323c60d0c8d0bb630882ec8c83183432046458c1a19122fdc5e10bf510ee2f2843a88ef183c23b44798c1e11e223dc60f08f511d630784748bff17842ff42f38c220bca177c61105dd0bae30882ea88fb183c23e414780ea051a32cc0351dd9180e0038c3e8bfb001c61c45c5800e30da2c7c007186516360038c268b17001c611451b800e306a28cc007182512b60038c0e894f001c6174419800e30f21f6c64d0c590f6e2bf862c873b1b841c7c7670d9d0d1e267842308f50d1639786f286030964024816906020d14330430584b205a416d8661060a0d1635a876b0ddd0bfe0b687be85b33e74025404f8066013a140c0df00961844131860d0662171419341558ef61a8a04dc24d016e1984112906a8097012c348809b0b9e0b1204dc281009601cc003860f0c2205cc0aa80191dee30c4617806f02ae056434880070c1e18346138c132046303c608824f008e05b401682d900f619f43be86870b16026c61983d11dba30e216cc0070442089481a8c228503012c34885cf058a0cec17f423b848a031414a41478c22197206fc007185502560e18ec88097012c3de8095216e051a04ac0951a0a025400387a7185d02562e780df0f4e025416240df80961ef485b80071862037c61f419b82ea02c2083c1a703a5031e08880ea809b026c34587610e5612aa025c0c7009632840268107028e327400382d9182d041e64d860f0c1a3b746518007182e032464b804900de327c4ae823b020e162c0b68c790262066a083c60f0c1a3b7465180bf079605e40038c170d0a1dec3868c9d0276041a11dc60f0c1a05e41f48fdc809b012c650806f018e327c64b895d009a327464d8007182e183430e861107b60b6464a8c99048207ac1118706809b327c0268c9b0092329c6288007182e186c194834307b632540f585190a36311a0a1c0751d99012e063806b0096344c6668cf3047640dc0a190dd017e0a046828007185e0f6c65c81eb049a01243b4822305b2338211dcccd19e6001c617814321ba08ec65c83db1a0908ee1f4806b04760a060b38346847707ac0d080bf0796093402490c88287333468c84631a0a33cc0038c2f07b632e40f582d919e632e4307861d19c2090411188de821300d40304107819206747f584d1020d012e849804a820f017c1b883f881bf001c3088c2305b60422025c0df018e001c0258c311a56348c319810705b2341a083c007186208ec1ed8d068097050c06f80c7000e129c140804b020e30e468582d9819201d4308813b07b60e3c02e410787a625740b485cf08c618cc1ce82cb02ea04cc04a806b000e041c061819d02ba134460884ad01b21cc40a286f50d55041e307860d102e082481180a10136067434584d10ec21cac256404b818e037c1408143094e183c3088345009633a416c82db0ace0fb420c404b818e037c0a184a70b9e118c83c839d1986041c0254345800e308c770907918710a0614083450739129e4ae8169000e173c61f8d0319b634ec06480491efa118c1ce813b07b60b2c6608175034207ac0ce81db09a21ae4397872d0955050e06f80c712ba05a403580070c360ca41a181431862333c67a8d2307b601247be8cbb03d6146428d8c54847732ec67a860d0c3a1844671824105b6425a0a1c61b018e0d0c06f80070c1e18340a1823b0b1a307c66b84630c66205c28d84a68b1b08ec1a28049094e) (q (ReplayFast.packedGroup 6 0x1cbc1388599105e31323e0c4990e5e12ec32687c107ba13923e0c52d102e16d42ec85af05ea202468c900d0e5e161c25d864d0c1a3edc00b87c11026400c3fd84e50b0610041b185e30c594036397848d1a664032404c72f102e17a423f852d10123e067c0872f201b29dc1f18fb6a0130f8c1d14fb7902e1cbc1388c4c8a5b12ec39788170c9a18347db84e5057a10742f2852d1dbd20261389009090620248028b94a01309c45dc8813200b166462650038b5e16c41c8857520031a1436185688e4b1b0c3924fff83d2007c0584ff98ede1d0427c4ff78c2218b27f7c57d07653fb620e85d69fd719543164c9d8066018a38ec55b0bf510c638e84310b7a170427f8f9505511c7638c871d0d621b9464e4fe78b7e0aaa7f2c4eb09f13f8e2d985b51ecd3f861898f029fbf108c66684749fbb16d42f94fdb82ee337a7ecc5e70be1323e79a86f5191e0aa27eac481094611927e9c5830112090a7e7c35300453e262ef8f889f9b390c72885671cb53f2e32985fa9f9319f479a82a687130e2402b4fc78452370a7e2c6531ec1170e27485db0b853ee667084d69f6f107425d84449f6b1b3c2164fb380e2007400b80730206058a7d8c49f078d3eb63b786dd208d3ea61548fa18dca1de479e4f9d80e201d4121823f0b023b6a7ccc4fb1f2b1ac43704f9381da058a7c6cf350cc1372e11382231b953e2678386609f0b1dbc716c6dd0cc136ee6dd82251c591eae3d581bf038a1eb23d5c7ab03821f227c1c4eb09f53e0603b8073096e11e27bfc39108c93df62258f7b882e10ba2b6c2030ad93cbe03b8073091e3cba7bcc4890cf93dce1c8856e9ecf10bc7a7c2a91e631b9438e4f2f883e11ea793c017003e073278dc02700a53c0e32786449dff0a5411f45218a42175a77ac6850d6213e2776c6c30ad53bae12180a7013a0a52770c4ef0bad3b6e00b801f03a53b66624856a88fb01dc0398423098611f2766c60b0d0d3af64118573105d34fe20883c69a770a6c79f4d398946119a699c07700e634c6211847a8ee3009c02a8771040934b6053809d052531a6634867c9a57325c2164d2384ce06bc0f44d2184c2302a68fc03d0115347608a841d088a0f944394d1b8c0a15dc2c48f729a3315dc101877f05bf403c16f4d17836a06dc2eb4d158bae06dc1784d13a0b21cd426b4d0f80da092c8264d0b819e0cec1474d0780de0f443794d0583fa3962257c4d3095d340e2f586369a03033c67ec177016133ee19d829099ef033c67ac179016133ce1ec840c99e3097c11781a9042d1d8e064876299df15145924ced8a7e14e45904ce99a1e1db2673cec70be5339627584fe984f337c058807305e11bc66d981231b3d1b061f386408cf703440618db08733159c3a24013807e040a004c3d30ace095c05c83b100fa19ec36086f107320e6c0048013184e05041064ce3882e3b4a670c6ed0d11337e03a82690161337606b80db1b41336e0738f6899af011c7ca4cd58086143c0e94cd18086008a667c64d0c8133361ef836e998f15ac661c2f504020baa14bc5b10c690a4614b80a10521330679a86fa82bf057c3164cbd860e32ee14e82ea997329a465bc8f70a8e295a657ceb90c6932ae27484fa994f135c3768794994b194c3164ca38bce17d2650c5550bf50b4e32982d31de5327e37a8756993b0aac64dc5bf09fd326601e83bf06bd325e3678688992b128c24084d69927123c20f843a986f15cc61b4c8f8b7e13e2646c7150e8213e42de842c991712440448c8982a6058a643c6850d8615ba640c5d10a26010c1af4c7f892a31f620e843a98f704541624c7985ea0bb2636c49318d931de39a84d498e304542224c6d82a611da635c4a308d131a638b842e98cf179c79e4c6584d20c9a631c4910bc60f6a62ecc5d05513186278802298bb16d479e4c5987d6135262bc4490859315620f847498a7054c628c42308ed30ae2418c2a989f1e841964c4d832a06240584c4b81fa10ea624c6c30d09311e17a832c988b18642d78f3c987f418c2f84c3d85360b8a61cc1a9043130de037806d185d30ce8318f3c98631c8c8278f3c985f13ac2b74c2b882e11aa613c06f07a61bca611c071018602c260fc0190399306e01f81d2982f05e40688f7e98271304608c42308e9303e0658c05806e3baa601c16d203529de211848d096611d23a2c2230e8929be0bb819c9303034c149452d8a5a175a4bec4f50bad25ee24e862c92bb12ec27243898712077249dc2630662233a49bc3410c5924361ec836e91c7098c0678335051d237e0d0876520e1233e069829490e70df41b748178c9a12ec32247e18ee201f23dec6790d2a0fe23dbc78b064d1e9e12981a500da3eb23d2c4810cf91e7e19a82631e451e3e32786428f1b126c316478b853a0bc23c3c33104c60a521cbc1830f0d06060c083968f13093428b85928f0f09c477f474b844e1d2a3c2c29b05bd1e0e3308f4105bd1e0678281d288170f64205477d86ea016a3bdc6f321951dce79481cc85bb0b742e1472d8e5a016a3b5cf0503a91da61c483948ecf0f9c1b7473981760dd439c47658cde3eac0ed4763806a01723b0c27105051d661be83628ea73c2427f47518e3e11923a7c0e30bad1d2e01781a300f641bc10547458496068c7ff820a8e871864377832c8e7705ac3794739879e0fd2398c64b1de5) (ReplayFast.packedGroup 6 0x45727e4c5df1f9124ae0df892aa347080461751a19e9e10d28bad1750e8d467e14e8cbd060e0b3c2cf82c2a33b070c475502f89d217a48174a4b8892292a8cdc51306b231828cccf950559465e30285e722d146562a38932a3271bbc31c51918df61a740954d2b8bba34aa8c7cf3d0ede1d046295139810644e40b1518d99820ab28bbd1770551297e536858914bd462e2a290cea2e317a48b851898c0e268c4dc85752309461e2ba85dd0d1219f487086c50dea0ed41138c52a0eb41d430c51858d0a1b0c8c149a98ae626a28c1c4ed0b1215a24b4c5770aea25a28c0c29d060e0bb25aecb5d0af615e44d54b5d93be15f45ae517f838a314a4d4c5770aea26a28bec7470e921b94367917ba2ee0aaa8bcc44921cb3f8c87251778b8210ca7ecd0871d8e3f628bac6cf086945ce0e18caaa2e314e42f9516f8dc61b9436786190b7210ca8b6c5791b9545ae18e8644a2d3177c619511b8aea446a8b3c3df074545962b98686a2c704fc234516186360baa8afc1c322bb181c275857322b73c2427d50018c0e13ac2b99000a2b318342eb49498a9614fc4a45157a2323cf21d3d11d074d45562a28a16a2a71814670515188a6115c442514f8bb2176c52c514d8c9619128a5c25f043d4526010821f015e0ea28a3c269228b05f419340cd819a01828a1c6c7187b04fc61e4c578892315c2fb5141889217da201c403016144fe2f385f4a27b1784328862c8beb03c42fa4c2f8ae630ba89dc5c1054d06160c280b0a2730634081513781da04fc0b15135863a192262bc76f0e2a315a863c64f0c813d067a087849e73182c69dc5df1a7516b617b846d1e721e122d5c6cf0e8d11ae86385ab0b5a15bc392846aa18f1dfc643871f218d44ce7688c2aa26306dc0d48512a25f11242268b16a25b11242268b189e873d0c31b50e59e7a1dbc36e871521c944ae2e0842ea2530344208503ba07617da781c30d1e0543de30290f6a183179c8608756a24f1dbc2fb50538d0e19f43b78f3520a617ca892c5bd190d325e64b8432a247162459251218b122f4a88fc589172944762c48a5ca23713b46435119a0861dba88bc4171fa9445601182a5222710942eb4f3b882e30ac79d842ca22316241d3510f894641c2886c04303a5442e660832ea21302fc3bd40958a8e0252883c449086944161468246994b1784652510381560672209c4130bed33a66748f3ca203100427250ff8dca0aa287ecf35055143ee2ec85dd146d43e60b980b0a1ef1a1c3b7846c990f181c64350f58c0a1a1c3b78fd8a1e7111c2248b22a1e3097c14a50ef8ede17c2798c4351e620ab2876c5db21c143ae0d78267043d43a62b98bcca1cf15cc5c650e18c0e15cc87050e5885e438e2e082a8a1c313ac64350df8c0a43762f38c32a0c7418c2fb49ff8c16181c4ff50db888e112450c50d78c0a181c5334ff994ae15cc53147dd88ae1f7204dc0490135372e29c8ff89b77372c6dd50d1884631c2257c3cd095d01fe017807e9efb120c7be50cf8ae63f927f6c5e51fd933be29c8ceea18b034c6794d0184c63402635c48118d51ba612a86e8896305c425847078bb21c1a77cc4811df142f624990c499cb123c85e41d180860742629c57319c91c062498c52840b02d41024007800e1c02859c64f216511c60bf8470a19b192c2fd50cb8ca23bca864c64b0c85431e2de846aa18b054c23c50c387d209ac05850c1a09e17ca85ec153212142ee2a785faa16f0a7416150b38626190a858c53d038215ec65550af804200640e950ad8baa0b1a855c26b0b41429e1f481830c7e133a627c1a5189d42962618c50a1471934322509f9d2a3a942b38e6ea13b42745f4857916c942762ba857316bd426e599857d1365426624a843aa12f032c14a4ced88860b1a58fcb2319da2c7a238c0e908e142567c8810ca127068412c81da83a308bc28781a903a1424620f8476a11f175c846c4f30045197629387668b3f06bc32e459d8b3a02bc2cf508b9ebe09840f45089806e0e2c02f50878af213e27fcc5e909d23fe42f946ad8cfe1ab40e350858906105c2165081890641f620b907ca0ff18d475d8f3c99c3338426d507d8e2a10b280dc0d7203541ee24e8c7c80ff08a403f50798eea17da83bc33d0c590fde33283f6a0eb1b941564f578be63d5c1544003817607c412686f319ae19bc0018052a0e706943854ff184a63fc246fc1ed11bd41c6674846ca0db431c2c5506b82a640527bdc4831ef53e867d09046a0bb07b471b505b86e21582829c5b50551412e275857309f5360627785129ae736046b9504984b21efa821c6dd055941062f38634a07f0bdc7ac4f9782ce3e5a81dc76f20731b741535037838619827d6cfad0bed40ce24384d6a0631604316502d83d607b46bf502b9f2a0a9a814d06d0509355e0f881251bc132be6ab81211a911c9e39381e08e6732bc39950278656409637787969b0307ac6c050238dba0aa280fc4930c5940767989046a03307c40f68e2aa02f09343855015853a0bb2809c1a104b60772018c0310182017a808cf0d06dd40162958c0a88e311c47b4500382e2097484f471b82ce1c6a7dbc04702de4132627c25303c1043e0b6810e982712441cf8c128fbb313c2fb47c18bd2205c39782710f82346455587dd2009346618e881690130ffc27247c18bd21f045f987c1102e))))) (q (q (q (ReplayFast.packedGroup 6 0x24b294ac6090c0e2dda948d259252a045416a5289a5124a9491c835906724a6a944d2a50afe0d649448073252232f2953d2a70a694ab64a1854b16314a9e1b685a2a5134a9c1a592890abd2c6e225844f16354a3e5c48453160d4a26039928f029e4adc94452a1a542114c95652b78baa4ad622082ca931f263c0e692b385460baa958c5df178e2efc4e68d1b17754abe2418baaa55b24540df8996a55701cc954c4f124d94a9e18392a58cae48e2951c5d309e243f2565c48709062eb2453c8a715954a8649481bf13694a7e493848112514a7630892670bad4a6e1769293054649b294cc10324f94a5e2f48b96a1b709ec1954ab7975a105c5c348bf917e28645288447146d22fe45f90db08a6283245fca11089a28b2453c453156d222e45f888b088e229a584cb090892114c43f4b099612113444e4d3f80e201dc04e80a91a7d4a5618e928f216d4a4e0399272a20f121c8834f3b89063cea948d13124d94a3e2cf928da4ce0baa945c1b9042a02c2944c5e3244544fe2408b7a9613220c58e8afb163644fc584528780e6007c87e42ff84b2047c05d82fe8fff0d6c3ff841d246a1f34936528594ce128c52052838bb21a1a940c6090c0e290293fd21d144a290c531923f14d549f6930817705d949ee47b854b142d49e62a08a5ca0c7176483152778afa288a93ac4890902287a3ffc35b0ffe3d1c20e923524da01cc937830d24e70bb4177807524cd49c6039807505dd3fbe3628feea4df0274052819ca4db499c935c02324d3053c87e526785460a94011526580e601c40b1526389e206e279bc2ef00ea3cda79fc5df1e7d49860b180c30339497e3048607177d31163bc8c44a4bb097c10c4f378c9e0c3479b82ef24b709ac3215259853a0c748fc82caa4a31dfc38f8ebe8fff12743ff841f19ca054c23d83e106aa0e8a91fc39123e548d62f18611054613c42eb47ffa4a220643ff4833906615d42bb89b0906727c42be8b6890332ff42bb89f48fff494491a835515821ffc40c923e8fff177c304834f0d0a1ad4419925906aa1ffc91f4833906648fa92cc39107660fc459752578692104292ac0ed169d49461aa9251243b48742ba85771359494691a85df24a2495492b834f24b21f9491f525988aa3d1c3cd923ea4af495c1a7925907e22c3292cc60524ae1224670525786aa1fc491f52558bbe47cc1c883550ff648fa929c45519c149461aa9235241e4944408923ea4a30d3c30285df094649449298f48a1c7438c233525387e22ca2928c3550fee48fa927cf47116149362768589198e340a925cbbd0aee272a924cbfb0aee27ca5b3cb670aea15dc4d74b6793de15f45b351a78402469a923c54f0bfd491690e8575169548d691a8baaa4870bd4813d0270c6d48d691a8bd8a48306fc153523f86b60d3c24e85e30c22107463e80f9247e008c15185d6a47f13c42779010a46b0d5491a523d827e0804235523593ae2d5c1c88485246948ee2bb89d688bb14fc23690f70eda3ae422e91b6a473178c2bf91c0a3e71204303877f0e3e1a1436184a318d63f5409f85bd0b6615bc336820123e548de78281cca46b181c2ef85770d0a1b0c5f0918317a648ce27791ee9f27177c9144bc18c0a18245e0422d8bbe19f43428f35071e0aac11680791f2548c609f922f853a0c74176522d853a0c74175522b8c1246d2914c687244f1be41975225890e12045bb52238c22488601182a3211d487e0e28f0aa43b2d942be89eca437192c3205219827e46027d4cbe90af627b25a7cb4f0b5e16ec7d4521788da4856764876f0b7e40e2909c5b52055484636a85790d11483e2448481169148360768c7c893727545e5857b093627545e581c5241a10ec1a480fd162e116445d520d9e7a1dbc3a086dd1935482e4f8857b17d948267ca8caaa3df18448f751f1837e47c25a2c48909022d12470c1c503862382903c1c523c54816902848509022d62902cbad09122d32901cf351fcd480625191b6a3ff13cc2eb51fd838a070c47451fb9442121451d51f98b3e0baa87ec2f105da09a410c4b4f8bb243f2560cac1090212245a74ad38bb230ca560cb5b090a2eba55fcabf158212145694abf8902122455f51f796a212145d251eb8a8a114c8f584faa3eb08046434c3f8bb230fa8f9c2f505dd47c62f39156a0c3418479e51ef853a3fb28f6c1c122b947ae76385f0a3d301041b050c18a7e43048c150fda2d219f42da90fca2333cf40dd9118a3cf03b48f151e5837e24f28f1d19918a547862da903aa3bf07044794f999f320ab28eec29d06320baa5eacbe323062f528edc4a30e461e4c6358c799eb204fc63c51d984f63ad259ccb75090a2ce28ebcb7d090a2d028eac5e10c220a742eb51d3936612044da51d18bbe1a1a673c57319ce3f928e7c275065d473635890b09f6b3ed43a348d9838a070c46c51cb9e123f928e4c483232d471e241848b143d10be078842e9937326c1534667a38a17745e08a6713e22ffc5ee86090af607142248666a3631b948d851c58906121c5d451c3888e10b28e0c6111da946fe241848b169d46f637a86faa377010c1b151b98aee1a223cac795236f16242f58634a36b105c69551b38892465a8d8c5b5054d46be2ba9196a35b120c2438a3a9687120c2458487168546ae2418487175d46a607890e4a34f04fc17751a5838a) (q (ReplayFast.packedGroup 6 0x437c52348ab843229a457f8219149e1ffc68d8a34912f28cc533844921bd158e0788f7c84332bfc10c85631786497c5b385df0ffe18d434486d51156105c5fc88cd12d22be4225922f027e3afc8e3889695f325a43ff863524be177c5b386890daa48c459949698ffe18d492f88ab17f223342ef8bd524be2d9c34486d515f204fc14e82f1040225a45b789ae92d30e4488b911b12d12dbe14e925f16ce1dfc3578b6f18ee0dac5b14bd58ffe18d492f8b670efe1abc5ac839106d62f52466cb670bbe19f479a877f1d721a2436a8bdb089623348b191c7822a49628b1cbff15f2128c59cc13f13de0a7417682f51e8a16d459c82a697f322ac3ff863516ce48aa59cc1bf12b525a61b58bf891571ffc5cf456395fe08642b187ff0c6a49144558969089249142ef87ff0c6a2ef43038b3896e306a492e49698ffe2de2455c969175e1ffc5b89259022a22ac796c451235125a62ef8fdd13861dfc3578ba90bbe0a7463b836b174d158e57f82190ac625a468dc7ff0c6a112490e922a92d325a45ec929f082e18242ef87ff0c6a1a2436a8b5724623afa663c4a10c8925a614e87ff0c6a18242ef929f0efe1abc34486d517b2105c66383911d7e04fc1788201190e16c42df90fd0036177c33e904f0be63cfc29b80ed12d22c02663c29d0bbe269c5ad8c7706d62d4a63bcd1b0b1213b4663456398ee3cb43ff8b0f0c1218d4917922d027e08042b18b989e5b31dc5a187ff161e18242ef8635053a471c1c891d30d121b5479684571152476c20a923518e243f42509162a3b73afc09f82f105da0d9c0c68fda9e5b177c30486890daa0e448ed813f1e5a3afa8edc29d0bbe0bc410091690b62321a8e9c5df23e5471e14e85df173a179c251866d05ea0bac2cf82cb022a437c22b88a298ef1ffc59e4b438ffe2e1231acb430c690ece20b83f1076642141c88715250a31da892c41707223d6e22383b387e210b41d986b50e313cb62d991689dc3114c581446587220ecc1da84d3044e44942324ed19e5a3cf2587cb0f0afa15d44dd4b0f967615dc4d1492d9da2474a10cc7ff043222fc57f83af21f6471c4599281053a1844343876f141e24b45224a0f916648aa4b4c62b168124b68e38a0f1eb634ac7708a3e916725a493b8972875f1ffc51a421995fe0ebc3ff892d24be48145b385df116648bc916813f0d121b543768b33043212848e98b4d161e0fc422384d4a3a7105c2034219a26a09ac10c4b3396b22adc5d68ebf17b522ce3ff892d240a2d9c2ef829d17be2ccc2cf88b322832e0c87e4b4182c6030c04548b3a4be1a2436a829d027e0b9c57c8b4d161e0fc492988b3166b04541654b3396ce177c92f86890daa0a7430882f105d604fc17a8af9161e4ac42238af1082a34aa57ccd3918562dbc1c88bfe925b497c9028b670bbe2dec5c38b9b167e0e448f98ba3245e48f491643af95fe0ebc4968b4323022be459a8b4116653fbe18390b69863105c75f421984322e0e00d835e9683112409f8833248a179c6184b3395f22cca59accbd0b3e0c1c2ef829d166a4a7c5a18af921be4af259acb83059524b61d7892d15f332f414e861124b23f8485984cb087e09ac57885a0925b0ebc8c087ff15fe04fc65e8201166a4a2431a85df15f24a545a08b7d0ac62e721d7caff075e496490e892d1686177c7f7844921361dbc79e91278b5e2c1a84dc7150d0e41f62dc842c9fdf177c5c18b391fbb18243038ba8970711342288115110524b692c921d0ffe4a5431a8b83125a188c221916a9707177c30c86870dca1dbc5c1492d853a184429b8c8115e224b25c1cfdd254217da59ac635252a2cd45b88b832572158e1c8846a875f0a7457f87ff0ac615c459983ae9dc310545784b339782177c5a18ee1168644b486f43af9782177c1d786358c6a12242408b328c6b2cd42428b708ac72bfc31a856296134204922463596862f042ef829d0ffe184431a853719022bc4580813f161220cc770d2bd08922ce66198b078b6634aa580d2a30e0a144a578c5e31dc118d65a18bc10c6a20cc8a04635968643dc236929f248a1dbc224907c8ac71ffc5e085df053a2bfc59c83afa24e0ebc5a0883316fa2c1c5c489c1173a1a241f883911fdd0ebe2ef91d315f2426c1d7845315e215d458043af8946179c79e876d0eee413c75c86ed23b618d426a8563075e2cea57cd0df08a62bc457c923f1601474e2ef8b35136a2bec5b88b832572465c1c8868906e63fba893cbc123a620cc5838b890d0e114c89351d38bce43dc236909b25721db482784a323b63ae431a8563137615f459d4b39853a2bfc3ff85e30c22474c29b8c81257e14fc7708b38a57f2bc42448afaa3a72bfc3ff91d2a2831a1c95e876f22812f063038bc0a57b2d0c58e8baf089a48aa897cc450dca0a9c2dd85b518652c265a185e716124a7c9228449186330c469c4b098c0a177c86f877f08921134228912f16123ae46388b15257712848db4d39882e34e294fd29f0aea15dc4d3529f96aa15f44ea492da53e24b295ccb350aea2e0a94fc53f0a8224528e9d1d723a62afc23687790dde18e494f4fdd9fba0a9a95bc4c30e012bfe1a58afea54b492c3434f29a54615fc2898f2924d92c6e58d888aa5231124226845111054a265cc857713792bfe94492390c9e15fc24f8d3f06b24a42496caff0a96) (ReplayFast.packedGroup 6 0x3ea42bb857313c148f63a084fe8e671ccc26b422d838a08b2918c4eb0ad5450657289e5176e45044a851ed82a61784211829d1a2b184468a90fca3b70b4477951cb8c0e472a043c0fb010e058a5adc5e116b5474e2439162a373121c2408b72a347121c2408a2a9073070441c48dd9e8e23728d0c447210946268158f828d431a8439e517b8c12181c5d951418902259a892c26b21913bb634284eb1dd9430630486071779419e1968f7d99820aa27adc64b21923d3e1f486449e7748c487e44038036008408143fb87f6100a79bcf471375219e7a3886696bb14dc8664a3d82a649f24d4c0c900c91c661c890851e761c6409f86c323460bc2478ca3d12da47b4478498b93522d72487c98b0382243a794c5db22b93aee30385dd1a373c246294ca1a0ce111257fc03902051e5607891a0875f010c0e6421984321e541d742198f2a293c3ca8a630432054c3ca8aff194248e43258f290bf2153c2aa859d142e111c535911d1d41328610c870102a6124c2118baf89820e8c23d4b058aaa43323ffc60723710ece79e8ebb0c6d08661d987ff2472192c10c4a1f88aa2c123ffc7ff07661e5457f8a1f149d28462278a10943f298c31a8a351486192c50f4b758b0e128490d4a1fa43a28948928ca1142d2856135878e925b176486f43b387661e5452743b387660d2c4964a0b95de25844fa8967a3261862496c7950ffe2dd451a43b387660862389c13f1a71117622e90c087671e543ff8baf0766153c3ca87ff149e28d45358a630522167488e8a17088e3a2c4ba8a0904f623da1d9c795149e1e543ff8a3507662f043ca8a43090e105c4968447085a1c4c38f89671a7204fc7944967903248aa496c4870bba1e544b38a1b142a3ca42bb84a3027e24b21d9c3b30f2a282c5104a0f8e3e119a505c7ff07661e5450e83b30f2a287c3ff863507661e545058447141d282e3ca8a0a87671e543ff8a4f07560ecc5158b758bba49fa1d9c3ab0c6a28d41d588b307662dd450a4baf8ca648e45278a25116618d45218a17146a0ece22383b296eb0e442ee841723e63d6c50d4b439e9a4212391c7230e2e42123cacaff233e1e52580c3f11605268e5a0898f807a058a446c0f11e9e3df2440c3f124a51e563ca8aff0bc62d6a3cacf370f2a054c57f84930ffe3ca4951829d23aa43f458084270036188c94c8b41027218023cacf37131e2ebc79b8b430bbe2bfc3ca87ff053a346c09f8bc1243a18d44d147958afe2ebc79b8b4315fe1ffc14e8b01027e1e541a5829d250e0d642bf8bc10ffe2dd44468b7d090e4aa4440488d89022e849158447089617fc168888c96eb15fc14e8b01027e0d645e085df0ffe45048c4877f0d5e2dd495588818bbe19f438b86190dca144c8ea81bb082a45ec69580f1088e220463bc2d10bfd2dd64d98c7716e946263ff848716f1450614e92870902128c34486d52552119c20a91d4975f3cdc5a1914115fd263e57f84ef0ffe47544c78baea2b30ad4175498f853a4a1c277857f06b2144c936898f034e0c6495351418ffe177c8ac921d1a3604fc8a0515986960a742bf8b01027e1ffc9129141251220649258d390e461c5c8428447089617fc1688886a28348945e086890daa2e645de8d3917f93cde8ac91410ffe456431a8f3715fe153c2aa8b430bbe0a748ed8607243a268e34486d5134646245b68c311789462691e89c09347181c34486d51346497493b49a3a47a46244d183911365456657f85550bc615fc24f8d3f22b2054c951835908464a728acc35915fe48e42fc849f1e6e153c2aa8b430ffe0a748ac813f23a545668ac87958c2e4a2440c924b0aee34e425189e70daa1e528acc6070bbe491424386890daa45644fa9277890e34e44e551598bbe0a4492e8aef12c24564597525d8c0e121c3bf86af0d121b5463b8d39177149162ef9163137a48f65d086070efe1abc63b8b94a2c712045bc4f37a2c63cdc8a0c1530ffe2bfc2aa91409e6f2bfc2aa9163243a2d0c2ef87ff17323cdc8edc13f23b548c600d80212531476e3ff9141853a45028b1cb430ffe2bfc91c85f9173215548b151d3853a0bc487e859f00420b1c08a9298a2c70a444f68ae912b22ca48acc27b088e39f279bcbc1090e1a2436a8bfd090e34e45de4b4395fe178c5a18b5b8c960a7418e9259245a45ac864865f087e45625a1cbe116862d6c2ef8aff17b2458c68dcf371a35458e302929f15fe153c8b186870efe1e4435791d30e0212848db8bd2a3a72eac5ab8bd30722460a8b1c7ff16df2dbc5c24b4397c215fc5ad8b431a370a745804b4386b22bfc5ad85df16862f64303923b0d0e1e442a7912125360bd46818bd296872bfc5ad8b431a364aba794c49f0afe0d2c1ac8d3f1e51446e2ce8e349a374a8c21191d496b7054c7ee813f0bbe2bfc3ff8d1b253e18d4344877f0daa1abc5ec8b8516b62eac14e85df0c22105c75f89a718ee2d4c2a78af1175f2ebc79bc6230bf52ebe2a7836b19012d6e5ad8c31175d346e57f857f06b2346c5ec85df00e64aa44eb8be102a63f7491d877f0d5e0a7463b8bd324da153c0f291310a6a0bac13892a69a37054c9578b4297f312242438a1c97ab0c3479b4b6f89162d5a57fcaff04312cce302860717fd2bfe0a9829d21fa108c91a4af98846175a4b4c3e1074522ae2448b3c843308644558a42919b))) (q (ReplayFast.packedGroup 6 0x1c1487e859f045918ee24385db247e101e75d81c5148908b627585db090e1dfc35782f1040215ac343879105da0bd40db801b249a127c89c831b2516101c251866d0b6a08b41b68a5e880f0db45dd439385f2448424385db02a6124c14e82f1072608044f790e1071a34c21c9c2f902522ccc2ed82792242121c30c86d102a60bc4100839314ca2bac7a4895a8727054c87e801b05da0bd417c82790bb604a45999121090e19f438b84930726101c3808b41094203b433685b30865101e9438b5b02a60bb417890fd003606dc2cf8705092644e418d8c1325150e4e53681c51d7509fe36586f884f315ec2b989ee8253101c10c812913a229345bf8a49179615dc30385d9256e2e942418417063a48bc91691c7027e080445b8a330b6217d2094c8a3149a101c10c8129090e112413c897121ca03c48e3884e84f3293410c84070252112424392b704f2295487280f1238e230213cd17b0892121c2ec85770efe1abc18e9259245a080461985b10ad6161c2218648825304a495b91b8825326dc5c585770c0e2b3440188010bb21ffc33e86870d3e1bb482786f9256e2dcc9179259245a04fc082820108d60e441c991c7113e18ec22b8ce1065a09fc13c84d7025217dc0b883770ef529362038a3b843222ee17c8bee880f2eb495b84071fba176c45d89d512de270c2b984830d1219f43678f3522ee03c48e3884c917715ec2038bad156e4adc7ee85db147629348e281c5225e11448e388ba94774abc2bd8a3a975b101c5c24ab7a56e101c7ee82f9170e2eb455b8acb063a0be45ed89d909d615cc2ed922f245a04fc1008a338ffe1dfc36a86af08ce461c2b54407a56e08642038bd514661124243897521ca03c48cf8fa92339467e8e3884aa33b1124243922aa2c702fc1fa4a33880e2f5422484870bb615ec18e9079245a08045198a62a0f307148974bd5880e121c95b85db05f2497c5ea897713de27342b9867d0e2e158c8e3885697ab0be495b925f080e121c2ed857b17aa19f438b8a690ac6471c4684bd585f24adc5e14a338af6112424385db0c0e1dfc35792310b0e192450ac4a11f7126ee3589078880f4adc203912091473c0c265830d17aa05340398cbd142a2082203c31d137a458c94a89bb0bb6471c917922d027e08043bf86af080e161c9188a331146071422b912e880f176c34486d50c9212845bc84070b6630cc8c7c4571149329e65385f6a30f12842c38648a2430be45cf493f8a72151c49f4f938402161c2b54f83a31e10ac8f149bb8af615cc4dd4f3b840208aa763c5f1194f3b1c7c14821832602c2403c2010add1d463a8873e85f30be410c8bcd05f22f6479d91ed05f220844eb849d194e201c8fd4ca78ae6181c51dc5db0d0a1ac46538c529043275c2ed86070ae618d434286b1170a28ec4108b56947745fc51d48218c0e208279dc2f913ae0be424f91ed149e071479d925d17093cee0e28bab0ae6181c2ed84831a35329e0e291de986f0a748fc90b696fb46ac5c44b5b804249a2572c921090a24d256ac07701612b0e8908be085f3467c17c4713838a1c4a511c5370bf5282e2438a349357121c2408b7c924712843fccca71e891c4e8ce897885f32d6c10c91ed17821c4c4c582f9168a1fe45da8bf116be248c52a89df0bbe1dfc38f829d103e08044a581bf04f63b12491d23f0bbe295a3fccae115ca2b0c56a923f0bbe281217cc2190e26262c5ad91ed1782176c79d8f9314160be491f84810bb62f043bf871f0c321b444f6927f053a207c1008f4912b10be624085db0efe1c7c30c86d105f2288c4d5829d103e248c1008f4885f326b42ed91f30726128c24085db0efe1abc61b8a250ff2469417c853718ee2252505cb5b0e2608644c591ed14153e4e10c8b5b0e263cec2ed898b15de2b1c91f8ae89e93071413d822a9e7747b44e591ed177a47b45ad87130432262c5a584890bb62f0434286b122fe290a410c391230d207e251848105d60bc417a813f0cda16cc2034807838a4972389cb5b23da2f0410c83ab1f52201c5f88ae3176a2784410881f17d2128c2408a570bbe1ffc8f986d507260be44618f47234e1c4c5c642f98bbe1a1c37c832d1f723d2419782f905f61154884463b9f2628ba14bc4a30bba1a1c31d8791052d201e10c849f1f522d6c8f68bc10bb6282c9228481100e3d1c79d922317313cee7a384810bb63cec911c77f0e3e34e409f91a69e77176c51a92851379201e5ad91ed093e08647d48a0b1782491425184810bb6201c4658fb9089611545cc83491651201e5ad91ed1782127c10c8fa91416491494c926f094612042ed88071e7621542258fb89e7710a424085db0ffe1b5469c813f053a3cea403c4a30902176c4038855137a0d247dc84551339201e25184810bb6127c1d585e10d0e1a148f987910d6201bc1c991b7100e107463e80f90202314c91181c514b9201e34386f9114a201c19682f905f63ee47a4832f08aa09fc3bd52998902176c5048ae91322493e0e28d1aa48b176c4e58bbd1486071492288b1249e474c942d1a524ef14dc63b52458bb649748e9924516f149768f38c7c9417176c5e08bc50902282a8d3c29d05a23d742cf82f0a257112c078867d1e7e1c5c895463b89461204343877f0f221c7c357863b1a7215ac17a91a6a4a7121c922c0f120e937f608f8dfc9f53) (q (ReplayFast.packedGroup 6 0x176486e85d922810e4e3548469010e086440183930aee26dc4f289c50892105c2f3866d8946225a1c9c5d90c0e1b142248457136e2e445b9889f0ffe179c25181150daa19b440f82f507251b162ec90dd0bb2296c4f2912f037e2542354c29d10ae04a224dc481176911a610c88bb010f0a74043446584ba0364354445d8ad21c94234430b890a2d52043c08708ca0c2c17c82190ac611747ee8ba917b627542bd841d0e0a12145aa849b0bce215c5ee445d8d8a15cc043856308ca0c2c24e85e5250e176c308841d10a2179c43389c310ba170468a813f1146269c1a483571336117440089d29147181c242925090bb15cc303885c90cf15cc36284eb08ca21442f38095010e181c2b1830b038a1c1476485390a8a24d42428921083a1794943861106920d5c4008b1490a3021c185885110ae276a42ec85d13360d244d38c7d090a03b479f485d8a8a339a428c0870d8a13ac2b986070ac6119418581c50e0a21442a28ec910a7484c27d485190ae2b041a48b1c8d8b0c2c17c8bde810f119418586c513aa07142bd808702522f742f392170a8e25023bdc5730c0e2172362c30b08ca04a404388030d8a1dec2b984eb0bce025447089291d92113449f836b122d1dee2b986070bb6276c5be924e8d8b0c2c2328087025215cc40186c50ae613ac2f3809511c224a47c191968d8b176c4ed8b7d20f1158e2f2841f02a63452232ca4f0617158c3bd848108ca1b1422b84490616214425188671e6e214a433c5e70c12176c2bd88a290a3219c185c5630d8a112422b84650ef612042b984eb0616179c2518095116e23745ad92870c2221242f2849d083a214463e48b78bce15cc30485db11470714336867d0d120bd479a86d505da0a9c09f85c108cd0c2e2b985630d8a115c232877b090218245ad92870c220c2c2f2849d114631f420e8f4710a304048478dcb10a1228e2b9885d8bb6493a362c4650ef6158c10c885d116e3ea445184a30bce120479e86c50b7a025447248a38902176c45148b790ba219e232877b09021824185886710ae27c2433c57b0e092176232877b0ac6219c42e48978d8a3cf2433c5730902465a42ec30b093a15cc232877b0902158c92a8c7c8deb105c362c76f0eda416475c8c7908cd11963bd84810ac6176c45b845708921b142bd846510ce225a362c96b1e8e210a232c4eb0ae6158c45b845708a61dec24086090bb6256c7a3885b0ffe0d2436286d50cfa217437a846509fd256e2b188b711ab112451a48b78ef6120430485630bb622dc4b9857b112e215c86e8a66912f04a444b48b78ae61dec24086090ac6176c86e88b710ae29aa466c5e719d122de2b9877b0ac6176c185848121bd22d64dd84fa914715ec86f4861890e249a3bdc563250e176c308877b0bca12747a3841d1a2a054c43088571782228c2f388b51392212c2b9845718663cf4244876f0eda26943aa8eb906ae493440089c6916b071445a845718fa479c45748b58bce15ec3088fed09ce071479e923d0edd228e3bd841d0bca34540a988571782158c43086111fda139c7a3924b139e22d40e2870508ae2b041a48b1123d615148f04861883a179468a81531e8e4a1c2ed861112da2904430857b08ae215c52388cd0bce49d479e83570ede1db43aa8eb9249a200451f48578c223fb4943922d20f606dc080926c8ef7158c094830b1006215c3bd85e70af622dc22488a316ed22de2bd85e70bb6437c9128487114713ac04a892690af176c4b68a2b234615ec22488cc90072d6c0a984230e02124c17690fd08f61314260831900360e8c89c8c26900347fc936477b939226cc2b9848723651c162ed81c50da3199c33e45638ac6120430482f914d209e42ed867d23fa199e37a8f351935158e17c8563052e2f0a2b1c0870bca0be413c8b5b250e176c30885630c0a107468a8153148a27345df81c518a61cfc3588eb90d5e1a14926920517760d5c847463b863a30da2b1c56320f6021a2b1c08705f203f416a80870bca0be420e8d15186e054c18e8bc68727167c1654297a50e0a5a185c0870bb204a417c830b178226ac1c986670ae61a14358919d139e45fc5234393935617644e08b9d147246548d2430b810e176409482191742121c224830b13e2482c83c8a668617021c0948ba10892121c0a982f104021764303857321c20e3450a90bc810f28ec17c8bdf05f2021c4f9429782a60bc438290fd0b3e054c17881b705da0c2c38084c103264a2a043c0872242121c17c82790bb604a4599822d052e0e4c5df877f0e3e486469c439385f209e45998a69038a176c2438d1a852f121c2ed8b3314da2f1c33e87170ac6063c46a422d82a64602043d121090e0be413c85db02522ccc1c9822d13ee25dc4f787c3139a48fc3bf867d052e26bc38f87170b12127c69c856313d204fc42b829d05da0bc438290fd010e2d6c18d859f036e44e41b6928a845b0a7417c82790bb604a45999121090e1dfc38f86190dca1a1c3c88393045a2ffc5328bbf09462ce469c422d8bb60be40948b3304f24484243877f0d5e1c7c343879107263004926863b045a2d345138b63052e34e440f91a50b0e04fc2cf85370a6a06dc87e422d85f2448413c8129072630042ed8b33090e1dfc34286b10e3e08b409f8d3922fe2912116c2f9025244841c98c0116b64a1c13c8b3305e2) (ReplayFast.packedGroup 6 0x307a507ca0f14f211345454a0f8892283a53ac5d921e921ae224886a94db09a410f4a67839e41b2532c5670415297e010860f1ed23e3c0568a55980e012a36fc6df054d29366c38e7d03e23952523c5df21f5291608a8f5d058a290613681e8947f0f941b74a3b829605d40754a3385ee0cb250fd0db19821982478c493084e05445d7849311e211dc1d181511e1925b64b68df0942b27642eb4881891222024b5c96b1ac2406470d4a0f88a629d2503c1bf0cc127be050809f064d265e4cd8449132d276614f89ee937f267c4ec8447137d280e7a382d48b4f028405185a6938f108c478496b938e25aa4fbceb11d5218cc75749ef8542008a4f4ce851b2207c472e49db84de07a24eac9d510fe115c57d49d588a2112444143b38bce0eca4e7c5e720fd000e0248002939b05e493049c99caa38e40f68d8691172c6c4458a1f170d271e0fb81eb1ad927166c58e8103e239624d9cfcf1177109445d4973893a3adc01180f9087525c64b98971251d26be0448fb093570454164498b8baa0b0a453c8a7157a2b442238ade914f229c2268449157125ce5988ba3088e2f8a4b8c44d08922c724b6ce05023e363a4b5ce45203235e24aec0410205256e59783f116d9250624c913c8e9f03843a7418d814602b40ce4185831a0612487c177064d1dee3bd8e4503ea35e2478c49308e923767c2846c91572dbc24388aa91770a842eb489f884e11da3bdc1f303fa35b2382ca2507e2285a18fd1bf23ad06de40f889f0e0a27b40db8705010e0c7c5cc84510322232a18fc31f0e0a3ea42028bc10bb6021c5cc877b177a120c30c919312b11dee5038aeb15ae071432885fb090614dc78547059f5206dc18f84eb0e0a1dec4ba89f50bce025447347ff8bce339a3bdc31f080a021c3ff84511176179c3bd819110d11dee0e28f830ef522ee53588bb17891ffe18f84eb174228d42f38725812a24ba382c405010e1c144de89f30bb619442fd853712ea272c473848322bd1c1638281b71f5213ac18f840517820a742ed80870ffe1c9424186850d6229a40e284fe8fff176c32885fb0a6e1ffc24191a522ba070447b47ff8ffe10ac9038a428e0b1c145cf48b7838a3e62202c29d02a60bc487e88b7042a1012462c38d1df923061038efc863f0a7418f48bb89061dea45bc189010d22b620b84830ac5224629c8a5c90ef158474f431fa50e021c1908891063e21da0dbc1b7113f1794043829d18fe10740ab8d14912f0b541634891810e1934943832105d6496c43bc64d093204a4433c4e5097e313242bc4eb0ad10f8e1f18ad48a7714ec5fa48518a8a151c48d481f832e021a0dbc29d036d0be6241848b169106de0db8fa9103e0be45e0885110ce215c5318bfd23922ef2433c9f50bce219a42bc5db10ae071489784831f0621762f38bc490af29ac52185e7090630fc29c915506d62972428cba1173226f451a85e7038a3b1c29c8545172a0dac58142f9903e3ea40db85db010e1f0486082f910ce215c428885d1779219e4ba89cb10bb120c8b44857a182176c42881c51f0645a2428d0c11486120c61942f9810e4a1c5cc89bd146a13ac0e288b50a8a0be4581481f9002021a38cc6050c0e2e72203cb79090a2cf213cc547122506de14e85db010e06dc13c88010726207c92f8407177e421438b898b0cf9101e04381b704f220041c9881f010e20044c584070e322daa17cc4990c9a12ec19082f91011101e20389cc903f06dc13c8b9e900719344ae480189661c0213cc087093218442c2913c836f1aa40db82788d8b27cc0e28a6884f31aa45cf8b3304f21b14392c803178506de043819710062f0439281b71f522ef4362c483236906de04390cb01e60b4432885fb0a6e3ea436281b68fff176c8d288f08d8b021c26e86c4836f021c24c84e5032a062425c81b702ae3f943a387490d9e1bbc84288010ffe272a400c90f140621dc0788de28fff18e449c41b7a50e0bb487e82f1056a06dc9454725852203cc4de8acf146a24bc0e2827b1c611c1604386510bf626f429b8fa91fca1d243778acf0c7224ba362c0870ca21264308913d07821392354cd19010d19b625d916a8c8f1b9489d4563941e1dfa24dd0250c6d11a6328866a880b4a1c043819501620e7c25a90bc87270e4c2418485167d0e4e5bd848b16990c86190814d05d90be618f82eb04d6191a10cc31f24b60baa094c40507fa02c2043c087025208645e64297893a10ea094c08705f2086414b8beb08d204a4240848717660e4c5c544698892115c5c58f47118104a614e8219010e0a5c17c8beb0bb204a45f68fa921bd04a642b812887270a742b1412984320be4043829717d604a45c58bed0bce0a741c98bb3082e19b21c9c29d10050a5e14e86a9010e086414b849b04320e4c3548fa9052e4a1c23480870c2232f442b8f471fda06dc362915106a249b2362c6070d8a1c142f384a320c11c162ec8a5b13ca254430c8c33037e46c2362c5d921be2eda1c9c6a9010e08641c9829723711aa614e86a908d2021c10c8611250e1b1430b84810e0a17942b1841d1e8e2d145db88ad06ae179c22b8f3d0ede1db43aa8eb9249a20045d84705810e086440191b88d8b1aa4234808704320e4c2b18f470d8a15dc4f289c5109e179c251845720c11b162ec86070d8a115c8a888ad118a0d2491f88908d8b)))) (q (q (ReplayFast.packedGroup 6 0x434c1654b8f93a2292405b88850b8e0dc422283e5181a04ec5c78c3b06ea44a46974c0d8bc617842b08d0c971f178c2f0905a9493064405b49d1822a02da4b7c8f3149207044b748e191c247944e847638b7e0a9a340c385050f178c2f08560816f47b444280b708a2115c14386810ec6032403285e1032e0b5457dc3851a191d8e2f185e516fe24a40e18a2c8d0303243b18064850f47b444280b708a2116422b81250bc217946148c3b05aa065c57d80ef8bc617841b58558816f049409085e10bca47ec8eb888b146e03bc64183290bca178451b85e3171e24c40e1876318523064199833b185a02dc0ac8c5f182a467c61040b7984a093c2f185e50bc228dc5c78931038630640798221181a02dc03d82870d011d8e3b18385197d320e2f082d51906442c61451fb8bc2065c16a8d0d1852065484451eda3da178446851ed8bca22942268889089222f444285e1032e0b548f651c58af647128fcc4c502692c8e59180b0a3bf010c8ef51f389d23bd28f6c37d1a19472e0678246a1e715cc8e54bcf971e43cc5e751eb889a47aa589cb1321e62bf28f5c45316fd478601b8362a3bf178c2f28362a3af178422580f114a12e062e3817902692c8e25c880891432e0422b88a09173112422888b8927f112422888bc910b475c4428b23089a112422888410bc6064448b893d06d624fa591c8850bc2257a442c8850a8e15248ef85e1165922168eb85e30bc222142268bee910b178c2f0888523be2c8a442d1d70892114444291df86d6477a442c5e3110a064458951df8bc617848bb51d78bc617948eb8b8d0bc217942a38b9ea3af1794497445d8aea0e44242845ca3930dac2b051c7838623724bdc5e512f547160e28852a1df323487751bf84260bc28dac04118f941060e188529c9716042894dbb9b76008a712c3e91c49387e26686449ae7387c6b98d669c3f387c0f881ed1c65387e70f81f71c95258e251904091af260c4b181c311ad46ce20e8c708ea3120c20b84eb210e0e443a851ab808231fa6f8c2d11be1469e1f490be9e3b08a405b8f1c83bf09640ef51a5816a015a7a7c59d1e9e16828d1c26b043d467e100813f05b60bbc54951958c0e1204235518781a213928bbc53922ee257a8bfc94f11f207144744a59837e070452c4539a2fe253429c8954a2ff15042a38be4a2ef2fbc29e8bf4a2d315245f746ad805e08a4356807ea27300ac89c515f83fa016a763c1f11d8d45767af81e8a2a3009c03d4c1b9e0a306a8a7c0db0289450606f82b70095085e68b8216a27707e4473513983ee014a898c02700a9448614c82e0a22f3ebc65e41d58a120752885c0c902ea0672882c4ef0a9e144a880c033020543ee064819c9dcb099422f8ee4a1eb123425b8476a1cb123c8524853a1ca16c442950e5a42a17ca814c0bb2052015a870c3cb07e9075602181d4a1bf17445d7cbaf08ed43761f083a49093175422247298e52213422488488e53115c22889b4895712ac0a28fa50e5143160218b1ca17b19442fd49c78986271a776c5db1dd942d64ac90918aea249283fc211010d05860b0862ca0f3011485a47a980ea01c411f87a8a0db14ac4395061867218b27cbcf970df140662479090998f0bd46634fe58176015a7eec48722f13f1e2448686947b124c51e4f9982a60bb27cbc6c71f1f0a6c1704f858d8e0b82784cf09210d3e0e2e982c69efb14cc4ed4f49892e440242bc57310ad312e24e8c4a9e8715cc918407f816e01fa79bc38121892a7e2468a9e913f124c44f4bff8b022ffa540c60515012a5e3028a969e03177c8a74a5f8c22297a764c65123b50c0e12e83029aaf07b46ab4ec78d6e19d4029800503b93aee0358f969d63442c8234eaf851a0a2c0584e85890a19f2296c4950a5939a6795895c9ccf00cc02f4e5d8b36190a713c04106bd38961328cf6862f0c5c18a80b09c0b3df45194e018a9625626f8c115027937be5fd857516d5378e6f78d87023e38026e6c247048a0a2c10f4dc7810244126e2c1191ed536f608c82c69b7727648894d91822a31c468dc5d50589345614d82f70dbd33a60398075014a029c3db9292818f499c01180f5029e10940634ce1a4ea47ea64dc48324551e7605380228f331e7422984570f311e763ce84590fcd2eee2498bba98f3105c2194b098ede2c245874c5383060c9a619d2bf090e122c5794c27883e10847b44c1f893a499407e926e97ff13c40e4851297d7038c0b14bd5a262087a5e5cfa700952f1e0509102977f05cc7b44bbb9a6623c40114bb78046053c9394bb1853a3d725d6c0f5018d1c8e391911696fb0bdc7a1866096ef28cc5074b73840608aa54fc4b318a112b620e908e84fb163413e84ac943f06fc50f4a978c16181c5584a818c12182c54f4a7f94fe2a5c2428a8094ff12042448a7e96df08043c24b6382ee27bc0ce4b5b80e601d41784b4d85ee287a5a4c2f721b52ce659c8b8709122cfa59cc48709162d62599ce651f8e388a598cdbb1cce37141148e24963b01dc0114b1b890e24ca55cc60f15712c4656b8e691b9a089c7184ad795ae088c1148dc695af36f41128e26959b0bdc1704a678b1a012c533851a91fb23f424588fe957b0b0c59a82d49573276457c489f82a2227a10dc25f0435162e1a3847884fb3c0413e82250b150ebe0d583ae956f05f47b44a798042) (q (ReplayFast.packedGroup 6 0x36b2254c4d3079a35ca252cc43188247946da8db3035e006c8368db91b4e095c036834501460f7c1b38daf0ace12940308d40894b134c1e7804506ea2c5c3978a7716562c2c1fc84a90cc9077628b825b03ea077435d86950d4a1292230c3cf07a636c42308dae9dd30994058829507d23f8212ec3cf04ba3fa266ecdad02e236d40678dad02da367c0b48da101ca0594099833b0566067417584b31ed129960f88fe493030994810478984ae29920efc2650b41061684a81de82cb26046d88165079a1e220b2c9811b620d140c28da502ca1c9c0ba817302ee35046cf8da119ba36b40358259202e335a1a2c0bd068926061a2898102ee36b24c0c98102ea367a4c0d01702ca04340c28da501561a640eb898103e236a47748daa930306146d281650156412484983950176368c6d38da9045e26027bec1f504b60e22773cd17043d20ee1db840c8f1305e46da43ad81760d163938d408607094414442f3817644e20c2d0ff0e4e06120d8c52b03d106166cf8d41202e05dc6d681791b6a05cc6d081851efa36e433483d504ba1a641d6834501760c0a0c2c1771b5a05cc6d08789015a02ac05281b1035e369c17982db030a20ea3c4c7271a82405c0b280ab1a823b9c60581e91a46368c3c48da703ee48f46dc806d04ae36a46cf9219119e36c492a80bd02e6337466b4ee79dce14ac6db52199a8236ac0fb833b1b51442612e8d0e9dcf350404f80ab03fa36ac7738da88f13368c0fd87891b6d405e0ba86f086070c0c6d44789815a02ac29485a08b2708bc14943ad81b601ac0b283ac8a9b20ac0588cdf049209b41318da71b4a36a403681a50b26077405d90170d76153435283770f1236c4778c567243236ba252c25b03ea0f241f283d907be165c6da8db11b5e0ddc05e920f094a0fe2687d0731b591d86067819a8ebf09bc1f385a08e4f4894064871b86fe0192349c37106dd164e41585170ec236e21fbcdb9079e02fc28a8249015e0dac3af8d9f008e05b40068da504ce369c68786930b26165c2b386331b5e36d41fb8f20801b05b4023800d1fd23f4432d800f03c10036005800d0e4d0fde92d84430966367c4b4851508e6368438d8da91b6601b412480a107560fdc7788db08e3709241308da5034a1c6a1fbc167008e02fc88483f708aa3aea38dc1e11f221c6a92dcdb901420f3c1ea83d31b6236d46d7836b24b33c842598ef0850b092c1118284a4ab310c62083cd23ca36d2928c5310bad493e8398da4a48b032c058523f80da09547f4523d83da36ac15c8da4a4630cec6d5522b817a015a912c13b1b55488e05f83f8a42b05b46cf90ff857236aa839c2b51b553d661bf905a8d4701b4839459188e63c822a6c08d0a2e07cc7f886bb0d4a15342b392151b5d153617a8517105609343c48591079e0f546d88db50a9a06946d38269182d153628b81f3049a077435d86a30a9a3d643cb86ef0cb61b5c19682888713145c1c490fea4330edc8b352159e42486490a8daca43305c40b48db508e6368290ad2151b42059c0b592179b3e110c6da521588e636d40b78d9f24270adc6d54389800200341c4520f80de0f2c008520b9b3e481e37887be8ebf09741e7836f088614546da8db30c6605c42cb84af0d161d7a32ec37d0cb947ee86d8cc124812a663038a989117222c4eac9d525221164229889c9373274c22489b8a3db07f40fb8e3ea3cb10f47af51d793b20b1254cc6090c162a628cfc5e3020d466e02183648ee302d43b850ff84b607d40084d73817a0dd41fc90a100a932a60e1894487eb32a41fa4d6b85aa0b124e2c9c51c7639640f68d8a938b27140fa81ef1ac1271670d81fb1ad91dee3bd89c49abb07bc0fa8d6898bf133c2c580b0922335cc6b58c5f1aba35cc6b58c5f1abd23b647688d9122135ae6b981f903f607bc6b54d5d83e6357282dc03700c141060658064a003006c1b14c83882e228e2ba88a2905740041b58c830f66150441550018fda400464147ef9f72122424387ee9663182c30387da8fef0bdc59847d38fa6080c3fb50018a961eca406c49907d91f563ea87d307221f6a3f9c6090c161f523f8c80d0fe612043f8480d890a12244064c83990620d22c5c60f0152029403b80730b15320e8008c830a6e49bc2fd85ff0c4a04e4932503980e201d43118244a00314dc85e88349017122c242880a9dab0c4c40b4e198bb64002702c5831da934fe14d8e049923029c052864b16b60c9a641c5371f95317e0fa81fd03f63862616c49f185315fc1a58d3e982b1f541018810981b01d4039878a966301c403a8b30902b02a4052807700e642f42fd86250b15202e40a880a975301d4039831d05dd20567978814970315fc8cd4afba19e339c3a485b521fd29261228faf048d05f6118826305e205f405849d18c2e22462a3904087db18341f6430ba41e0c2c5d448858986190224dc2f7093628ca2e3c2f71f2e28ca077c89114ad02de05b888501da27442e380ef15f604f2077c5c713a203b40778b8106ce29225c7c741207216fc27e40ef971e03bc2e34b8f816e04ec5c789d1023a221461d8c9119fe00a406b80bb1851171e05b8885181a04ec14385c71875292631480cf24ca30522e3c029110a02dc4e88a49171e047464880d70b8e34bc05e8c2980aa30863378fbd0215171e2e3844507ca44a260ac5c91a02) (ReplayFast.packedGroup 6 0xeb43938d4103e206c45958dad019a0e5a0ebc05b030a369412683ad0e4e35040f881b1165636b40b283cd07aa0f446d88db91b5e09c47e141b18e4e350402d81851b4a07c400281651886310422084431b6636d41e683d507a236c46dc8daf0d3203347e1837904d6369c1ca8fab0cde299401289d9211e3b7a0c2c185015e41b40d8805b03ae36c43938d411b6e07f41bb891a836306141378db900b6075c6d882671b4e01b41368dad0492029c1d687271a820dc40ee8da304aa0dc41e783ad0e4e35040d881a7000a009401142558e4e350402d81fd1ef9075e1bd81d683bb00ac0fb80570cee198c14241d7830a099c6d3826f1b72016c1d687271a82075c6db81fd03ba368c778874483bb069c0c280a7000a33420ebc52b121906c690a9078830b06146d8816507b202c441590551b6d061602d827502ca06146db882b01620e643938d411b6e0ddc02d81fd06d2246a0c2c1b10a5605941f38ffe80b71c9c6a08da900b636dc0ee8db1030a3694130852b094906160ee8db11b52059412d8185079e0f2c6dc8daf04ca2b520c2c25d03ae369c129806d0e4e35040ee8db1068a36a40c2804504aa3fa212ec1d71b5636a43c38cdc84b7075c6d381a504a61c9c6a08dab03ba36c41a28da9008a02bc1e483e507be0f9c6da8daf1b72096c35d816f1b3d096e036904d0d923e420ebc7271a82075c0f68fe483af07746d883451b5206140b28dab04ba3ebc1dd83c907ca0f7c1f38da31b6a36bc6dc81a100de404c12d81d70a5e1c2a12ecdab03ba36c41a28da9030a016c6db87271a8201140b28da700da094c7f8865b03ae097425880b107920f948268db50a5f1aec7db8d9e8963369c03b87af096236ba12ecda700da0d143938d41008a09941318db91b5a337412e44b18a4e36e42b387b08777164c6d441dd9b52059402d8db707b20eec6d281dd1f5e369c0d286991b72061414a829104c608846d68c4f0d661adc7f9868b0f121ba46d78da11b723c842c8845b096236d21ddc2610a563ffa0eec05b1b6e0f641c083051e6e0f040ee4283870e20ea12ac65b189d07766218c4120ee36aa0e3c37509a61ef4915418580b636dc918851510e602bc14a408f83da0684015922b038e1a3433b405b9056016c28a81851b4a3b1c13087271a821294047418580b620ac0b28517050636e202dc82b0e4e3504002805b03ea07ec6d28da3011b069c668405ba00636e441587271a8205940c28da503ba3ebc0588da7011a098c7f88dad0d6e3eac7cf868b0cde016c393852f1a8106160c2882b02ca0db4869418590561c9c6a08165030a369413083bb094a36c20c2d0031b7220ac393816503ba3ebc0588da7011a098c7f88dad0d6e3eac7cf868b0cde1a4c3938d4100b7016c0c286f083bb096c41587271a820594057825507760f941ef8db11b6a36bc1bb920f03ba05ac0b881a51b4236b46d382e719e206846d1500390560594141c26505053f966d48da30b27097c2c94f91852608843c443999b520eb41f383df1b7236bc0f481a7035e368c6d381f9073112960868db5079a0d146908da300563e441f381b11b6e0ddc0fd80570cf21a541fc84d31b6506c625281b09f23033c0b28ffe821b05941f2810d04c2033c7ff410d9b660dd41f28c43188236a422191e51b3e1bc47c8866f1f7a07a4136810d02da36b2763c165019e434a6b9c24d0ce6196c6b94c03875a0fe2595cd9f02da482a4c0c3d910e51a666db846187ba149c4394305881a125c208408d9a820eb46d482611b4a07d41328db90a2e097c6d38ff10d6e1a2c7cf82631b5a02340c2c00502ca110c6da8633200612c418282d708b6042a046cd9f0de20eb46d482611b4a098c6d681f504ca36e428b808d030909560b283451b6220ac1d683bb1b51042e7b48da081ab034c4c040cd800a007c00b882b1b6e149c1c09010811f0f646d840058232367c12a80d5000a0f241f283df07b236d46d78db102de01bc1a28fd0800b006404780051b62042c0668d40821711846d483ad011e0dbc28a811904aa36cc378810b1e2a19d47638da50a5636dc1bc915e88c300146d8808f06de00740b28b2b01a60eec4c0925a800b023c1b78515023209541a28db30e4e3504601810b0de20dd46d486991e2a11840eb86751b4a015400281e0980736cc08c825502161a6478a86f103ae0dd433a8f911ae63692047c11906e2300c78a86750e4e35040478da508c236a43788f91875a457c687d06d1b6d1186010816516560984230408f8e4e35046018f150cea1a640eb837104aa35cc6878da9011e2caa687c37104aa343c0fa8f7d86fa36da687cd0f00ad35ce0f88a651a1f00140ed4c038e4e3504085c1191b3e0354378810a965704646cf804704aa0354595826504c2098c12f8db91b4a36b46d3816d00da1c847f483451b62343c1c08db70a2e313c0eb83830d3235043788c029a1f0dbc28a810f1f22313a595c01d02ca40f2230c4611b7214cc0f44b1787ca0f7c6da84631b5d14be1bc8db2802300447be851504b321cc6db425584b209548848db884ab096412480210a5e087c6d382551a1d14be00e824904b200640108c431882499c21281e90a5e175a12cc01d1b4a09641268dad1b5234046d2825b07ce36e2585d2130de11aee0b882b71b591a9685092228ccb05bc0b88d9f2426))) (q (ReplayFast.packedGroup 6 0xb14163826d22b91a3627490868d171774634446788ce191233dd1e918f919de2c388848ccb3d7c4ed4663853a31ea32dc5d920c9190618684671e0518fe17a86488b2f070c27d4595898643422c9c9ab1ec6276a27dc5df0d0a186435886e509f516462bd81c50e821b7427dc76309f515362ef92528a8b121c2ef912a8a770444165452f801e14d227ec48121e512fe31f91a6896312fc257c5990c81129622281190045119e32783431c4a190a1fbc04106c50f560108b8317020d8a1e4c6551fed0eee01f9068875b19f42db84f8873729542eb439989461cca1cbc4810946344c233400380060e5c2a28948872f14ec5f74271838609c41564389889230fa1b4c03500c50d163a086dd1fce13ea181c1c30536401a17dc5731dd90a262ef8eb4850b0a147318e4103da3672142cd5d1aea07ec7104283a30232f418380e51a460b2a138cf9509f909762fb81270d3e1dda12dc03f006a04f20eec1dd10b9096615881e5056a295412ad11319a108367488e6f05b638520f0c817064a12ec3268499101107763e08baa83af22e445041d180ee0f8467a4005800a373c6df82231b9106c63118342830b2d2c2bc8bb482ff05fc7b44165853a336a0a4cde30292376c0928d588293048c0908d4a8283365c6cd86331b1d024e8d38092821b0e74153410b81a243141e340cd8b06021a048cacb227e2e1a036c61112f5014e30485dd115900462c189ae801f174c161400d84e233f2005c3bf074100160028e6b044e38ca002c229044a38a2001cb1f19de2cb2000c00d019e36a4000824f1b5a09349274001801a033c00080031b4a025c0088d9f001a02cc3938d411b5207c49034003801a19ec3938d41079a0f3c6da8db90a660432000c0031b4a41cc00040038016000c6d181a10eca000c6d187271a8200ac0058011001a02cc3788052800700443938d410de2002c0078003001a00446cf816f1b6a02740028c43188210f40218f50800703346d480111b3e1c9c0018d40801f00446cf800d01661c9c6a080910f7d002e00687271a8207c40a440019b5a00340078da5028219ec002806d1b4e06bc0378daf218a368c00580010022367c0668da9021619bc7de810e82171c9c6a081f7001a02cc051810b00ad05260678da88283050433d800c828300446cf816d0e4e350400680b30146027400280cd1b5202346d1802b03ee41e4085c3771a1d0336067800c801f00446cf8dad02da003405980a30e4e350402280cd2092237c0fa81f11b4636dc6d4810b1fd2335c32d800f03c21454439410b80da07446d340cd8e4e35043788011801a033c008405b8a1e1d62008cdb30e4e3504006801106ea19ea008c4431b6a36cc3938d411b5243fc6d2800d016635cc38780111b620f3426983f880230344006c011001a0f943328db4801b00346d887271a82016c0c28da503e20eb40b2810b1b5a337c6d380cd0a2a3fc47d5866f1b662c2c3be40cd821636b400880cd0e4e350402d81851b4a07c40b281411b3e059c0b78da11b6a01cc1cb8db90a9a09620a0c00d1b6203340c28da500b61c9c6a084431b6636d41ba84d31ae61c3c601410b836200460858da700ea00346d880cd00b606146d2824d0e4e35041d6804502ca00447f4806f1b5e0f7c66f80b11b5a09ac6dc83f700de36bc1ef81851b4a21cc41485171b6d00460858da700ea00346d8805b02ca00440a0836f19be02c46d6826b07ed050632d87271a82011402d83ad019a06146d2824d07be36bc03788791f4a07c41f28db51a0e1b4c14483290216369c0b281d71b5a05043178c6505ae0b9c0ed8da1001e2c5c0a4414180b606146d2824d075a1c9c6a08045019a0f7c6d7806f0d1e1a5c0068db107ca05046da41d780b606146d2824d075a1c9c6a08045019a0f7c6d7806f0d1e1a5c1f28db5001a36c41f38db90c6605062578db28217033402d81851b4a1c9c6a081f1075a1e9a008c7271a82016c0c28da506e235ca006c0cd00b606146d2824d0e4e35040f883ad02ca0f640068699105602c41358da7002216543514011801a0f640b28699105602c413881d6801b00441ec800d0a2a0dba006c00d1b5e36e41ec8165002207740eb8cdf1b4e159c0c28da5034a033402d824d0e4e35040f880051fe21acc7f98ffb041a0b5c20683ab0736116c0a0810a83bb00346d7806f04aa07746db851513010956066805b030a369412687271a8207c41d6870883bb00346d7806f1b720f64066805b030a369412687271a8207c41d681650a2e153438481d79b5a06c60b68171242d00460068daf00de36e41ec80cd00b606146d2824d0e4e35040f883ad02ca0dc41c08d73002236dc36b875d0a2e1534181859705f636b2006cdb9019a016c0c28da5049a1c9c6a081f1075a06c46d6800d199a0dc41c08db716560e2422181711b69003628a836b030a016c6dc81b11b5a03346d2824d0e4e35040f883ad001a367c2218db31b6a05c40eb8db706f20e220ebc1b11b5a033402d83ad030a3694126800d1b3e11041ec8c4318823c441598daa83630f6406687271a82016c0c28da503e205942a682831b6d03360d88db1019a3b7a0d8c1d71b6a016c0c28da5049a0eb43938d4103e206c45958dad079e0f2c6dc8daf00ee0e5a066c165019a36e41e98daf24b63f0a066c1d71b6a016c0c28da5049a) (q (ReplayFast.packedGroup 6 0xe8c23c42dd96063f2c30682dd14f60b8432585e11c0a2c8458c899d0af6121c1138db7142d0b76170864b05ba089c5818af51ea6403458c91db1112151450b42e185c22cb234cc5831e310b8616e84c314f62c0c16e8fe509222c8434c82271f022c642438c3f0b6a108c8528475165204fc1c685731c321dfc2c3900f05c130fe4288b0305ba2c847f28f811632121c8968227187e3f9e2b98b2886570cac10082751fa53e062488f809fcb2c0c1138fcb18662bd4596912d1ea63f4669585b315a53f2e80682dc9f87130c7f04fb58b0632923dfc48b0f7e16c42d98fb5210d3e5681b8f952161087e10f91a304d2190a3a8c2d311110b7658187510c96288c3a882dd16ea2c342418b21133a285c2bd81c5044e13ea5bac64b0bc218347024b5da3b622223a8cb03161a21443a88b2c92df160c04482448ea32c842418227165215cc32d90630f8244b231fc39112dd0b7657a8b0d16420b745948b0316ba0e443a88b7512dd0b7657a82dd16050b8631f82e085bb427434c822714f62c845868b29165a13ac1c88417091634ac87988a321da17bc16e400d801a1cba7dbc5e90cb53d4e2bc8b20941b26849208a1a844f18145978a0d256e089a667c55f0a252fae25b8cce941b182458646e981e2112c50682a8844f182c53d41a39ea6136a03dc213093e02245db802305ce2faa017c02f044e068c03d906f0dd13e960108213177d3e8606790f09bfb079429a4de581e23e826f0c6090cb507b66f28d4903da37826aacdfd1bd5354e6aa81eb1aa5376609281231bb13e8e2aa90bc9f3f0bd47cc4f978b0225ea7c9c4b31fbd3e462f185811dc53a163048e849f1702247c3c583048d3c262c089408f7f15e43df4d718af213a4784498f83ee35c2174c041131d085e2eb82e9042d190618692710c813df653d83f1150d325e69190b694cb299415485bb0b82325a7a8c0e916813cc630b8f309e9317943a784391171327e27881a70a2525be8678857993e215a019c03300c12386470896e9e6f01cc87c48519e6e2144590854b12993cde596916912bd3c765ef912d17093c6e1b1835f0afe360201ac03506fe3bc606480609ddb05941758f689d8f27d413d8aee9cd709ec4f94e298c1e38a2731c64d1cb938a62eb842700453886224892e936729544d9427995c609e457649b38a1226ca6f1c3cf07f137760718af103a536ce01a81d2919f233c0578db28127024c025400d8c9a00326edc6230ae20c749168f930c85082e01d81d2834b0694129820a8e5b048c3964dcf8ba2459c23a4dc98aaa17fa561cac317b136fe77d85348e7701d4861406b80d61cea3c6c5e50f1936e651f8efa93371134224899a9b6f07147c447138e2623ec0e081c312f136d63218e250c89041e02181069b67034c20846b78d6e30026d8c48b22ea421a6d7c3e1180d36b62e985349b57070c81b853d241135ce25b90a2942304fc6b94a0d8dba331a42dc85b141a2844516485b90b6218c223885e93f7182430589fa941b11542258a0c9b53176c8794da78d820dba6d2ca3f2365368e2ec90529b4316d48114109819204226cfc5511b01364617b87a09b1f2e642ba8b3c998f1cd437c8cc7065935d671c8e7d03d63952663ccc709ad35ce7cb832c897b12f409a4d4d9a9a048c6ee4d5d864e36423d0c32d0f4211b26acc5751449352e51a844f142d35065568575150d34e65ff8fce9a27029c4ec8d1280b7010c02d4d2180d6118c1e8804c9a273e1c8eb4d0f816a3c6a683c3d31fa10036322800d1005317619686f90df61b748278c5c9a0b40747bd4cfd896633d6211844499e33ae4681468f8ba61a3a677c29b03862b52674c5dd0bbe23ba672cba1090e2f8266ecaf10d1d335e1be851299232ff42b98bf098d32b8c632c57315d1315646185731195313e07b8c7c988b402423a48cd85ee2332360c4cb0d8103fe2e985cf0baa345c87591a30a6903de07b80ff00450036068800c8a3f17ac28f428385420a0a621c48723852dce2bb8b729883151c8e34c038176457a5c3c3cf22c523c601088f0836f13dc0db475f83e23412015c3770055024e306809283bb13440ee45338a661d7a13ecfa304f907563298c90835b06b40ea4b2b816a44c258fc027234904c6098910a962f19447a444b18c9a12c2585c48f18a905ee0bd8f8a960f18341f3860f1e4242fc0254afd80e6340452a44ad8bca12b257cc60d211d0a8e151928a88d718242354ad58ae64622565c5df225d299e2ec8c4494cb17748b748f1803223c251ec61114cd26be00b8ce89303183c57c4949890634e246fc29f23fd102e1bd840a917300fc7a848ad844a4542450c03f004520ee29a836e87af0f5c41d402b805607ec9154879866e18b242ec26b187120a632884e49013040407c908c8f7f122422490ee8f7b121c58383888f63130c247916718a91ebe2508ce48f4f021c3c4c5832381119e32784668f0f07a469084f10a251df60d491a28ecb0a7451e475d9a460baa3acd0b1237a18e23a2c1e503711cce24b83ec8e4f160c4bd470b8bb243da384c5831fed1bc62f19030801b0f7400646d7827e2a7a369c5530bfd1b262a78fca8d77461c20684e48d6f2fd42c48bfa8d6707ac78e413b8276019228fc4ed0b12147a351c1bf0382295a34cc5db0bba2bf234bc0cf03391a4e32591da8d1f) (ReplayFast.packedGroup 6 0x3acc47344ad97e615dc4f342bf857e246c2a08b24857f152c29f895481ff0dac07f4259959624b447d40ff81fe14e429b84ef1c96072c5ff85e31056096420e8355142a008c55c811907424394025425981fe14e429b84ef1c96072c5ff85e30bda20ac12c89a9111617146dd425981fe14e429b84ef1c96072c5ff85e3105600d61b6802313b2423401a82b5217e14d207fc53909de178c415853701fe29e412c841d008633445838a1484b30db425680ff06d217b444585c50a7213bc2f1882b0a6e0afc0218259075e285429a8441217e0b2a15fc4ad01fe0da42f6888b0b8a29e429c84ef0bc620ac0218a15011a052622090ac81ff14e4277882b0a6e144c30e80ff1fda0a7c2f740ff8a7213bc29b85130afe079c25685ed11160db41af803d029214e427785e30a6e144c30e8571125a03fc5788981082a2f046958ba081ff0a7415880ff152e14d456985a30b66099488541e791d630ca0a4c36d0a7213bc29b85130c3a15fc25685e31cd217b444589a90ae2079c85f853505820aec0a48af1130210545e08d2b0bda222c44e887f1152226c44783f11da1079e29c853709de144c2bf835f007a459c30e84ad0bc639a42f6888b170622ec4d4862b0ae217644158c37152e087415f81e7202e11d47f842bf8882346a0f3c1e706da0afc2228149109a24860bc84ce909b128426280b1019e2c447dc884c895b14e487c8511095923ae2a588a7924224ba2f7c4ef06b640ba256c36d0a7243e429b861d09de178c41588bb0bde3c6c4ec84ac8bdf045429c85370bda0d6c01e803716ee161c85f90b90b46079c1328b351356244414e82cd1092128447585ef12e2229c24d8a0e91d72c444e788ea96ef14e429b8041006e00f41ad84ef0bc643e430e81150afe15c42f685d90a6a079c2cf910915e2260420a8635178204f468582cd056a0bac30c86ef221625c45bb88a6a21724b45888d2b13814426158813ca1f314e429b8d81008643e40e690ff89de0f9c6fe50f98a7214dc6c08a79105614e42f1853709de360402189d9211a008c85f8dfc9e3b114c78e50f7883a12f281bd037009543968728444a1e7060c26750f195a616cc2f48d2b172d43be4158fcea1db046416550e5830632826eec60b152900d60888035027a037c6ee50d3a53e112458750c393b23fb2849c5d3212542de1ad8c60a12b0b3484a90a58ba64282851c82b0a6e2e02850c3af0a250426084813ca1270b1c84982c4a12b291464f8f5ca127327c520508d822a31ec12c82ca9e673ccc3a750738aea0e448c24c939e6622ea07bc0f7192541be623906a9f8f15e47e3475d853a1d72834c48d0c591d763ae8b34933f182c4cf50659a3645722c9c2cd0b2541562458b7ea0a7108c8fc504d8906122c48f4921890e122c49050498bca175c30f843aa07b1794307841f0bad40de140827c945328a42448a52a06346d4011502f8bca3adc50a502386320c6c0585021802a091280ec49d0ba2202421d420b8482082c121439b8bca10ec8da8c9d01be285215fc2bf058214c41cd501788860b22768c5e70902128c768500381f62762583cb071bf93fce1b58850831712c46db818a99833f841f490b283332c1c29a418b83160662433c105024d06f63308cc103790ffe433818b07fd3fa62518701176914e62f6885106d614e27a1c3e91041166e24391a88b33166c2cc80b08cdb0c4c3364b378912121c59b4de58c0a181c5f6499f8c0e2a9a46dcb2909d6025448d47eb88a237923f4c6ef194d1f9e250813f20311f9668b821c8d33080c7a1466d859a119a27ecf4f0c8506660cc80b085bb19b427e82dd061a193c24e8193030e31f40ab8f0305de1cec3214557899602c227ec66d1eaa13f2238c4710aad13f616e841d09f9155e4cf864489fb0b743368fe91fe63c5c0ab81870326400c07c81971e020404306849d0bca193c34c876b21ca3f8426583130c86050c2ab882b0fd21f943f384fd0fd5155e16e85e50c1a008c0588db51ebe39740018557000a244446d500385ba19b47f4860d093a179432783c50c593fce306849d0bca193c31692651fe60f141de8163138e064c0c38bbf19b6175c7998ffb01620c5c72e4ffb899612ba7f9c60d093a1794327862d083e10841e28ff1977e058a7f4c2dd1cc7127433d499f96162ada336c2dd093a1794731899f0c9619b43d3867a8cdb398c336899e9f9749946264e6395762c844cf864b05ba12742f2860d14f6285c7318e05133a071433086dd0df218e448d4e638cf60b726dbc3231cc5267e16e8fcb183e214416e8f4705ba10745968fcb133e2be658c84571111267e16e8b21052e040407c85e50c1a0d844cf88b9004636dc509cd1712dd267e20e810101f2179430689d9117225cc2eb8af91a2e139c509896f09f226ec4cf4ca7a39e3e2a50ccca714c5284e50988531659267e4cf8a18847708ec1204fe59e0a44327e5c52d05b9284e50c902f1425267e0e2899e9f0308a446d4f5390a234d2433c49910cd0b7616e8b029c33125c006c4bb00190b767a9864b0bc20b741138f810f4e30cc5908e19142e17ec29b859712353e0616e8f530cdb192c3364f53965a2c847a982dd256e2c645868fe723393d4e68c82dc87bb1cbc25d864d10060f7435d4e198af22bd26dbc57b1339219e3268866987f1c240db42e1896e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38862eb84391c4d383e3f890629c1717b478e4e01889a11644524bd1823e382a29cc60f1a6614e25c8cb91090e2f425bfca9720c5132e8dc8b7e862f1e3c26583169a370c3427e4d0b8c5618742eb874f1ea132167d782ea988b0804178493d890e24f2619c62304810ece24183b29823054454f4bf9911e1a1a5f5d0e717312f7610981b8975f2d2c5d3c57517792e5e5ec857516ad235646a8a4e96ef182c303890696a3105c7bf4b37966e41545a848c9972e11444644b4f8c0e1c642248bdc94cf2e5c2248bd69497292c5184a2197f228b42458a20939f1abc92649b3890a12245d349998b02266215dc48d057526667c58247132b02141af4985932a12144cc47af8f5e24e24abc45908a622f2496c5e30afe1cca447c60b0c0e2ab240bc1bf1235166e83e8fd08b272ca42bb899c8a73108c84744b78c16181c4c242bb8ba212dc6228bea83c3348c4ab4149925e15045ca40eb9ab2298a01ac03501d649e447b40eb86d649ec01ac53902920d3c0a48035105607842cd8149125a00d41b38b07125a0aec44780350b26273c0a48539069626cc53386ef188e14e401a8149125a164c4e7888f05760d2c4d98b4f01da2b2c0dd8a670dde0454415835313b218342f18b351a46205c2e8850518c245740758261048205641978b112275205e30685e3105614dc2898dbb0c46078c27e41e1902e0c8c0f0459b925a223c15d859b125e46a44204b07902e1cbc19185a0939f244c2a08ae6936723ac2a090b48b270c4c2c9878e925b0dac0a448eb97e615d45b042bf884a37120a4c2bf006a183429c85e31056052420e81e791be17ba0a4c1e7255a23ac0a441e7806a20ac2588db71899052629c814909de14dc0f38e4b0b67072c1af41e7925a079c90e8ad30b6634ac565892f127f06fc4de492d8c0e38041134149905600d429c92ad0bc6183427788bb0a6e0d648518ab913b2285401181bb011a474c1b6844117fe37f40d483a90596429c18e8ab7159605249258e0f1ce6118c73a48eba25a3b8244ec4c318211d762f1898109e22eea2a5c4991fd514ee14e924c897f459c53b439b919615dc42a4199927e463c5c240ff944a298c1c88a42806b03fc01a84950a72178c4158537069e10748d582bf06aa13bc55c8a150742012c25f839b056a066225fc82b0a6e313c8d984bf1bf90ece2458b4a829305242a58b2914f6080c4ce4149990a239a01ac0ff0a7217640a48541006a2e5452e8bf70c0a0ecc2b8857f0b022d844f3848b037e2b2c7c484511556231c0cb875d15ce0bd43a143b38bce150452e82bf0a7214dc1d988c708a203c42fa87eb113a2ee455585d1091a054c1a58bae8767181415f854114ba14e42ec8537022a33f45dc841709060d2c5b083b30a7612847698bf28a7720ac29b8445084a34e21d9d09513ce2b9c0df857d04f63e241448aab05ea1d7201ac1490a9614e401a83b30b0214ec2a5836b16062224597899d08a203c48f843b38292152c1d9853b86d6285a1d9c5390a6e13bc0a480350a960dac5818889165e114407885e7113900d60a4854b01fe14e42ec836b022a2c0c67e8b0d082e00d4311862b0afe2ca457a8ed309420db435d403589de178c41585371b02010c1d98bff0069052607f85ed029224bc29d884108a2167486a82591d41227688c851291372cd445d808c82930dac07f85ed0a76052412cc19705a9052629d825906d214e427785e31056010c06f8a15029207946dd453b832203fa1d9c53709de010c1d781cd193e37f487f90bf166909661b5825881c7038c4ae425984b2246c226892e84b314e429b8d810afe15c493d892512c224bc245919681ff03fc15f837f01fe0afc29c8259069e0aee15d82c19c42250a15dc54105072f4c2248b9484b314e407f82bf069e03fc160859b01fe256415f85390696424414180ff111e06ec12c42838a6e0aec07f85ed113a0b0416a828305ea0cc448883b2850722742f682c105aa14e407f82bf0a76021c29b8bff050643ba29dc5390a6e03fc15f82bb111e20ac54b853b0a26174c27882cb02323f3a29dc571113623aa160c53901fe0afc1a5888f05820bd41d9854117e62d845fb91af14b90ece4b090d507650b0629c80ff057e0d2c15d888f10560d4c4ec853b010e0b0229dc53717fe14ec877489d81fe14dc29c82bf113a24b4043489d857603fc15f8539111e14dc4e2834b113a24b62c08bff1c9643bc08c9092913b48742ec8a970d0e1dbc79e892d11390aee07f82bf0a72178c41582bb034e07a452080af1365255e0f4826104810b0654b921d0581226e2a0892d17ed0b0649690f085770aec15a80ff056214e429b82bf0696348c44785e305822ffc64f81e3243a18748ae82eb082a2a5c6958ad3125a4a5a160c53901fe348c0f482610582160412042c1814214e407f82bf0696223c90e8d1f010e2a5c56985b322150aee16085370a7203fc44d8a41057600842788bff193e18ac043853901fe0afc1a5895d0bc6260455b89a291370b0429c853701fe0afc1a58d2310560d4c4ec889b05d62ffc54b888f243a166c475c92d15a622762f48956913720ac1a989d91f9e0464162488f90fe15045ca848717a50b06415853901fe0afc1a989d918f6348c160826d027a055c0bb818f0f6d166e2a088c714ba2e542cd8bd290ff250c243892e909b) (ReplayFast.packedGroup 6 0x2ffc536800e9ddb01d44ec899b21d6157c7258bff235229b487641b9813612742f18197010e3bb4306864f062642cc27e862d0286029c137835b13b206e2425c30b158244444254eed9dda17b404d849d0abe430c311851321260d6c0c7915901f203944d150c38bda026c2af8197010e2a5c90e849d006a176469b85f70ede1a1c3f88e689ddb17b404d8197010e2a5c90e849d006a17642fb855f0ede1a1c3f88e69067e34da734c61d06b6141486141b98c3a178c1ad8505037134de2f185130b9618b25e8c3a10095026e4cc85ed0136157c01a8e9e8137065c04380350bda0b34204855f1d5a38742af809b1706087431585e31e5639a428289a917a2268c15b82b302362604776409b8abe34dc2f191d70a2632044d48e691b721f9415c809aa3af00f41af51d3860e29b2849d0930a25473e08a8db89f2712347c9487990f241dc161488b831e222a8e3c57d13e923ce189846691df23cc1c488ee9337160424e85e30c22266a8e1c64f12f546e6244870aa0730d4c5db499b92f640e41ad89730426090443c899a934f46cc85a865a934b269c2448481134946ce4a18489124946be1ad89729ef322cc5218e851449166e4598a250b3628d24e1cf47111112de04384b7243a17644eb8f791359269e4e18e85134d456e8ad8b4a975f363c8428baea35316042788c61010a37328d3c57517f9032e0658246a34b38e46c381f71cf9468e2c0824695f3255c57c519d949e114c50b51978192416a759c5d91d662c3c59e8e8516f13ace8428b4b1d66272a8cac42d161e29d45d041e39a46078c11d4e018c5a064432b486390c638042288b02a30f18d40eb4e218abe327420c8e20a2b3140c4c58c60a15b348c8ac4e778caa41a2730c44d2109026e6ea8d991bee39dc7308e89005a07c404d4ae595ca3fc401d808a9fff275c24389bc84ff09fc4af41d783ae418a4c5c0a500ea027405380a91ffe01744c54fb7a15a256254ec075131720ac038918683af3edc0eb443f931610fc1654a8995120e4454e41b98372175a17dc58705f53bfe03a8071013a029c77f5187800a24443d44ff5803e13d2735c0ab064a13f267ccc231df906e60dc8eb6834b0e547fa81a499a700dc77b4c3599f230d40f88cd284ff39ac576422b845609fc86d4adb87224652564cac915d60e4456d497d9e0a25f2572c3bb168121ae22b886a923f247c5724e5da30e253218ac64f062a3972436c45110d9463e19884fc9da725544a18ed3125d46262bc8b3ca30f15e4492518591ce15f4492491f8902122448f517590aa15f444a513f9fe244fc4d1512ba2562f3277ec1291df945be5fd857317dd45a629b90f8a2c7027402f47538bb61d4a235c39108d5050e0a181cf0c8510fe21f82b70c89457e2be8b6aa2b7421459e5151979a15e45ab4e1d9c3a2222464cfb70e16232289fc03d011544ee543848b15212a862438aa0a2732a8c2438a90a263474c5d58483170944be2bc8618a25b176c8f950efa1de27ca895c57b13ad3aa64458ea881173fc4045809f1ed1447e5cf8483178544660bb90faa227442c2438ac2a2172e8480fd11f17312f3e307901e96272c4c8f58bcea21315e45b550ff912a15e446150698c1e41a287cc5db22b543c6304860b15392d3e3028b4ea1cb439442a50ef8af62fba872c57b1185431622082c697a337dc5e88d989a8f444c0114d459a8a07ac6a350ad8ae62532816c94307e2249270ece1d117939268568b289c3b0fc444a4dfb9caa048c6fc498f931e40b46b281f11c61263e724898f1c3935566fd81f11aa937ee6f4811f1bf52dc61178b7090af215c82550bf9d5e08fa856d123165d382e1f88b6a9a5729041634cfd8d7e07fa350c6a102552d4e2ee86850d6213e42de8d2a936744b44d94b47822a33f24d9ce0b1605101e30784930de10ece1d9840688e331848614421884211c2425c9b3168e12045a948479096121442350a7863a35ca851c5e90bce299a84acf8b12de097c773508d82a2008a80ed01d23dd41f67c58fd3002206a403a8043218a2edc44f9148838f0f340e343ad8be61dbc82787410759415603a8eeb80e23baa80bc5bd08653f46249815321bd3efe03a807104893e266c78686974b459c4e344cb899646e42418ba48fe33cbc3f84f7f8aee25d2607cf75181e091a7a8c55f17fd27f64fc848713f93cf630385d922c9218e700888890bf217c22488629e3b436c4f648b589d615cc0e188b49e3713bc7f64ee19f163e844b74ed9848a452c1234b1d963a00424b2c60720c5236646c88ed03822592769c5e9071126462bb8990960f12640064557801a02a458344cd899a155a759c57d0b37122c2cd4de38aea22526dcc4ef1b711efe22487be987f127c61f40bf817e378a456c0b511590f5600f83d4902b433440a4ea186e2477a071c43901c503de79780f69bfb13cc6fe4c89892632220a3c61d048e051c1224c57890e315a359c24d0d6526fe3038ed88f7b11243de43ad8bb60eb2085c0451f7d020e041810a8a8f184488a43038a8e0c0a1ccc48107310e262438388838f02f40e3417d80e205f2255c16b09550a8e00f82a28f0f09843c342fb8c0e0bea1eac01b07a920563078814936b182c7c44997932e26fa4cdd2712519265e4cb899b08a626d273ac30b219e2d148fb4e73806a389e54c863520c5)) (q (ReplayFast.packedGroup 6 0x276429c4547874e003c043921d006a17dc2cf876f209e1b741ad89d90a722a6421b453991e2318481e43a7801e26cc04582910bda157c00780871706087408b80350bee0e9c82784b7000a32644e345058f32119a21bc5d920c629fc67089a5140e247a1d3c5f7161239ca19bca21116627fc8314117801e022c2f68657066e141429c85ed001e0cdc24e80350bc60e9c3cc8c7d06b603e408b43a78bda022c0078337074e00d4347843714fe212c55f82f7158110de01a800f0bda022c19b83a711e2167c30784368a733d1c19b4505893a16042af8d36874f0e9c04343378bda003c04580350cae0cdc2038635136617dc3b787151782229a19bd21d010e2a5c4d98332801f12642ab800f069e0cda1d3c9af06b63d444b943378bda003c7a3803518fe46ac07c8337070f007c80843378bc6045e4ec8c611c41003e24c808b0bda141408b81911f660cdc1a9837d001d0cde08b81910a0a022c24c8fb30b02178c24c8ff706a6151c010842509be129208bc117006a487419b8a97032229d446443378a0a022c2f689af03220b5461b831906ce313210dc0f5022228ec1d34117932a14e404585ed0a0a12641a981911f66023c007ce4b18c2392c2c085e305aa086c0f190c3001e045c19b408f8b0208841b884f707160e1c16a8e391b0e3a5c0478e5503c7078c0f049958a7200d455545478b020a741a98fcf18c2078c5ee4539811626bc28280350bda12fc4ca81910c220dc41a981951f22160411085e309ee0b5402e8e9f1c723a5c6c38503011e151c0f18e548a0b14140c888628a0b141401a85ed155612fc24c8f2b0a7225748eb8ff095572a5c90e906314eb12fc1d945058a0a022c2c089c986be268e0428245048e08447914995978248741d990628a0b200414e8611006a178c1af83a1007a064443185f7132a1dbc20a87150bae140c2828ee31d56375475683b122b526562fb876f0e2a26524cdca87090a2a6a4cac3b3232923ee2ec85f114ea3774343426b853a0c7432184fd04d60baa445c11904370b5410d4879863a325c91645f18bb2426c3b791270be11ee63058607151d0e9e1d382ca8a7316048e78cce874f29b419bc6bd04810a2e17b8aaa83af428c8698b4f0cb5026e0578f648117026c0eb84ef0aa20d4c6cf8e4b032e021c04540e38bc627646858fce811718ac30e834f09de178c0c78fb3142a27640718d0b134614e404541d781360d3c0c781970332075c1458313074e065c19b8407060e00d44ca43a783ae0a2c189830705ea16040c78247048200541008d23032e066401a85f7131e1dbc36389090f0a298c1d388fa8517075c3dc828b10f2193c27e487983ae1604445818f0332026c0eb8581006a21e444589950926162c3a249958bee1dbc38a88ab152e229e5d790629117178c2a58e7717a121e60eb809b181a32f43f7c21320711ee604d81d70b0209047ce8247010a348c3dc858119ae174c87691a88f73084c5db41d7832e075c0c780350ebb3f0c0cc921d010e389a0ebc197010e2a5c0c78035243a22ac0eb474586a61d12347d21d0503021c5bf421b8ba2172c347415f81f210da04dc09b0bda057c0cb821b1116266c1ad828100e208c44b980210eb9086e04d815f0bda065c01a85e3010e086c4d9849d031e1e6463e835b01f227644b98c6103723882233c41d1b8a10de1ad847082bf057c24e84370b02091c0ae8c7c886f127404d818f032e1e6463e835b01f227646308471207a0e844d48a3c82bf026c2f681971115026e04d815f0c1a193c18984371f2e34b419d8466886f026c0af90b31fc2099421b8581051a2e0c3888dcd00e21332388ccc12302053488b443782be026c1d2d0b304ca064c149415f813600d42f68437093a057c2c0828d1336416c1ad83a507420a04038823113b21d7408c87b90e223c6a3dcc5e30abe106483b90928ebb46a40118e4b0372157a140c581051a416c14582450502157c5ea43a586b6266c2f1860f11e23cbc20f91a91429057e0cb843702be026a0b2c49d003204047f8415fa1061d741d2815f018a347a0afd0a92106021c2f1833b02be05ec613816515fa33720afcd2d093a178c1a0816305b239a40af475d9a5a0d6c3a2c9d90eb91c46025833101bd10de21b858117061c444ca8dcc8e2317b404d8437032e00d4308829d060e4604116813f0e222bc420a88ab0bee1dbc38a9059085a2e6459e8ebf16f11c462c08b8303c2157c725833b001d10de90e8035032e021c4558b7e866722ac83142818b02091403a84ef0bc60d6c3a289d91b9a43ac81e83a10502345c21b8878860339544e48e131cda0c04747409b813613bc3888581048e3e740428f7506be276481e83a10666037c7f64333867e0ccc0258f968e23026c3888197010e00d40c7859f036b26a40da459fa43a167a0dac35b09de178c4ec903d074228f42f781b503711c4604d921d0bb21c448598fe119820c540cb81930942021c0c3873b184602c45888b310fde1ee2388d21d006a065c0438a970e22064c82d90630fcb469445347118bc6065c04385ed243a0ca401a82cd1352475c19f83331ce62f3c2858ea91b3238fc7448dd5049e07dc38847458c22084c817459f9e5e2cc470741b9853e1d120dac1cf0b3e08743f281b52569026e2f6809b037216041208247010a3bb2861d0eb1c96) (q (ReplayFast.packedGroup 6 0x131c25744cd90be114422b8a2c897746b451a44b790d621b454544b181e600ba21bc57b12e910b66558cf10e7d03de2f2841f11be03da207c579075b17641d685b10b5e3bd21eec3dd14ad0ffe6d185af0b763d5a0dcc4f3037109f6307860d1dba012c16c827d02b21c0a1d2c60f1e420b62180c6050e850a3624186f4847b181c8394217a06a085a119c16b1a41020e24f808282fb0dac76f407b80ea01ea04ac0c502f900be0c38095006a10dc1d2864f0c1a12dc4bd823d0466330414690b30626065c2078ee9067601cc1808e911c763a6c7378e151ba602e40174301812a003c01a90b3086e12c41d2828d0e223f843278313031e10b40cb8ee900e6183425b897b047a08cc19d816500ba0ca429483012166161c1ff8813105e18fc3fd44b7812a10dc1d2828d216609943888fe1031e133400f80711f6618ac76c442d892613242168ee88963025485984371982077a21bc095001e33047f090b30c1a064c0c3873b086e0c5461180b1047e005c2c291c306c910de04a800f006a064c7f090b3030e1cec9168cc1032e063c2f68559086e02c413784b1213a090411f862b02ba00544888b771f8631f48c344b1832e063c01a860d0b0a470c3ae4437802e262a216cf2f1f650b7e10182de87ff208c5e6866d08ae230a1eec57914490d168e288e6866f1d542b54117837e278204ac035066e025408b8345112225821a2c57916d90cde04a800f17e1025608b800f08da1dbc3a08197012a42741a2833723720f721a2d09d179a46e45af4337954631044a14095832e045c007909d066e0d142f3860507fe13ac04a89a687ff11b43b7874112b2070c28043459e8e2d7c23687770dda2f3446183ff0912115c26b4337801e42740cb846d0ede1d0408b842d031e0d14236876f0bce18141d3833709d61c92216c00f166e2e3423687770dda2f341ff844909ad0ffe2508fe917990d1649281c320960d1444980f116750e9e24583a687bb249462081c320962a121d3c57923a1045e08b8a6a866f2f645b287bf1731045e00785ed1972045c191c7ff14c5086e3b781d78e82433a0dac3eb1da1045e0078a5681c7298c0e18952801f17b4045800f01c6045c277835b0b023bfc4ec8d9f1c963c6c6078a0301bd045e08b800f01c616046cf8b8323ae3b6208bc00f01c616046cf808b1391038e00780e3069e13bc045829103ae045c8f7821b036a0a0629687988437003c071834f03ae00d427791ef243a0a0454c821a8503003c0a180e2843717dc3b786dd209e14b421b41d7811600d400780e3022e17b416a921d03ae48cc0a18bc1052206d403a80710f3231fc076821b05022ccc60a84850fa50a064c28459108d086e3858da30fa1075e04585ed001e038c08b82d5052213bc8f781b51352469473e807500e22b5c3d441438bc6183c797841f03cd045e7a380e3801e075c6cf862b0c46154408b860d01c613bc04580350bc617b414882d51c763a0431d81431cde088c10d872911763fec6db895d1f95086e2f680e301160b5401a800f0436075e07188630bda038c04582d5001e0a4408b80351352075c3f2863b0501075e0718117006a17b404582d5243a18ec0eb42e1a05a246a08bc00f06d6045a10dc5511d3d045e01a80e310c6086a088c48b089a17c2071c00f06d6038c007811701c6487401a8111152e0b8453a89b285c31764385867d0cb63cd42da8ba1089a283448d41118322021a071c08b001e13bc01a85ed022215441a98d9f0c4618ac1708323028606e407192651ffa3a7a191c29d010e303410c83fe85c3487401a85f70ede064404388ab11f50a062fb876f0e2a413c75984b108fe17dc3b787150d8e35cc17082f5027e44ec7c7859a8223003c90e80350436044404385951ce5086e10d8a751155086e90e8281243a12fc5e0906283af17c43dc90628297471c4d841179366044625d872f07ba31c431585271901003e08b834f001d023e0428244801f023c00781990296075c2c0808b03c6045c1a983371dfe276410d80210221086e0eb808b022e3bfc191414b83ae022c08b8eff011e003c2f68657080e06641a989d90646109410d814b17590c8e7e7837d17fd086e08c84251941023e2f6808b03ae045c2f183531dfe086c0478e4b1116318210dc11706a6022c19b81d70b02086c77f89d903c60e9c2788c6102230444165832314da08ea1d3c11706a6022c19b81d7006a003c2fb821b1dfe2764306876f0e2a178c2eb8415074e18d42168d8f1ce50e9e10d83a7022d086e045833703ae160408b83531dfe178c2f684b709e2086c63044b7822e075c1be8e4a866f075c08b8c0d066e0c743f7922c88430b5443c433783ae17b4045800f0cae18442c085e302c20cce21082448437174c2e881e10436222a0ebc117069e003c01a85d9010e48740eb8333174a18d454c867d0cb63cd42da85e9149626e49208ed28667003c01a85f7209e021c19b921d096e22ac8318acb037e2dda0ebc00f010e00d419988ab03ad0e9e23e874486672a5c90e8332822f003c04585ed074e045c60f835b0bc6157c7258c611e8e222a08bc3a70b02045c0458b830a0a16048eb899922960912282d22d06be0214210cfa1048d0e9e1d3800f010e045c30685ed0abe151c29c83a10a0a0d6c24e80fd18961744289862308422d0229cc35b1e5e) (ReplayFast.packedGroup 6 0x491c55d891b164a22342f58f450f221e5c36e86ef21b6267453a8a17148229cc5d880ed208e29ea0ecc15f1112081c3a88abb03b2198c53d41d9810a2cbc0ec86f7146507660af8889040e021459786ab135617fc92381d90a6e2c9428f8b28911b12840428b2f0c4a194458c84a31fbe2c323a8c75102bf285c0428b2f111a29ec5e88b191eaa2aec0af82f5065a1bdc75c8b5d09de2c947248d0282bf2f4458c888d14f60a741038085165e1fb40af8b0301e2112c4e48f9916191c063808b0c97a3081c865488d840e432c14d82070bc2089c58c865f1576194c5e88b0301e2121c4468f3f161a15c45e74bd18cbe3f1455d465f810a2cbc14d82f720ce03c4581849d1829081e0428b2f142e0b3c1688abb1112081c53d82f700c60a6c58180f120cd081e32f84ef05a2222450b820716ba2c62103c2070cbd2b5e0df918c8cbf285c32f82cf1576246c4ce81bf05a222244f486f90dba0ab407680f120f62c0a32fc581164a021450b85df165e178432f8b190ca2303c8348a7b161a184456b8af5047a2ca232fc581010a2cbc59285eb059e2aec1688889142e177c2f0865f0bf22ca472484ed093629ec14e8ff708fe2d746dc82b705d608044df85750f122bd25aec29d010a2cbc2f091ef13022c0c58680f10896272232fc2d1135202145978b250bd60b3c55d891b0fda1674724849b14f60a74856828503d6046416582f5065a40946814085810a285a320c45f03bd02160428a7b0c822aec68c865e8c830b3c320465f8c962d7458c864b010a29ec18e864305ba18343748b03245a3e5c32f91ee8dd3121c078844b198e17f636e871517a1021632587ed142e0a6c6078b190d262224049808515762c0c24386e8840f153c85e4085942e018e031899d05361fb40428b2f1236490436e86f9012618e455d4093859e23ca042c49d186d018e607811d05ae12746218c4b165e018c3298c2680c7312c597849d16321bc42038b29161a021425180630bfa17ec2a782072246024a625c60d0c963e5a621c49d05ba2cbc61bcf55184f2aec60ad20d1a7d303e8658c0f059e2aea607ca17181e14b424a8c7d165e03b469f4c0f8fda303c5838b2e981f285c7648889160603c469f48db85ba2cbc2f38b21142e3f9c46d4be38b1215cc2164bdd837600ba5e8c2a90b8210ba1cec27b073917be30885ef06bd2c466618ec2873b06fc5b9839d140d2afe55f8ae2940b272c13d893893d32c4448d46b3802e458a126c575230507ae0e581c90045076e4f481db03fa07d472341db9af607cc6b741a1834207ac359824d03b5263629b85fe91db14dc85e45f18be223b450281bf13192ebe122824704be425a4dbc38b135124ae4db892b145d28664298a18975b18446069220878f01c403b83c6974b10f47884b81806a179c32d423d890a08f256bc5e315ad2dfe2ef907496ef1d3c0094b3385ca336a58dcb1b166621125a0c17702f245322d2c18d0b4e440c2d24b37824a355c0918dd6966709ec42a4b31937a09ec5674b1b84f621ea115c27b04552c4631c899c88bf02bc22f496d92da353409281211ab5282e505816296133dbc34b4afd80320d8a575c0150196019256fc18d22512b5e2bf8ec095a318940b1817321f51c1e01a8706905f20ac03b8075213e20c23fdc7fb0aea20ba565c6330bf92afe4a6827b13c106e610981b8955716743014a8b86a628ec7e74a75853e2ffc0e485810a9e078c93182c70586084c107811b0e620c9a539ca45053a04546f88f750212160476c4a6d9a4629041754a51857e292e5ff802303962e0251dc1191046344c0f44a2d86b63ada510c4a31e9a3dea506c60f09223ed24e4c9c91929282e0b9869693933d2c7bd49c797ea30045e18b6b047a2fea4dcc105058926c627689be934f26ac7b18c7b13b6174c29490a08ff317ac3fc49a58c1e050c2334995883e2652436c86d1b49265630785e5008648da4c8c55518ed057e7b0849d18fa186c0af498b93222ba212ac2550a250f6e24f83da930b17742ef8a3492a70d644ec49478bba177c517494594e62dcc5754935a2ee15647194851852221442b08e329253176c7e3491f97be23ee2438b9e91cb2514243893091b30d249024397882e0e5a279c57b09e51c8e008838d0e4515360e2854c91933b2405480a7014a01dc03991db0e62186c3128347181a3572430c8611252120c49a486189022182453ca0b149d222e56e8487159d21be13d8974908f298c0e1884690db107446f8c4e90d707047e088e6838307040e288f690bf0a7c8da8972909715ec473484794c6071447248438bc241941644839862220de08d82c88e071c0c41b81c31085208e1508dbc8fff090c12381a923a513262648fe08fdf0d444b947e597c6121c5d147d397be12245b547998c16181c437475d8bb6122c6b8435786ae25ca3a3ca51090e28da3a2cad1090e2b7a394c6051bb915ae2b584f88e4b1284868456b8b7215ac3a3471197be382c59644f38c0a13ca381c1c510711bd62f688bf06d6292a279c1c50bb613ca347cb1b128d18fe2bd921e8c6b294c2438a388be313dc46c459fa23a298a2cdc07500e2090a2b5c6cf1885155e8cb813c82cb084c9594085810a05922a3ca6d21d60b0a29cc32d159d14160a782f089e719f490190f8898f193c186832104323c0c7a18642895f)))) (q (q (ReplayFast.packedGroup 6 0x3ffc898860f0bc211fc45580e116ea162c320815319160a7477082f1215e0eec03d88b88c8322ac5ba86408efb2ffc2aa8b828a6b2d040ce43e78a6a0f9c85c464188fe222c89c8641090e2f843f58a4e8c8328d43f58ba085b32e342438bcc85873e2c3be8fd284cf0d6455c420981e60a447194151850a1904488410993b20b0a070c22f0112127c2c0810906b23ec41e380e102c63b840e481eb029e054416c9149015e3c8c7e940e181c21604084849f078e03d41334109845e205c0708191185a2ffc52580e10112127c2c080f502c603940a78ed9069604240708191093e30a411780890b0204e40b18ee103d6143c0a7834b2252233c0578bd51fa5038607080890b02178c10483fd1dc63e9c52a4209811216047d880e106b2127c1e38863073e02bc2f1822f11122234284845f1fa608248a4807b142922361178ee0911302242c08fb101c20d6424f83c710c60e7c1aa81eb1e1a25744b78fa502c5218e0ca81890b02178c1d48bcf09be227c0f58a4881c308bc0c680e10022034443140e1893e30a4133822f031a0ea460380e0902f143c7704267845e07ac77040e1845e022424f85e302a2109c44f816302f2038434b85d70a123e2a117c22f0a1e099a16cd08d0751099e24f80891f160d542c085e3031e24dc0a38a5f004225740b1422f84ce022424f858117fe292c11780191b9a34dc19c8bb684cf01dc04e80a9032e218a117c49f0bc616040c3822f1fa624dc75783df05b108be0448a4b03962ffc24f85e30b0208bc40b80af04d2099c52a83db067e208a431c0110696104240bc5e304122f548308bb6900f084c0db47e983761fa23f6c6230102472a195c7ed01da411c36d86dd201e1be419587848fdb127c0448a1102c51fae17b808914661be436e86c7208e44dc7c747a18bba29921fdc3fb069a2c723cbc3fb00210aae155917d0dc613fc3a8c6cf202d1c062ef8607137e16fc79f46df8dba416487146ab8bbe3b32218c0f11e6210c22d3c5a700c904ee064813a8cc7397c74381f11b2511ce23990dc8cbf176c4a344ab81b2118c255459381e632fc180c30122fd131e488895e86030c0452c91fd12ed0c064a78a5913c507662f1860d0c9e0f6a045c18319bd018e0318b2d006a018c59681d9165e285c1808a7b0536022c0dd866120761b943bc85f30f822c644d984571385022e1808a7b00c60764597808b1576285c16e8b2d001e164c2638355125a26cc2fb87e90ef1164e007829b0cc240ec372877906aa17cc3e089b2898f267440b8a168603076459782dd00c62cb43f68301001e24b418e922d06b22edc10980868603076459782dd0bc648b414e8301101a19342c0821918710c060ec8b2f245a06a4917814f05ba1fb401181cb010d022e0ec8b2f05ba018c59685e30c1a193c1ed808b0376285c3f6818f1112089c53d86610dca1de42fb845710c614b458c4227853a131a0ecc063165a236c0ec8abb142e018c596846d0ede1b7482785d90bc6089c0dd866114f618441808af50b26152c2b88e85045a2c322c9cb1906022bd40ec8abb142e018c596846d0ede1b7411381bb0cc229ec594865f0b262c3232fc57508da1dbc3aa905909460e448388fd518d60bd42de813f100e0bba2c9ca17037619841168a7a8603076455d8a1700c62cb4236876f0dba089c0dd866114f6178c2f3849f0afe0f2458c808706aa2c0c4d98c5722ae105c0768c8b1619089e0ec8abb142e018c59685e7001e0c0453d835516061fac113430180c62cb40ec8abb08da1dbc38a85e300c62cb4007849f0afe0f2458c8a1706aa2c0c88380f1044f063c44441d980c62cb423687790dde1fb411381d906020bd417b8a7b053a41ac17582ed161a053c0a6865f001e198c1aa8b030b26120c38546638422084c1ac81291639197e17b8a7b05ea0a74176814f05d61fb40d489e90a3f072c011430180c61e84596422780c62cb423687790dde2c643b781d9142e246c2f18063065218bc32b876d1d721b745968227133a16042038b0d094640fc53d829d00da0a34581422780c60ca43178657165a17640df827b21b62d2492082f514f60a643d3906b05d62bd458682011d89076603188db1659057e30c91b10cb502167a0904680c7285c180888900c62aec28f81d902be2c843f6865f010a29ec0dd81c5133a081e4b7821306ad018e0ec851f060222240af8b210bc2194c50b8c3f00c629ea0eccb03040e2c643318abb090e07640af8b210bb6089c7f387428cc7081c58c84870a3e0c04444815f164217841138653142e30fc7f380f11a7629ea28fcf5515ea081c58c8abb0912057c590857903b2176c11387428603285c0af8b2112360b441038b19044e3d1c2ff8b030a6e121c7f38596810b021459782071632076419686df0dee16d414d8eb914f63d1425084a30e01081e2f08651040e057c5908c3f0601081e1038301981e29ea103c0851eaa2aec0af8b2115ea15e424c81d9165e19ec40083b30bb60c020ecc2f502be2c840ec8a7b040e222450b891b0386147c58180f123c62ca228fc15f1642285c48d81c323de139c0af8b21044e2ca47f3925d0c4a11fc8b485fa840f0a741688c7a83b3021459782f71eaa2aea0afc1d905ea057c4448207010a2cbc63d82d3053a2aec17b8a7a83b30214597815f1112081c0ec91db05a6) (q (ReplayFast.packedGroup 6 0x4241b983751cb235b40979088821339540358e53013e00242218e5709a604b444140c18cd202e60ab8e0c813f0df41a7836b0bfe45dc72c406b80d600ac205407d82ba3702035c02b07b2495a02bcebb1bf100260048e5300ae01ac1ec912880d7332c0048e5300ae332477184e109c613741e083d90d75015e004817d1ca50026004811d002a002402b815d1bcd0026035879f00fa396441580091bce042472a8037024a35b203ec0091bce0474015908900af015c6b6400980d6370408e802b013e422403e807300ea01dc7068e431ca235b40138009067d027e0358e59105601f6020879f021101ae6e0811d00561c6c6b6802700fa1dec035407d8056047438d8d6d1caa04946f38dfb01ba0dd46e080b906fa01046e08d6d004e3324665809f07ee0d8421c83ab00fa19fc3398b1f12d602fe76d88b8813f39146e0850f0a16386c4b582471f010266028806280d735b472a81c700d6395a04bc0b907ea01f2034c69b0255011e1e783cd1cb6389472b402b808e00aa02bc1251ca9011e0688e53008e026404b83cf1cb619742218e551bf2032405f85d30baa0cdc05980a3013e028404e8cc91ada308c67b8dc11c8a1dec013872d2052036c11082251c1a085c721404780ae02fc0238d6d00d20af46fd406980ae35b405f83370146027c0508c231b822cac3378fbd00d237e43348e0d05ca2ccc0c984c3228901a615e80be80af028c050809d1c9e030c6e080c919ee3914127806902da015a034cd6d004e391403480bf066e02cc83c875f12d606ac66a40bf99da00aa035c4431bf5015e2218df8808f0cdc1bf8062805703447298e57008e00aa026ce57008f134c72a402b9cae011c0158e51009a37040628e4504a2396c1df9008809b395c0688e53079a015c3418695009a01aa02bce57008e0b640158e5101a2394c1e6806b066e09440268e5b0e1e402433983ab163e09dc102402b81a2394c1e680570e1e19cc015806b819e3912015c337049e09441258e4f1cb600ac6e0865d05b21d7c58f402b9c86034472980c11ada0cfc72c802b1c3608d47924057866e034472980b307e60ec46e080c524463912023c04701863702026c33701a2488c729404781a2394c72b83cd066e02cc03480571bf2011c0b7804c80af03447298e57079a0cdc05980a30142027406487611ada39140228027068601ac70680bf0d4a015a05fcd6d1c8a0cdc0688e53013a1d7c4b5839d165619e434a80bf067d0e760728cc91996110472a88b9024a379a1a1c027066e034472980b30cde1c3402b80bf0ebe0cfe32e8e5a809b1bcc026870d08b60fcc167c3ab07620b3a19bc0d11ca639541ba82d9819235b2167c3a11ca101fe3b8807f0442089470d885d1c85099e63a8c730c5908ae2f0864b0f4d04368de90b0812306fc5a6407b914e01ec1108087021a01ec445913901220e7443f41b1a3261de20a4c29d02a641ac17882f5040208aa086c8ab0292043401a82d900f6088404386150c2e06c419f868f0bce23bc8e288dd127a24aa0d8c149021a00d416c807b0442021c167846d0ede1b740d888a6829344c40a484ef08fe178c16c858b04cd0c562f183da85b30524898847f0c9e0c5425784c9031e3ecc4104149829221fa167cb9113a218d20d8c07b0c2e224450387448293052408682d913a2229a0a4c07b0442021c89c81d919ca043403d814917a61504236876f0dba281c453414983b23394889807b021a185c2438149172a11b4048876f040613b419b410d914e043448f91310c1e178c32983db1155043616c913108fe183c0868ca5123d043648f807b038a0884043913905360244101810d05ea1e0a086c10d04ea0b3c0d8433f9206121c47f410d853601ec0e2810d16e508be5b98f8d0d9902465cc848717b101ee320833f012201ec4558fff045e12ec265433f9ffe22ac03d847f045a0cfc85986f506760b0a19fc07b11563ffc117847f0b160cfc310834306763f4c7c581a922190d0e0448583030e0d0c6098eae86871ffc1a1433f80f608b430788ab1ffe160c5e7833f0e8e17442e990951e0a151c1a08fd28e8f11fc03d8fff1156183c2c5822d08462ae4021909483a3074460b80108e8b2a8454646f5831e3ecc47946419ffe22ac03d8a0d226101ee03d88aa8647058c1008c3c80f701ec32088fb0645190619186411ffd12ee30b84ba8c83233c2438617146a224443f432380f63ffc467888d06461d1432086f5154a205c3a346f58dea1f92320cbdb01224adc3208747053632a456a46f58e8a11fc3f58746864701ec7ff83230dea222a215cafb219e10ac4dd4323919e2234606832303763e2c898906b1826340225dc4bb11222182191c61710a60c8c95b84ba8647185c429832314a51bd67ff88cf0c2e1bd44fe889112051bd603d8fff119e0224446847f0c2e1bd425d88530376222237ac07b1ffe1bd430688cf111a185c21188db1dc206ec50c85950999236e3f48853037625bc7c5886304be02dc77346f5911a36444678b8911b61dbc36e86f50fd2294a37ac6170856411c6e586f491b717dc8b8897106d6299a3f4c29b0bee40ec3f48778919f038416c488d806a247a444c96f10c608040768ca702c6450c37c48639f1609d4758481796720244645906b01da0bd419686f90dba0ab40e188e48c832a4c2438aa480f7) (ReplayFast.packedGroup 6 0x2c17a8037088a212477d84250a2600cc1a9900b059500de22085fb0c36188c32985ff0bc631dc15c81190566175c278803700ea005c04e80a71dd6017414781cd153900de2788fce805b00a4606802d0882046491a8fce805b17ec3118653217a11142128033010d002e2fd86230052189430d834f0ca617fc2f1800b005a0abc0ea8c77006e2ddc45d834b00662b92016c00b005217ec312861b0ca642f42f18c7724de00dc45d808d005900de2e88efb09e212940bd83ba805b002c01b80290bf6188c329837f005a076c2228291084a00ca023cbbd17b2128c5fe4037801606ec1a78ce90bf6194c8668a810c4600a485e807b0c4a0d2c0168445082a1094019913f230a03b433e8f350e2e0ab42198a348067415469c402d8bf6186c3118653088200b2005c0290bf6188c32985ff217a002c66b83530ba23bec099926f094900a6014843d0bf6186c3118653005b178c1a985090bae0ebc015d05513b100a62fd8623219a42f4005834b06a60d9c5dd8920801713c466b40098016002472b400b805a0dec06c80b8801300a4016837b1ca6002c72883b11b82002406c8d6d017a0564706837d1cb220ac1e5802b02f20f9405884430492015a014c00901b235b401683710066379c014837b1ca602f402a86790d2a002c8708e50805b00dc01680471ca6002c72880d91ada002472a8375009a395c2698af311063d1c03e404d808e394c06c8d6d1caa0dd401b800b1ca200cc0048443087a04f443e829700f900de06c8d6d008e394c05e800b1ca200dc32e8e5b07a600cc6f38029001200ac1d58e5506ea015433c8695170e0fcc72284d31cae05e422183e5027a3ebc07a402d808e01340168dc0809b00cc02684d10016394401b865d1cb60f4c6f38cc919960f140b0815909be38342558e56809b011c7298037001639440198c7f219601f402d835d001e2daa023c02b07b210346658cc900560f641e08102806f03646b6802b1cb200dc729804d1bf201ac6e080470066379c06b80d91ada00246108b2a80d70f0c679404d9dbe0f6472c882b0066379c06c8d6d0052002c728806f001200ac0ba8443008e066c72b824907a2013472781710a5e0354722877b0176042a026c3d91cb220ac06c800b005606047ed8d011f9a1dec48c40379cb200cc6f380d91ada00a40058e5100120f2c05e837700aa19e434a80371bf2110c02683f8806f002406c8d6d1cb20ddc0198de7005202f402a866f1f7a19cc1f5882b0056041480d866902de383472b83e51e6e04f401b404786f23952022c45b075100de0558e531ada02f4022802b00d6393c0b68037008e3ebc91f8e42806f002401b406b8012340401bc77b1081002e01b800b1b8100de1c680dd00d6395c6b68037013d037601683831996332401580dd07720f7c081cee3082103761ef840c80d7395472880331bce35b4014800900d612a472940b99ada395472980331bce002401484a880d700ac1bd83d6805b00cc6f3802d001202e401b80d91ada01ac1d59166817300240198de7005a394c72a8e51076202e46b680d980563d6205cc37500d5027e03b80331bce00b40048b2b00d60eac1d0847308b602e4706400b806641ec01e83bf06ca01dc04f800b1992227c6308ab8813f0efc4b4403786e200ac01b905b01b100de1b8802b01ba0e84237803707ae394a01bc3eb06e200cc04f8c7d006e0d7a06ec37100560edc82d809e81b335b406c837101ba0edc04f40dd999a00ac1d08a9f20323144205835f06ba18ac7298043220a003c38840d986e200ac72a837524b2394a05cc0331bce0364337867102aa3b3c0a2802b02d605a472b8e4f07c23f6c68080b881830f141ae407d87560ec41af803d1b8100ce019807c8173390c4568e44806704dc6b68027006600240ab8e0d153e02e4729809f059e01aa04fce53013e35b205cc191016a0114268800909ba3b5c72b8e510466118c124879b07b2313204fc3751ca901fe1ec905680d72cac05a87e0806700cc1bd806a806700cc02080b900d601fc415837d1cb101fe6fc806b1ca6030404f837100120f3c1f780471cb639141be837f1cb235b460186711d9e01fc03e40c19ca601ac01981031bf2027c1e58e5106fa0dfc03b80470ef6250a05cc0dd0181027e04f8e5702f2394c035800900560df41bf83e51cb235b441580bd0162092475d80b8813f00cc04f8df90207037402080c1825a040a04fce531caa01ac0848d6d013e0302084c37f00d503061b880c0813f002404f40c1817a0f3426990d8813f3ef4060406b806601041af8363093e30a4019804106c60d7c070806b14f2027a07acfcd110d027e01580f51cce0084019804106c60d7c0708009013e140c27789c5010e087466687671f9a20fa04fccc919961d3a035c03300820d8c1af81571c1a00ac0118c6100c2038403583d50cba396c72a819f09ee027c1ea8e1b1caa00ac14980ab015e097c13182a310e6390c727924705b6265c45f8a0f037e242a04fcd6d1c360eac0048e4512d60bcc35686791b821a541e187391ca501ae72a802b00b6396482d8d6d06f201ac3bd8915122e11242ff891c80d70a4c0578265107500ce0358e53006635b472a809f021237e4097800902ae38343348f150cea2cac03e4033813e00ac019412f80560dd40198d6c821339540358e530056))) (q (ReplayFast.packedGroup 6 0x181c033889d14ee29ac03d8b8080d7295c65b80ab00c60dac52e917114ae01ac5278cb70156018c1b58a5d09d217a43e6876f0eea1d0435c9087144a125c0068a6b0b3e1472055c067146a11342fb876f0e82462c531406f85ee2802035c067146a121c224803514c63fe44b24067806a02ac52b8067144a01bc527848900d622cc05c8a010c1602d205cc06b00de021a035c0670156295c00787cd00d502d6831834f233902ae01a806f149e3d1c43484570bee1dbc3a090cf14c501be0378a570a5a29ac2f3809f94c600d4673406f80de019c3e6800f09de31fc2878f490c1e00d407f83a11a4d01be52e8067144a1f34037916d14ae0d3c4d2406f94ba17a4037849500ce17643e68a43013e003c1a78a1708b214fc43485f3189e413c0e48f78813f019c51284850c1217b452e85e907ba016432d406f80de290c04f814300ce28940378a43015629ac633876f0eaa1db475c8a5d016a2c2c95d8a62816b0e341268a62815700d40378a43083e019c15d90f51ae6429c2fb813f05ea40f4500876f05323e1204fca5700de290c20f8067006a027c50485f70ede1b1c0558a6b057643d46b990a7027e0bd481e9121140102ae01a806f1486019c5128fd909ce16fc81e829d140223343f38acc813f00d452b806707ba00bc0dd8a1880df019c5128609090a14b453585e700de0f74569406f80ce003c2968a6b08b617643e68c67209e3de4035c1c9235d019e033806f14d5019e04f8a43201a027c521835514ae298c01a85e500d618347028975187e280452780670bee1dbc3aa86770d31027e1aa8a63006a181c7fc852d149e019c240906280df00d42f38a6306aa339c52b406b8c9a293c04f80670c9e00d42fb87790dde1dbc3aa8a090c4a02ac0378a43083e3d1c26188690fba0cbc17a827500d502ae04f92b700de290a04fc64d11aa027c3b780350bed027e0558a430c12193403d85d9013d02ae32688d500f6176401a92b70bee28043b7860b013f1a1c046ca631ff203847bf407d90de23da037c64b14d20d24037915506aa295a037c64b14d2193452780670c9e28247a38869090217dc3bb86ed09ae128426d83eb0ef21bbc82786090bb219f43ee832f05ea09d4531907d1efd01ae500864908ea161c161838d14c625d47bf856c80cf13441a4919c80bb127c044832312dd01660778a6880af125c89e405586d22baa026c1bb220900fe17b8706807732ac3a486e5054e16ec27d4037807a0d8a019c84f10ca06fc41e402981e60a440148abf13c2253452b81bf007d00a6019802910d600dc4ba8fa910a500de0148033006e21ac079829100762824437803f926a0dac428403b805200cc8e24037868a23da019c035005327cc148827f01e60c0449a88511c560b54019882b197232d465990ef1e0209e44af80370052062c60081bd15663d1c0a4911e806f257c76191d9136a080417a8cbb156500ce5f789f314d22bb44af85910df218e2014c07b01ee2362012d23b17b10006014800506fe002c2f183711046037c00480330076015c01a804d006e23e402e8dc31a860e5402a8fab004619bc012803f00b20d3c00080f1126101760148823000a00cc1bf836b00ae07ac01a800b11d200245fa851700ba35dc6c68367044a077c6bc405d80ae00a4004800b06d600d45fa85171046001401981eb06e20124738836703be167473288f304fd01560d5805480af00ec014800906fe0dc46c58037009a374c0248e6e80770dfc06f8029000a00cc41185e3007634e40e689d900ab4314782404d86d6001401981a9151500de01b837f01be00142f1804d08823c12026c36b00662a2a01bc02906fe1dec0198823059234e44714033805200241bf807300ea019c03880771056374c6c58e6f1d2a385405a8253006e00cc7018ea502ce036c68340498ed22c7a01bc11506fe00a40048075105639bc1298d8b00e2374c05a80731c2a01dc74a8049001600cc417909f08861e8c74f8ea308ae08ca019c0a9014e00b61b585a080530dac0028c0b014e069c54540058696003c005895f06d600141a5800f06fe002c014802d069e0e4a014c5e30c1e108c01480370b3a0a148458032806f108c30784c300aa0a4401b804d218d01564888665006500a62c386b7110a130c31186490a2600a42788a41122100b6002834b001e002c02a85870d6e00b4005834b001e015435b8587000a0dfc48880570c860ad4189827f1af23a040fd8e2a80af002c1a5800f0d6e497c0028def0c9e0d3c13f8a470c321bbc1978aec80ab0dfc02a89110a6600ca02ac34b001e002c00282912106077c859834f130a271a019c03300aa36740fb8e4080ab07f40fc8d68809b193c13783131e9d00ce7468d8303f638d2016d0b3052100a614887870f1e0cc44e2400580160d2c007800506fe2ffc72585810ba613bc0f0802d00660904062895f138a00dc2c386b700520a5416a8263166900de4e2828502a21674132833d231d00ce11884c6805b16045ff8e4b09de078400791a3048a3b6412f895f005a161c35b80330c9e3c8a019c31d0c8500b64e2828502a2167419e8d1a800b01d403880050b020912002c82b00e201d469680050f8500a618b90c6801700a42fd86250016108c23a8cf518a2039440a83670bfe178c159898118c20d341d1400b805217ec3118653005a) (q (ReplayFast.packedGroup 6 0x257c07e86530c96244c519896081fb030c066895f23b6030c066895f0bc223dc04980ed12120a6c3058171108203f4080892f00f6341449c860f1c0a213479f4101908203f406180cd12be024c24f87b301f2178420e8355069217ec81889b70ab6171446f40fd82e2250c225845503be24ba066c909012603b447b817112863f7401a892f1f5a03f422b88408187024c07688f702e2250c30880cd01861e9c3c685e1125e01ec8bc895e818705c4061810112be08ac4b088f7019a024c0768943053a06d4497807b03c23f8c4e4816912720bd4211892318d9078604980ed11ee05c44a1844b088e2104031811505a203ec4c885ff0da6344c7ae894d0a6e302c27981e311cd06d60b880c30202257c11589611226024c4a180fd108206d422a81df8692018a0dac1711286024c47b80ed02d20bd419690670dee1bfc2da8eb90dda3d1464a87ae82d30a7404980ed11ee05c44a1906b05da24e409f84810946325436f8734820323dc489809301da05c44a185ed1fba24bc07e884105aa115c62e82f5053a00d44dc825c818705c40668611093e3294327895f12c2040449782c118ce1dbc38a80c2820305c40668611093e32944af8093128603f407c81011082115c1168cbd010e24e410981b5163902f631183328127024c24e8c7d012705c403d809312be24bc0b48913058200d42fb876f0ef21c5437781df20de02f20efc95f006a17dc3b786dd11ee242435586610376077c0078e5c83bf23dc4af80351212244c3f4884c82d323dc049895f02e224bc03d8f2d031e2102061c22d017b421449c4093817a0b4c04980bd0ca6030c4b085e102e201ec49788f712862104078844b001617ec335894d18de14dc4aa84e91b6213cc4928e0511cd02f647b8913018625844978171128602f442080f10896272469f89390eca242205ec093017a25542a98c76817b024c05e800b129902f647b80c312c218140b8809300f624bc4a181df017a239c425886b0a9a05a427d41df89ee23dc0b88943124a39743ae854502d314dc63b8840817b13dc47b89130f66127c0448ee10fd6058c8578909029a02f47e991dd1e45030e49788f702e2250c3258f5512261ba434988408127024c08a82d10aad024e42080c3125e23dc0b889430c961ba448987b30125030e0b88943125e018c22388f7108203c44b089c9127201ec30285e111ee414c0618653179e15c40b440c391ee05c4489819d1a7e030c644890883b712145a841d585a223220e6c48b0865071e2418c788357059c8a741a980d629a20cfc7f100f5062e0ac8fa70c22183c5df80190b9e1a441628ef7094e295405780a302e6012c1f186031b5e2b2a0c0c3df180e3c4a0bec34f08cd05ee2ea843e82e305ec0b8817d125e064442081971226067c4b08181006a328c49c88011b2224220c0c0f111ed05f60c8817d00c606044af817b1082116401a818b06aa3a7c287800e831706044af817d00c6210422c817b006a21da0bec18102fa257a0c0c17b219505f647b803518fe0d3c076894d15f625620bdc197122605ec497817d11ce060447b818b12be1944168884101e2067c4b089590352242414d904705ee0b7c36d41a9836e48e44a6419f8f662c1a0c5c1970bda064416a418191ee05ec497892502fa46140c5895f05a2210449291850301066e00580628317122c01a870b12c240343e090c10cb505f60bd892f093205f44af80350316178c070858107da24944b0848b216a1c2a0c5c17d12be00d40bd88f7129a257c4978959085636a20bec17b125e12640cb89130bc21944168884111ee2564078817d1f6e0604492878916ea24243f58960830303c424587a082fb181c24c80e10b02101c8488ff7076634ec484417b893205f4168817b02fa23dc20e8959129a13ac7db90bd0a6e19442f28499213246d407680f9191e433c3ab87930e921b9482382a912120a647fb8bad1bb62554926896082fb065c501417ba17a15544d4854f0f66003423390d5155505a62ef86870ede05a47aa895e82e3432c4af416f8c2213bc2f1858117fe03fc88a416d8c4a186c436415f8bb2057a0b5cb5b24d505a601a846c82ab15d47b941518c9609aa0a4cec712c1051658d8840827b408c642412f98020bdc576412d85aa34aa085c355001d04265ee904a820b192c8ea831d053a10fa005c5550015040e24b870881ff010c28940499d36362c74f8dd31cde00241ba804881ef203c3e587f50fb212144da40f595122aba077c5eb204d03966bb8e6503ee388a06ece831c7a07dc6c640d98afa19f206bc21523b90356389895113ca06fc52d40338e0600ca05ec807017708441fd40b586d6018a046c0350be501ae531806700d6235401a8a350156290c24186090bb217dc3b7808d0d0d01ae035808d811a3562035c0ab1486019c51a848300d602d42c080bb14d600d42f38de0817701ac2f1880c816b00d40338a350156290c24186091efe02d2055c0bb14c6181c05580eb006a019c51a8a250916235483140bb94c6181c05580eb006a019c51a8a25091602d6385865b0f8229aa055c067146a02ac46a8451168e21a2055c06b016a02aa05cc21106120bba05ac0e1080902ae01a85f70ede1d543638a0114c6181c248806b00ce28d4070808d12ea080c055838d0ade16c42df838905c61b5c52740ab94c6) (ReplayFast.packedGroup 6 0xd2401c907b01da03e41a88031009e008c024860d0a5a1ec468b909d245a2a64038807900b2025407a824d0616338457d8b4481eb2a6484e8bf5240a44b45f740599532427478080351e3e016490286851e7e1ad414d80f50769025654c909d03a501c6122823f0c4639ac34b404f803e01c47fa81470bad01260188007083a0d4483d80f9007202fc2f280230092348c7af82d50c3a408406f4049883a001c1a8907b01f2008c01880390692017c05f802b0bca046c222813506fa0d9c1bd837f22ce013c68b82d5157a27140ad86bd012a45dc024415b82ba08fa08dc039017e00ac2218896809f1844064804b13de013a01cc41d052e00c402f802b00723fb47fa8007069210742f2849d0fde345c08d905321be373c0ad84c1217d046e20e85e5007200c402f802b1fda3fd400387ef1a2e32f40d9849d19260d241d0811b059611141898311156e0d9c0cb83468237179401c800700561074018805f1fda3fd43f78d170366046c0c9836708863abc0588fe1061e09ca01cc007069200ac20e861d0c3618342e5860f0c3e3efc82483a10096371c188830f1646328402780c880630dac003c49d083a10ec02f80070b0647a2003c05f017e00ac20e85e5041e001c00d8039048a3b640a391ef09ea49447c182cb23a60b52003c20f00623efc02f802b083a111425083e5147e0d8415e860d0c1e0e9452a8007048209a4879818319f10af64048fec841f3efc02f841d0bca0464020803101920d8450980228193183c790914080bf0af41a7835b01c2183c3068581005610741d0804b00be032415b82b506da11141d290f30b3631348d7820f0392498a064cef101bd017e6d282c301be032402f40bf817e0d541a782c10c36183c7b090bb07420b0e7b6804a858302fc15ec581005610747f68af10a123efc0be40bf9eaa00ac20e85e5093a02fc08a91db03aa0b44163861b1ebe313a05fc49d017e186c30785fb054202247908bca85430df433d40bf893a31f420e91b51eaa179460d8eff12e6345c4b791e9017e188c106c37d0bf5074e5278aa3208e0a6c3708f3f0d6239d205fc49d0bca107463e8c1b236a3d5477f89731a2e44f45848240805700ac016c49d236900ae14f802d017e1fbc2c085cf00561c9c73140bf8b9e00ac4bd402d8056173c7cb85cf00561c9c05f8c1f1eaa3cbc14e802d0ac23e7419a833b0419032e31581d31f7d00b679780a9014e029414e841d005a111415e82b306fa0832016c4cf005a42ca05fc5cf005631fc24a86f1032e0a842e7841d0bca02fc77f402b8c46032c32a802a8197188c4ec859b0682307a018c0310196017a15dc3251c3d0aae9378022854721ac4f0412d82320a84010812d1ad5067e7bf8a628157418c2dd80aa81ef0d2c582800508fa2ea441a87fb06d6067c3f9882b001e06ec32d85e901ed0836415807700ea01cc10687d51d290a4e2fb876f0eee1b7437684d7043b0874527424d806a0ffc831886908ae293a121d2891e5a0e6a0e7c2a7035102ae15380aa82f73304327860d0bc63abc2c0816104850016582860d0bc60d4c4ec81cf000a142444d817a800b0df4002416582ca021a0e7c2a3063a18342f1829306a636ec55c82f5160a0d3c523807b06962a640e785810392090400782011bde1dfc8078a690f0a2aca0e7c31d0bc60d4c1498ab915320d2c1d082a30c1a27646dd831305ea2c141a78a4700f6073c126800f24c62d9c13f82b51d6a2b2473c424d86260c742f1835305262ae454c82f5160a0d3c523807b069606ec1b5824d16ce09fc155424d869e01ec1a58035049a00d403d8a4f11661ef432d85e914610a8e18e860d0bc60a4c45d835315720c4c17a8b05054607ac14842ab8d0a3ad41c7894513250a8e13a834f148e01ec1a5800f21e237bc75a8aec85271424281800482f70d4c4ec860d0bc61444287850904aa175c0d3800105aa193c189817a851f45bc6f780e124910a26463853d118509ce2ce8272850b004c53c80e1215d09e61ae8363007a3e1a13bc37500c509ae032826581460dba12fc48b038615e415541218242263a12ec9a90b89094e857801284a3070c8cc424f9a0236d2126d21d02bd092e1258caf1afd092e6ec8d54824307b459b824b0242354a0f6c1ed1a8a07dc0f88dde84972cdc65742499222013211ad05d1b0908ce5a090fa84631b943b1422b81e21e82112c5bb0eb908763308aa2842f15d4303848507223b2c6948c48840b09ec02881ff083618e20f0c5b50119043608690da83bf070c15682710ea21b8a0dac16910d105c62ef8289136a186413a81bb0dd62dbc120416f8a9e05ba0b4c1c3009904062bc84890b2d03f622a844f170903364b5804c818712643784093806626d2026c04d01fa03344848171018646cc04980ed11ee0c7491690c9216a08042c3870112b103f60b880c32366024c07688f712be00d485a83fe809b030c4b0804d1cba18140b880cd121246cc492809301da23dc2ef87b3053a3cfc342877f0d1217043618eb90d9e07344978959249a40744aa404d82e203344848087018603344848959212216044b0860502e246cc04980ed11ee177c79f8b810d0a1dfc33e829912be1b0c75c8f35249a0ab40268954819b05c406191b3012603b447b860b053642d479f40c391ee030c484809301da411c36e86f9019a))))) (q (q (q (ReplayFast.packedGroup 6 0xe42c0814b0a9e2e7a0a5c4ef07ce320415a8000818f0a741788201202a0bd4917808f0ede00e43c88611018e01ec6c7910b174218dc68185a90b6226fc5c940c79e12442c5fa8d031745023e14e85e3011e3f444c0408f8b02031c0e5808f018e072c00781b920b2052c2de81e7245e054409f8b3f17363afc5bd41e78402031c0e5800f074206e4308859d2216079c7848b3f1736085c5bd41e79b1e4a54139414b8402031c0e5800f252a1d54308814a818f031c60681e718c2139c14e92950eaa18440a782f10402052e0a58f0900f60a042ef8f88850328745318155145509ce03d89850d0d031e60681e718c213c40dc85ed018e04b20f3cc0d0c22178c0f3800f039236ea0f3c1b90eaa416414e8c0d0c22178c2eb81e70bbe0a0459f8b9b0c0e09cc5bd842702a6001a140cc0d0c22178c3be8dba84e715d439541e78bc618442eb8415146e28745188a630efa13b47148a2b1d7e055409f8c44837316040dc81cb134506e6308829d016a13bc60685e31a8d052e59f8b9b02aa2dea0a1c0b509de303430885e3055636ea07acf3f0b821a2a05ac1c90371023624c83c880cf15dc556404f80721dbc01a85d90d0e1c2c3048bc4807300d404685e908da09cc001804f0a5a019c41689eb14c247145f3834f021605f46d2850f0071019e139804f0a5a000c01a846d13ea02d4139804f0a5a00d42368067238a2fc205ac273009e14b4001803508da0d541a7810b028606ec5e280f515ee268450d8485016903d6139804f0a5a000c01a85f708da11640f380f512f2052c0af40f584e6013c2968067016b02342d7803508da176407a80b483cf12147a38898816b03645b6404f806a11b40278be103ce00d42fb84530169079e0278273000600d42fb808d0bd211b44f58bd70092114c5f3834f164d013e1398003006a17dc04685e9009e0a0c0c7895703ce2c544e980f700922f220f3c04f04e6179414080350bee063c4ab860d083a237c0f387ef05b9079e20e85e50c1a079a140c08d0bd200d42fb8273009e0a0c0c7881b06d60a02141c04f04e6000c01a85f708a6018c07b83490961013e01a85f7009e03dc57c8f4704e5013e1398003009d09ce1398283006a17dc1b589b285070af404687c1011a17a401a82830bed09ce13982bd811a17a401a846d17ee00d42fb846d06d62e8422680628557072c1ac800e84e71f04046426993de295207acf35209e03d20afc15f0b5e16ec803425f88a62e1212cc50f1c6d08167be8aa28003154400041cd8f3a07a20c2c1c30af2097c2df85c109fe16ac0e641018c96369a002cf5515b22f14521864b127204044e581bf030a22c40028a23040904065e28a43030a22c40808bb50c9618340018b790dd2030c5d541858d262f12080cbc50202204c0c2847f001a01ea0c2ca43000a04045bc818517563b24458844f02d210c20c2c005030a15240264185978a290c0808b79000a111c27b82590c7e2d4c4e58b75030909662db86130ad507765028ad882032f1432591db1eaa2b645e28a43219a14dc00288b11272070c1028003139500165e280051786018c0808a4308d22ee45828bb51272204c68c8a9b1b5638640c2410182022c145da41019eaa2eac0808b7915b2192c0ee8a428203433429b8a431272070c56c84f70692000c5a5829101e62814659810083bb3bcc37482d1116100160ee8063000a290c40980351a3219b45d58bbd127222c407b8457116a2ed2002c005048b290c327860d03b2063c5da88b1127201244e88f2d13961c9c5bc40059536083c0178b4b175612244098a43037626d40028184841f204c58341dd8c1a091412c8a431536018c10781dd0c9a09cc1558bb504d2290a155c00f03760aaa139cb4b030a15f406189ca841f2a6c5218273030a003c0dd820f055719843728779011909ce5a58bab091226d40dd800f176a09a6448804c84b309141348a4315362b644098259006a000c5bc87e908922c1c5d542698696018a126c1bb02b50916134824d01c209a412682dd10260a74917922d04260844122426984d2096601a825884d309342f1857f0e66021a126c24d00c6013c00781bb063a0a744e58b4b15b215f407b81dd011a1dbc3658a051e760baa12cca43139647145da424d80c6093468c8035176a2eac5a587bf00062de2126cd1901ed04ce09982ca80bb01743738ca6848b0c840a783fa841f077407b41e181e217f20e9c02b1b65056e1a5800e826b113c03141238a7a45ca08dc0ed00b903f684087230e6a316207ac1e1054d037e1098a2c819306fc02640bf84f6013204ac5db225d01e6246913c80e303f4031405981e22e12027c5ed005101262f68035238a06a2018cdff1b0a048c74b402b995a091a00ec01f003a0aaa003c02324ce46fa001c41d005602fc0038f4700060d24018860f0742012c1b5860f0c1a3ddc0248445058e0f940c18259099d01260218f71019100c600385e500be10747f240039e8e179420e802b00be001c01880bf12fa000c2ae803986d21062018c007008610742f2803100be1e04003403186da2954003861f008618747a3805f06c200c435983c70b3624ec06f4031800e010c02f836114aa183c790860d006243cc20e85cb005641242228137019100c620e861d097a33e413182691fa5001e7a3805f017e00ac20e85e5000e) (q (ReplayFast.packedGroup 6 0x34e2b9853a8197009c14e8611245a037c2eb40b789e20d6c0b5402781a6032c01386290bc618842f08627026e038c1b580b681c71a0401340b7a2ee02da065c5e30bc2032c7a982870197009c1c285e11a6a178c065917681a7009c2f185e523c102ce46980f11741009e02680d30166178c2f08027034a307407191c9187506962f185e103fa07c48e48cd8804f009c2f180b301a6178466280e3239233fa069c0b3004e178c2f0855922ee30ec67f8cd903e20132059c0270bc6178431380b30ab245dc6918c3b19fe06940698cbf048207dc47340d3804e178c31381a701a506962f1822101e6009c67f8cbf044633aa08bc1a9009a21ac08b40b383e602cc2958c3b009a07dc0d28cbe83e702cc013852b19fd02ce0d280270166309465881fb009902ce059804d03f230640d2c043233d02de05b826681c7009c0fa81f31849034e10580f2816707f402640278166172401380d320bd032e0658d3481a70cd40594027804e14ac059833b004e178c2f08ff31a19032e2f185e11fe502ce2e485e11e46098c1308abc804f178c2f085590bc617848bb80d31a1a0cc401386210196387c05940cb81a6009c0718d0d0662089c3108eaf019602ca071c5e30bc2164a069c2270c42117c12785e10bc645dc01380b38bc2167435b8d3c804f179405585e3006a167469e802716e232fc05980c500721dbc3a090cf14c6070c86a40c597d216245f840b38bc62f9401a8b71197e00e43b78741219e038a013c5e5015600d42ce8d3d2216089c0138bf30bc62f9404bc035043600e2013c03519d6179405585e3004e16242b28bf114d600e43b7874102460132013c5e9006a33ac60485e314c62fa401c876f0e2a0e9c04b80b3004e2d946098bbd1cc20d9c03140b3806a298c8e28ceb23ba098466c81a506062ab2013c0b1004e031462d40978b92458482982da804f095c05892450166034c61d874b1a5e009c65f8ea1079e025a16dc5e317d22ef424185e50156298c2f1804f19222ab4620804c844f18a42f185c90bc2179403a8077014e02a44158d3316b630246758d250b423af469e8567104e20c44028a630fb6204440e85e90536089a16cc44b01f90b5617b87428583126416040fd894603f202ec0ed00b90b3e14e89ce850734441418602858b18444a080868583184489e42938c2e048c0e1902a85070b444d442798e0a293a113c417044d06e61488e2a82bf0c7455e41338d0e184c30381b914c502ae01c876f050601ec00b85d904f20b0407080ab011e1ee47c440ab858209e4070800f037600e43b786dd006a0a0c03d8133256e08740758449015504ce160827901c2003c0dd80390ede1b7401a828300f6057c18e82c104f2038400781c905260a0c916829d028621e483f81e902650b0613c8283002e0b0495b82c5213a0a0c03d80390ede17648608686858b005c1418279058248b4109907f256e48bc0a7829d06422ea401c876f0e2a01ec2ec83fb05ba0b1486082cf05aa45945cc42d58e2a1d048d0918b17790b3e5c28e611755097e226825e858b005c141827905822ea4916907f053a0c84917814f04260fec95b80390ede01ec2f685d922f62c4c162868721ce42045da42c5971642045d942c18bda0b0416781a9006a2e345718aa9058a2f32167c2c1006a17b444782c3035231942b98b9917b22ab4162c4490fd10b0e01c876f00f64a0a160c0390ede00d403d85d9213a0eb44cf868684f30a0c043888f0506176403d80390ede1a1c14180390ede0a0414987150b2a09e215eca070099019e033898685270a0c149808700721dbc03d85ed057a06a4121c0390ede1c5401a824320c616e43dc842f0f310af603d84cd05021aac25b42938506066400b85ed05260af40a18420857b0a0c03d80390ede1c5414992b7057a00d41559062857b18242dc8607252a4a0421788ae855717b40d48c551e5a2faa149c283002e01ec15582bd0c260a4a15ec0390ede17645fc42ab85560a0c01c876f0dba00d403d80e1001e06ec07580aa85570a0c01c876f0dba00d403d82ab01c2003c0dd815f81d6057a155ca990506005c03d829380721dbc01a85ed0bb21a1c0d4909d18d231540f087e915210a0e24c800d093206447d9427395324a920afc5d90d0e057c4fd40eb81d619846a042278906170a10cc003010d07661869271044d05fe304856282f703cc12440179daa05fc00b864f062605ec14e8219028613f20bdc64f002e05fc0ec800f0392087c7f084a10626017c70f817b031e1fec13941d983b2005a0bfc0171f8605fc3548a99062642cc76a80f70afe0d5414182cd134d0a0e03d80350bda2754831824303510a060128449251109e69259085251105fe76a8fc3002e003c354860d1e4e29e47f0818f094205fc90e8273093a0eec2384273802e003c0dd803500f60a4c03d84cd136a12da122c41309ad032e32283e90c85005e0cb818f048a09cc13c801f002e032c7d9427984e63f840c390b303261cec1228e251fa6466c0174273848a00e43bb86ed0ede1b747f084a1031e021c139807b0332135a122c0390eee1bb43b786dd1fc212847e180030962021c139834905ba114c26b8481048909ce470821c842f46ec13c41cf8532073a0f3c07b16fd06e601a815e829718243d240c7811e031c308829d15e20bc480a922f0ede) (ReplayFast.packedGroup 6 0xcec116906b188e2b3a10dc13d231202ac01c876f0bb21ca43438a35112223f401a80390ede02ac3948929170a065c567813d231228d44488d91126504f60a382310636086c0248611027a018c01c87790dde1dbc01a858309ee127c122844d159e46ec6534245815617b427b85d9048a0c341554245991a1c643434231828e02ac18d821b0c2204f403180390ede1c543a08035009208c412f822d000a39845c290cf048a128c5ce431b8092000c03580350c2e214c0dd847f0436184409e806300721de4377876f0e2a1b743a080490b0613e42df82a901da0c6c64580051cc20d1a18dcf8b0091086e04b806b043600d430b885300721dbc36386dd0092046c192421b80d600e43b786c70dba00d4024821b02360c945c7421b80723cf43b741478006012209ec13d069202ac03580390ede1b1c36e8741006a01242c185ed093e022408d821b02c6063c0a381bb20960c340c58eee828f063c24f808902c6160c1868a5f028d086e03580390ede03b40b49042827b0d2403580390ef21bbc3b787150092160c24f8fb30686184409e80ed208606ec4b78f8b0422086c80a831b1a020d1c3cb839f038e001210dc14f12b904f614e86110692127c7d9808900721de4377876f20b2160c0b18c8b027e053400280bb019e086c1a3813d033a30ac1fe88c4817705340a780890b063f4c01580ba868701241a4806b00721dbc36386dd023600d443883430bce339c1a2904301e22a3a1a3c27504360cbc567434580721dbc01a804900d61b1c36e811b0686179c6738324868701ac01c876f0d8e1b74024811b10e20d240558035152a03c46d08ce715610c960e18906847b052c0024049809200e43b78741006a21ac82589ec82df11d40024151885202ac22d8483009d03fe189910080bb26d40dd805c81d3161418440c78bbe1dfa021c0890b0600ac1238043215e2c72047cc0d06ad01e602b80031719015e1a1805f00ae01e45ca84ed011e2e7c01a8039015617a43ba910b0d721472047c05f00f22e54606855502a226145d080e1064a08f203ccc0d053a184457880b502860d2c5cf8fcf0d9203a406340578686017c2c08611130a0d140b780ff172a015c5cf80390ede03840474057866a015c03c8ba1047b2cf411e800481ff1604606861102862e7c02b80fe82df0d0c02f83450c0e30341a3816f170a018c5ca833f02a22e8488585eb069a229422a8399000a03840a980c6869b0a741688a44868f2e1403d8611173e00d401c8143015626cc831876d1742442c32b8d8f1d72258c6318004868b017c606829d1eaa2e7c01c8143002e1dbc3b68b950abe2e843aa8eb9249a29446c7433f8b020a7419f434397d2017c5cc433f8392084c9318cbd03c50cf60c3861104620bac0b280ba8463160c24b823086773a1400243378a4a069219ad0cd0e5e118424c8802866702c466f9124866318ac123432591e234e207fc58109de153c5ff80ff0bdd0c8e002860f050d046e33090470376046a18bd06b000902368068004804f009c0464313804e3cca0b6c02702d9060601381808623009c5d24255804e0952187c027179d0c360138e008617009c7874309804e2032181c0270a950c060138c3e85e7009c6dd42e5804e1e9a171c02707910b7e013925085bb009c29042db804e285216bc02722b90a1e0138e0482c3009c0b04283804e2602139c0271571099e013874e84c7009c8e04257804e3fda127c027211d08c60138fea844f009c7af421b804e24da107c0271e3107ee0138ee283bb009c31641a5804e175a06fd2890d0d014601380430ed500160028f550349001656c8a43034a0014764805101be3d1c03d8da91779037e93b81a4800b014406f8005038a15ec31c86670df5001606f822103ba134400281c51a2a021c48041dd80a22eac0d280df04420ca485e853703ba164491341e7885203c40f340df81be01445d588b11396000c002860516f215142b98bbc81c7115403140df9396001430288b100a2037c0138063034a194424c90bd000614dc5bc844f04ba18b470280e30ae207ec5a940df80a206940028469041e42f429b800301bd083e0448583162e100446041fba09a249a0fcca1f0099066e17b8170800b00140d2405180a2272c0cd8bb5034a3c241078fa30ca242ec2ce86310505066e5da81a5033601444e580e116962e9c02881a5139603841b8840917562d2c1f880050c0a177c44088b105a2000c5bc84471d2d014602881f9178a088419481dd009a06fc0de8087153501460fc8bc5044206941948ec9176a22c47d181dd0522013403181bf00a206f454d82c11352357c28690bc83f30694317800483ef06fc13d85df16223ad20fac08714fd06965de81f51786069407080390ede17643038b4b0aea1a1c00183b283eb2f0c01c876f0e8200d45de90cf176906965e181a500722b643bc86ef03ba0cba0d2cbc3034a00d400b8bc50bce339c5de41a5976a07d45e18017178a176401a846d0ede1b740fb82d7148623740dd802f0216069403d827283ef2ed40fa881f153507d65e180e1001e06ec5218017178a00d446e8a9b1026072c0e48307176d02562bc86050ea608c404a405d80ba218a0f9c7210d4d069601384970afe272c02683c9140e2a6a081c027020505ae0f0873481c7070c21840df8c0a2d2c5dc875d16f1))) (q (ReplayFast.packedGroup 6 0x9c00082cd005e0662000c017005e00e43b78097006a097c5a780630002006401084930b1600fc07081eb001d00fe03d85d905021a1a010c097005e00d412f80630002032c00b8b4f00721dbc36e807b0bb200841ac800f0376072c01f4021812e00bc00b8035169e097c03180010196008412f806300721dbc36e807b0bb2056c0dd81c9007f087422480de804300d404b802f04be018c0008019002e009c0e68f0d1072133c01081150331008642482c68033008400c8a3a806b005c01780270652025c01a804f000a019c065805f049a00fa023c0390ede1b7403d80468197009c0178097010e0a7419f8a6d1fdd019e01780970002017c0a1808680bf001401c876f0e2a009c194802f012e005c01a806b007e06ec00780e1027900fe03580390ede1b7410e8661156a00fc548404f804e005c01780390ede1b7403d8097006a0134116804f09de0004141805f001e10240dd806b01d61aac10282591d35017e249802f002e162c4a98096809f08b403d804f152e00e43b68eb90ede1b7403d85d900d603643438243103212b439291b6809f08b454b80390ede1b74023c5d901c2003c0dd80eb0d0d00fe22480390eda3ae43b790590e2a3dec887896308ca2522013c017005e025c01f80270b0217b432b80390ede1b7482785d9080e0384002800f0376011c036814b0439011e2f68657080e2f041614027807e00e43b786dd005e025c00b802701c2003c0dd80ea804f17b432b80390eda3ae4013814300f20a74023857505ca101c4758b6d16ae4804002404797fa101c0028047051900fe2f6802f009a013c02f81a9131600fc0438066807f00e43bc86ef006a2d2401f85ad0aca27b202fc5ed0352025c01a804f005e1c2c02f800f00f606ec46e809f03e9017e017807b06aa025a027c02f00721dbc36e8017012e01342ec881900be013c343835500f5017e40c80390ede176400781bb0266003c0dd8a2902222b02024c0a30c2209a2017c097005e0d2c017809706b2018c017809706aa005c0658049092e15fc02680390ede1b7438a8109000a39844e08a3900be281c1718a94821334cc608810880bf00e43b78715000a39840d889c0809f16ec30389f12482435a024c02f01c2025a017c097009e01240658017009e025c00781bb0bda00bc02f81a9022300e43b787790dde1b743308aef20de2ad2017c017012e032c02780390ede1b7400781bb12f21984017898880bf17b40d480390ede1b740278097001e013492082990caa0a0c283830e809f025c08880cb002e017c18f8b6d0196005c8d3804e8223005c0658039209e20cc00285d91d0a2db2084c9d918c20a0a06cc9ed140e2ab2065c0970bda032c00780d90b02065c0e481cb20aa042403181110c22050c1798023239e04b2088c097001e06ec01a806b11ba11b43b786dd0bce18140758a870222196c548809f1335042606c80970196003c2f6836b0b02065c82a81eb032204b206cc0d90197025c1a5809701c201ac065800506aa15fc24c803508da01340a3810905c6073c0a881b183622b3a0a8c03508da1de437781510c72262a0e7c00501c20d542f389bd0bea064442a413d80c601340df813c828f018c01a846d0ede1c5436e804d140e04f673089bc8213019c0a88a9081b3025c035803508da413c02685d9001e48740dd88dd01b200140848e8513590426002921d006a11b482785e70c0a176432d8e850362266c40f8ac681b301ac01a8097001e06ec46e846d209e18142ec809f005e2a1c89d80d9130d032e065834b012d032e246809701960d6408485031a6609ca084c0970afe36047c940cb884617b404b81bb0c1e00d4236876f0dba3e4c0e78af0813f025c02f89950215025e01a8027013e032c236876f20b2065c04b8109230208b409f8005179a252403c4109812e027c0658035004e01ac554846d0ede1b1c36e88dd02362f7204bc04d013e032c0cb803508da1dbc36e8027010e025c52b8a0713c1032e00b802717e102ae7cf8004813f17b40148017013e02ac002858300721dbc36386dd004e17b452b811b012e098c03c8657085205442418191055502ae01c87790dde1dbc36386dd004e295c571811b20de025a04fc017004e2fc404f909d006a009c5af8d910e16025c2458078813f009c5714097804e2aa200bc0ab012e17b400b80030051025e04b80ab002e17b4065809f0215032e14e831d17520bb40a790b70196280c31d409f837602ac01c876f0dba14b410e40978156000c00b85ed005200e482780ab0bb2025c007921d132a08f204bc355015500be2498153005d012607084be805f0eec3b94027828e086c01c876f0e8204f427b909d006a02ac04b802709f200bc09e84f7213a00e43bc86ef0b6e13ac5428b69158a2e0483782f8805f00e43b78741006a421c2d885b7013d009e10d80350462025c01c876f0e8200d409e8049005e06ec013904b046e32f45424027827a02ac01a80390ede1d0410d809720b206ec8258a8516d2460409f802716aa25241168004812f182c10d8109012e179c04f813d158e00e43bc86ef1465027e01c876f074e027a04bc13d015600d410d809716d208c6245840e821304f427b909d021200e43b7819714c601ec355410980721dbc3a08035027a042210dc13d167a04f48c480390ef21bbc82785d90436) (q (ReplayFast.packedGroup 6 0x184418180388163120c89940a9800e02a42c28052815302a408880a5000202a402786050af6071412f8483025a479c63f40a9809e121400080a5038213ac302857b0ea5019e311800700cd02960038046813b07dc026405382a6014a047c611135e01de181808680a70044308826300a601dc04e80a5014e02a44d782ab0606317a029c0450c22098c0ee805309be0012029c04500a6001c2ea82f121fa0854626405384c60a0c0584045800e021a01fc2e3013d00e600380288023001c1848086800f001c0008011009e48bc916813f02a6080402280390c4a12748b584a100a500e600380010022013c917813f02a648b41008045007218440ee803f0b0e44d4250800300a500e60228011245e054c09f831d000e000402784eb0c4600e48b540538ae6014a022c011245a084c1088201245e053c14e8321181a0c740038583011e0fec6688045042d022e1718c9a80a7014c116812c808b00441849271000e0004027820700f6011417d8648808b033c0e8403f802219340038001009e15cc27585db02a604244df40398c8612842c3831e8023013c00380010116004401c8197007e054c0a6813f135e176c18c8003008a042c641809e808b065c2c180891fa63bf422f80448023000c14e82eb0402084400380010072065c0458153029602e4027814d027e26bc2ed88a30022120c04f401189d6176c643838d021604a400840b9882e027a045d0150006022c01c84990c22001c00080b90b0602240fd816303223ec4076895d071a07d4100804f185e1d5c38b8154817300e40cb819103d6001c17a808b00020a741788201009e13ac05c87570eb61c5c37780fd02ab071c04f40fd835203c429c40b982aa042a045c0390932022c058c2590009022e01c8197135e02c40ca808a8163126417782ed0422175462682830009022e01c8283011603f201cc0b90072160c17286570682166c05840398172098c0a981cf0172098c0a9865704ae00e417685d501f70a3c4b48004807302e4131815301fa084c11c816302ee00e4155828f046e09a407d403992d20e8c01c80fb831a03ec78640fd82a61e2a05cc0070002013c27580b90362042407e85db02160e4414e91f505e102e607e82e50cae04f405c40fd81d6001c00080fd030e037c30284810bb648420c3c0fd027e037c0c3804e81fb000c14e814f00e6037c08582e50cae0c1c19e809f09020b8c07e4187872231ac6188003170902e624f808905ca160c0b18341031e0ce401582ed054a0d5c4ae40b1830e054c05c819303a202c414682aa82bf128c0754007800e072c0d485df009e181c070805f03b2042c24286190dde057c09980030666083e319832c82bf057c06f41d98352160408584850722177c3038e850d121dfc79a86d50d5e15a476585bd0b7e080475f82a7027e06ec17782fd0475001e0af81cb0c22098c00386f109be195a0e5c15f032e072c0a98263039f001c05c819304fe0a0462f41cb997a4604070804f00be042c100813f0459059604c804c82bf16040af820f04c60594781415f8b020c240d480e100be0ba40b281d902be0a748b5922d226a0c8410081cb039e1fb42cc41cb8b0e04242ef89b1009d072618d8e9282bf1604184815f20fe47720afc1cb03920ba40b281d90c22057c27782f282bf07240f4829d02bd07662c0809d014e166c781829482cb160418481a90bbe013c07084a103b2059460f8333028d05960b284a10352177c02783290667338c04f41658b020c24308897b06b618f40b289728653038408542e982a648ba003c26302a60aac01c807705d2001a155c15304c60aaa192c48b026a10d218fc45d021508a66e88e7b045238da18dce9908c6384212fc5db0da100be017825f08750c3e29b90bd22ed0c36031804c82131204242810882df09640b740638a86018a17cc54900c50b9e1bc806285c7111c03142d388b6133a166c45b07410b0e22d8f68800b11dc00242ab88f20012147c47b00090a361cf8004850712d400242818982001213fc4c5000909ce259800482a7054c0024269884e0012131c4930009097e247800484b3108c002424d8c1e0012122c49f0fd502ee03980ba816b02d419f424380ea0cca119c335046508f619a85348093183402441d585a6075211bcd31099d08c62418a20845b1214235421d930606fc48241a18342002210dca4f154623844da4219898600120fac2a50a0900060008bee83d70004468412f800204ba0e9c0010fa5073e0008bf4839b000436241b78002457a0d8c001221106660008b6682b7000413f41518002202a0a5c00122dd051e00087fc828700043e7413d800220d2099c00115d904b60008b3e82230004513410b80022daa084c00116b103ae0008bde81bf000460040d980022aca065c0010fbd027e0008b9e812f00046f7406b81e23ce2033c001036e48e45f7405f80020a3a027c00117f5011e00089f2807f0b9c8a34039913e001201ac0c517c900be20f8004804f184414e81a4803338b454840179eea19640e9400f93ce09ec57340018002027c00280970002042c0dd802f001e0d5401c876f0dba087482785d901d6052a007c001005e0862000c06b012e005c017807b004e00041668019001e090c0078a97008d0086438866110d1003e043829d197a46045ad80e10426053c28f800e8033) (ReplayFast.packedGroup 6 0xb8c00189bc802f005c07940138006000400685ff1b0a14ac004865d1d3a491c28a801300b60d8c71b8235007a404c6e88fab0cde343a006c0011d2e01a46848003199a01ac6c282e71d360dbc02d80ad07ca3bcc312816f039201b4212811301ce0032036c001008e3bcc86582c302b202f4043406b84ca416a034c001008e01a41b780a3015a432c0ce4069800217fc923804d135214ac004823500cf000c8dd4031878a0582009c01300ce05946c24013808e00040338d85023a00c40ba8003219617fc08c818d178e2c2474b8553184639ec0928dd11bda100c00981e9034238da018c03100cf342408e8057008e00044d48137002a2f1c87d813115a205dc30085531085017602381490371007602380f301aa0524148801d00b9017e02380f301aa05241488cb280bb011c07980d502920a447184059936a2a4202bd0cb000100fe25084a304c600fa029c30d14b9014602c8a4e808f3d54000403382a60bb2017c0f103c201a2008c26712b900361858f6a800f21a40198b7e8003000c003801101b2182c017807b000e027c2ee805f0c321b943758001023606a2000c02f001a000406c807b00be06a40e689b4801b017c04f85dd000e0364017807b01c2182c00681a8805f065c0174007809a001c0178221013e042c245805f0352029406c806b031e07aa003c1a9013e042c24585dd00be001c06f86050c321b940178047140e207c06c404f8c0a0b52017c05f013e04cc02780df000e00bc0d4801101b20174028401180ce0042028c04f01be06a404f802f00be26d40d480c9008d013e0d481330c5e027c02f804f01b204bc028810b065607e402340518c0a177424582d4809f18140528011053a019c085848b013900be03d84830119008e0c182d2801b19f479a82bd008d001e00680070c16025c0d48023005e027c2a281eb04320964638402f8046003426881a9000e074c04b860b05363cfc076802e8047003426881a9000e074c04b860b05363f24001809f0116008c0b480008047003426880f6801b04f4075804f00460032027ced501d500e6001807a800f001c01c80d8800f001c06c40458416069c61940398352000c04f8011010e18ac0208483007206440f5404184b209cc01fc153000900e602f822a805b38e413b8d60803b38bc13b8d5e800700e4016801d0a9e3474016801d00720d3c4db854f057e000c7aa829106b6143c6668a3d070e11c200ec039005a3d54001841d217a31dc2fd86230c36189485291b5003a2bc40be402d805a107414b80f900720d5401c8003083a00fc0368026807f000c01c803f033203b402284710286032c0208f38808b09340ae8f17059a40da020c151028d00fe1a78039893a000c01c8f5500a600fc02087c90f761f8c022852d104a26bc3d687ab169a1f5a022cf5524dd010601f8c7d007201047aa80ed000610740228537009e42f48668809035a13d40438291157e167401a81b31c6a393403981ef11e9011601f8a57007e31f401c8f5501da000c022808700a20a4455f807301e638ca028cc7d0072014c0018045010e00fc7aa80ed00a203cc4db80730a350146022841d0006014463e80390082021c01f8f5501da0a4455f80731c5617e416d81dd1012015a039cabf0be23ac410e404598fa00e402285cb101242f4001894100af156c1a48584808b000c01c80f32196334c296803f18fa01047aa80ed083a009c02282db0a3617c406a80571a7e235a02bc1bf120a080c04282f70be22afc117404597da277c5538ae10122252a01fc41d007231f4020803f09ce013c275804514c5014e0ea8052809f14dc41585fb0c360b6a022c03f0b7e31f4076800305521b8435884eb1f52211c280403f800603cc01f8c7d00723d5420e8291008a014c02780570b96202427a822700e632742ad824880e700fc001804f010e27fc21b834900e621ac3a94073949e122451240578072107402b885f034a186c10640578072014c4348a4f18fa107464e80e30b8a069414f83570cf5014e8ed8c7706fa05b2027cc7d01da01340e1827123c60be429e836b17e5011614880ed10561f34138884b008900fe01c90bd0542000c01c865101e631f476480f9217a26dc29b852d21ee01047aa80ed083a0d24180871d052200fc0398075014e1edc0278ebd0089013e3da87c70f8a1fdc3e8404584e222dc3d4403f869227641278181147900e663e80ed0006013c00081a9022e478a014c4f700ad008e01180290aea013a011c2630c1211fc24e8a470efe1c7c0118029013e076c0274029893e042a011c49904c6008c0af80de8047127c04b84a1004600a424e8263007e326c04f4029893203aa011c499004603dc000402388fe098c30486250c8a0bd4315801109ee04cc01481a902e20362008c05f008a027c2ee80530906182414e801105da0bd400391810266056c75a4011829e053409f8045013e17740298609000e004404780390c2201dc18a881f0cae017c058838d06b2008c06b81591df901de09f804f00a6011404f84170bba228c08540458352011406480a480db174c05b4045814a011403681b6808b001c3088077008902a630485df0c32191c0bf404580a601b40228485021501b61aa8038808b01b4008865700a6182463f80ed16fe06a201cc0450072019c05480df000e00e403380e88073)))) (q (q (ReplayFast.packedGroup 6 0x4a401681bb149a026c02d853700ae0024302805d179a2e3422588c280bb01ec022d0f90b2e13a452e402d803e04a400b804d12d642bc52680b10c46008c09e8057000600fc016915121fe112c8c48b8c807f3d7408a825b13b100b6044802b0106033a011c01f0252005c051401f80b6008c02d8003002e00fc06640178026015c0ad89ab17623e6a004c00906fa016a004c013009a007c535800902962fc40e180671c710026004800d82ae0dba004c0130012016c05d80b101ce000c311814b009a00b400b80728013016c022800d0012029c1c2805702e23d74801811a808b0024057836e801b002469180af01620dbc31180b7008a0172004c01300120284605805700b601840a48e831cfa38ac06a80b717c2000c171910a8013016c004838b009a00346ba801f8026000c02b802c801b143c2ad4009809a29343bd800901ca0e04006801300ae2f84269801f1cfd039648681948013004c004804d03e2015c0728edf001903965f084d31b12007e221801e80bb004c07980d500b902d65b28b6d0b122d82050cd23181630cc058409b8176016a039ca4d020e469200bce7d1eea005c71c824710d60582030c0130b3900b65f082e31741007e16382c9053a04c200dc0a1003613c400f89d9005a02140ba86230c36039c64f81a5088201cc165402d8036007c4ec80a100c213c405e836f020228fc66680af015a055c072809b032e40140d7802d01ee033a04dc10106de28fc07280b50135065e165804b0882069205ac0b5010d0396073849909c9037617188a4805b167402b800d016201340168c3301ba4694072910b032a088c17189d6832b003413b8d7883231834035418fa256086a051c0f30199028605181910142063c2d1419392b62f820c8c19101460dbc05e8003200106460518dfd06dd063e0238013021201ac132418d931e01320c3c2b1066d044615882de80d7149c08880f906da0abc188401187ee140c008404984c201ac0f44047808e0122000c2430001060e19a8000801f011c007417f858200020bec2c500010406080800082eb31dc000409b808e026a0b8c047178d05b60238a0a82d3011c119800082cf19ac0004149808e05220a2c04702890416082800082cb0004023823c82c3011c55f415f808e2d8a0aec04715bd056e0238b0882b3011c1044157808e117a0aacb750001054602385a4829f011c598414d808e2c6a0a5d2470001051e0238ad08287210c000413d808e415209cc0471dc104ce0238c528263011c487412f90520002096cf09000104a66e48000824f011c9374125808e3b9208fd1050001046e6f8800082333d6c0004117960a0002089c04724f9044690d8000821f2c5c000410ba29a0002084d0cd000103f638e800081f3432400040f785a20002075c5f9000103a6325800081cf194400040df808e2b3a06dc047158d0366023832681af011c57140cf808e0672065c04710e90326023887a8187011c57440bd8a9e000205dc553000102e60238290816f155400040b19de60002052c0471089027e0238adc813b011c577408f808e29c2046d043244d02162fd800080d704e4201403f8a1e46ea011c001180a028c439854f00064782005c00b000100160028b85004600fc03580798ae62e62035c06b000a2e14011803f8002011c00682d1171a01344528fa3013200fc5988291137a35f40df83691c5d00fe0008651007e030a035c001000a2e140068023009a070c16888a509ee01ac04c89a92376358a035c0010c0a01ac2cb8469172a36ac091829315221cfc14c8eb90d5e49345cc406b91da000201fc9a90b1d00160238acf004600fc17a8005065900fe023803f09a201ec0118acf0bbe068c26d915305ee1cf4377832f009a011c5988a91173215cc03c403f801a008c00082d1114a011c56780e3000a28cc197804d008e09d45988a91202a02ec14e82eb173204fc0a98d8f167a080456d4005808e134403d8acf0dfe1bb477c84d904b2098c250803f000a04fc2e38a90804728d4000800d05a221a4011806b08963a9c023806b0046134403d8a0900020034168886908960bdc26d873520b2280414e82ed027e25240a94023801a0adc000804700d61344317800d011a0b44011815316c5008e000804700d61344042800d05a221a40c68022811b011c042806b09a2023443480910046098c12c89cd0009008e268862f0946008c0474091808e0632047c0471bea382408f91191b29023600082d100190216000800d010a0034046806b012e0adc0768e07146a08c40ab80911c2d0236035808d011e025e2258a34811f011c076806b09a201ec04784a304621354567873d0dde28cc4fc8157202902460b380db03e606aa047c08d02ae03b403584d100f63a9c70b84db0e6e1a7409380db03561a9c7dd810e811b0004006808585a221a203bc6a109b501d67538e871cbe37cc6c98e070cc60bfa039c04714dd01ae52780010ca201ac3358fa314ae0c3c0008a5d0ca2126427284a114c646dc0eb879080d728d4000800d05a201aa036d0bd000101ae4348135135205946c94069808e282202dc5ff00010036006805b06fa3a6a02dc98d000100f602381e280271cc4000400d8002011c00692471de6188c0098f75002e2ebc0008047001a491c0098ef30c46005c71b8f7521963a5c14888e10452) (q (ReplayFast.packedGroup 6 0x410402383310de203f2006c00d0a2a161c01b8a3f028100de00181350a2a407a006c00d0b12002402682f5003a14dc28a862f0c0a030c8228037016e00d408689ed00b3000c5cc875d050e02d201bc003007a232c04c8a6301860bd45cc80f1006e27b456b8f1c806f04d400e851501fa1bc423f802e801b1624004804d05ea298c01e862f0536030c46591fb13da0cac5b2800d018a02dc0018b99091604d43ca400d8af236aa004c037009a016403180030b12145401e8b990b3e232c0788099001206ec1b482ad1aa21b8c14286cf064a2d92004c04d119602645cc80f100c61454135800d1ace35440df8009133227b2006c26b001a244202cc00b006d006625084a304b227dc00c84448093112c0b59032806f000c02680370b1214543178035173200f42cf806d1196070c0788ac32086112c37c8735041e40ca01bc04d007e00dc28a811d04d6000c06f8037026a02640318d98807f00f4064403780d2000c036809f007a032406f844b01e2002c06b853d038638fc018c2531bed008e005813480130124004401d81d6002200cc2b70011001e001800700320072003c009003a02ec09d80bd0006001c2e685cf030200dc81b40078012007405d80f70006004407580bd050e00c457e849f00460db401f8fb10ae2016400382e5053a0c440974007801205cc00e80bd0cbe017407b80bb02760b0c0b7844304e6001c03d81452452032201fc009093e007407583bd03b9008e001801d0046034403f402387b20184004802319f6002400e80bb0276163406883d9060a03ac1e081dc8047007405e803f01e6002400e80bb19f614ac09d806700460022033c13503190186004801d017604ec0758287049a301c13e405f81be00fc914405d8002181402f405b94aa0a1a02cc0c102c5015e0708253027100761b580090006021407380f702b60074311815d00ae01642d9811e80b30024001808501ce03dc0ae801d02b60d7402bc0e100850076001801c808b04fc1cb8152807f037c016c0bf1379001600288a8804f037c4de80bf065d0076004808501ce03dc1b5815d002e049c30d86230212009c15881e50a62044412a8259003a021c304865f00f6063c2518fa91f7201c406e40278012021407380f7002e009c04881710212168c0428623021236b46df82cb02fa04ca013c0090172021430d82b905661104578817a803702646a78d49026a053a003c01b0baa001c29582ca800f002400380bd01e602e415a80268037001c00480b9017a03cc00d8187004f04840264007801203ac0038287003717148288518800f001c63f8019817602f41ae4007801202ec05e80f702b605740218003001202ec07b815d02b614ac2918007004e10f412c804d00e2000404c806b0cc6365c02884a30325001e004807100f603dc0ae815b0002057c03a896d032609e4170820501320bdc01780de80030024074800102ce06440844001801203dc02d81690212000402e800901ee001c434802d10e200040dd86610306000c02680570212055400c80b70812387433180dd030622f200cc0090306000c03d80f7000e21a42ef8060800300240c1800300f603dc0038869005a21c42ef801902aa000408b80610cc206d44614001803203a407e8581007e468c12080810d82000200cc10901d2006405b8da6803300240c1800300f600b407b800710e221a48728092800f000c00480f702ca03440c1815b02d2015c0038a4f009a006404b818300f6042429b898f186a198c0dd8279022e0f740228a568033002402680f702ca03440c1815b02d2015c08480e90c1a0a1c00c898f01e629e405b850d0036020a00cc009000e01340c18a4f01ee216c22589bd022e28bc06f87591461001e026800901ee05a40c1815b00ce055403d802d00ae03a4003805101e2037c02c898f198e06ec00c405981e2060c03d80e3022e2e340e1918900b1001e00480f702d2060c0ad806702aa01ec0038057021214dc0f681bb00d6045c039809b171a462401d8b94813700b40c1844b154645444da40739a9e37ac0f88de880d702640388d4e80cf001c02b810900ce03c402681ed00bb03cc05b805c80cf00240c1807b000e015c0848537170a037c026814f00ce0cbc15b86f90dfe042c37684a109ae038c4de81170b222e32033c14f04950186004802d01ee21c430590ff1e0d00b602b81090c1a0a7418e8105023203e42e882dd215648b2003c009000603dc02e811704a603a40b3840300ae183427a8313020a2bfc10f800700b608fa003c00901ee015c02e811701d2059c001840309ea04140c1807b01da3ea40168799000d00b6004860d00ba045c00180f701d2059c07f80b900ae094c026898f1f52100c27a8105030601ec07681090a6e223c009804516fe00b202ec00902121834035810080b700240c180f702b5015e00482b5021203e4137852901d213f201fc0e9057500f607b8008804703dc0a2401f81ce15c424c8256802f005409b814680271a8c151400f801e0132004c0090162186c02b805b0a56004c08a844102e20b5a009c05b001214ac00b80b10c36188c009801f028602bc439401f84da3ddc06c803d02f9005e004805b015a41b2004c00902ee20da004c05b003e0e1400b80b10c46008c09e804d12d600fc004402d949e112c5174009802e01344b58003003e) (ReplayFast.packedGroup 6 0xbdc012887124720a7418b9175090607dc42a4025826a015a011c00b0a2a05340128023013200a2009c01b00420064006803d02c200b40788012805b00644614013801a004c046401b805a0084004800d007a006c07880c88037000c05c800b0a2a003401981bb037e029409a8099004a006c6cd898f0806276a019c0c9000602e400581350132009400d8d65080629e479388a0805b006406b4021809a000c01980211522007400180df001218bc00c8515247203cc49580b9005a446a019c00301be003417b8a1f137900860068021007600cc0018b0e8077000c49f800c8067000c06f80090bd62df4302802d01de0bd454889bd053a07dc24280328043000c59e40198006006402291890006006406f8021001200342f5804d03862df429e80450c0a048c2cb873f05263ae4357829900762cec0698a7c8077000c89d8579001200ec216848501550116026801d0006006406f8021001217ac006853d03862df40228301050e2a3c5f1885705ea0e340254045803a000c00c80df0042002400685eb03862df4180800301be1d644bf4021803a0064006804d008a00841808001000627047ca8a94808b003400c804d00062e8400181c30a7a060c03d91890075008600e800302aa0c040268a950a7a33bc5ce4019803a13dc006804d008a000407680f1007a0084029885900a2226424f830100320a1c044813902c60934857818905850146006804d038614f4245805080a7007401e81c30a7a15ec8588dab0e9221c43728301054e089444c4021803a00f4006804501e2013429e860500420c043ae88948043014c00485eb007a003402280f1009a070c438802116fa1b848e680a480a7007402280ed00a6127c14380890316058a029c0090bd600f4006804501e201340e1853d00a621c40108b7d0dc2032c358868c80a70024302800d008a03c402681c30a7a0a74029817f0ae210b478582f5090600ca029c00300f6181401e875d1e52224a00ec01d002d01462bc803a809300f44694045801a013429e81c3208613a4000804920962ff42f5804480930034128804c808b1d34004851c8057000c5c68bf103061ba45e6400d809a003400b8051017a2972006c049001a002c52b400d808a293c0c1800d001229aa006c00300a6011452781830a2a012452b8a35001a00f4015886880a7011452781830a2a014c5358009007a21a402bc09900ae04948208d9a80af3a2c2d38d7e808b011400180570a2a014c034862f0bd6002401e88690732126c51a8a0100560c5c03e924280af015c28a80598ab6005a02bc00b00a1014e00b8051000602dc01e8d4b10d1014652b8049800e01a402489750eb22972024c003002e007451a80510092120c1914049802e14dc0244051800628d400b8537144a122c024cda914c501160008a6a806f02ec00b403189462d0a015c017016e160404c813500aa00a62ce8d9a804b005c1c29196802f00f403680290212005c43488d3004a21540268145037e06f40438870804b000c0128581002e04244698605117a229403d88690052232c0708de3033621c4024800b011500a600b80c8804b000c084801710d2234c45288c3036a009444a848b0129009600b88c3036a0134012814502b2001c14440258006005c46188690212234c0da86050192160c122887102fe01ec00c80ed18aa2dfa00cc5830112127c09c816302da05c404890af0056020c79b401780da000c00c8605002e009407885df00f600a4944805e8053000c012801701e2037c028807b003218140188b8d0b0203840148a911b1e066a018c003009a01ec30280df0bbe070c68a8a91053a00c43a182f505da00cc09f84a3015100c600180788033000c00b802501e204245d04017800628d400b8109003229ac0378068803301b4527844b002e0bd4084829d05da01145354017800604740368a4f146a013422580190132005c00380528033001c001806d00f6293c0848a6b146a112c0058a57023a013452e853d0ff2054400c4017810a005c6cc402580060094084804d14d628d40348031140200dc04c8135232228ca01bc003021229ac03482f70c0a2614036807b0e86002c7fc40318006009451a810914d600dc14e806d149e112c4e48030806f000c036807b004a000c0848a6b0c0a01a44c28975009a067c4b3403184c600c401b404984c600de12c815301f500c6001807b023a0b640a980570225009600180310c0a01b403d8025006e01340058047171a070c5f58b7e808f112c02489c903c2128412c869b10ce111201bc02500da0134013c00300e201ec04c802f025601dc34d869f16021b7437f8027167a0ab40dd8138804b01b40188605006e011c0124037800601345c2807b006e079c03881c300162f32023c00300da01345c2807b008e01645e682f903bd016603680e1172d011e036800b21d22f62018c003008e01b403d811d021201345d08be10896078401786f901320cbc00591ed03fa00c2023c109013900de07a85b90b763d9a00ac0e70205003643780688013002400e85370b121454317860514c6003405b804d018600d40e1875913da34548228058801b00542c48a63001a002429b80c3009a27b404c827b037e07fc35f86fd065d005601e86d8801b00f428a862f1fae14540048015009a02640064015807a0074032801506d2))) (q (ReplayFast.packedGroup 4 0x5c05e8005118e004c0038017017a01340028099000604d412e89a9025a003c05c8d7e8027001c00b80bd000a2f4c003803d002e02f4006804d000a000c46380f1004d001e00380588023007402d400380062e52004c00d01ae00240268017003a14dc180808f19de030a004c00301ae037c00680db009a0614078803e800b006400280d70006001406f804d0016005c006803d007e26a40788099026a353c12e8010800b00f40048005001a004c00c801d0002145400b80590b3a00d4010801b0055008600e82870716180a00dd09d003600842458b5e8043000c5c6401b800237942ef804f0d0e031c5f48aa90f220b3a004c02d000b000c00080130016002400d802101c23874204800505c622f2010c5810016000402a8515025a16747eb86028037000c00480130b02002c0008515026a01c402a812d22162aaa004c0130b02002c00d804d0016003400980210132000428a80230012002c4d480288047000c03d800b013200bc5d040218002234c001801d004201ec00588a5117a038412e86f11c3a00c413140218b02002c00dc0550b8a04b2009c001002627d400680190026013401e8001029206fc00180170a6e02cc5f88049055a002c370809919f9004e026801d0042002431786050a2a003400d8013001600f401180ef05ea) (q (ReplayFast.packedGroup 2 0x2f9400f85968023002c006804d0dba1a1c156909d038606fc00889dc8033001c24c8483091609cc020810f150500560028003000a2f4c00a8039000200340788046802b00140094001800a00045fb4011800e002c0878401002a05e425c80431f360042009c03d118d003e1458bf68017002c003c03d000e) (ReplayFast.packedGroup 1 0x1c01b80050006004c00580050bba005400b804d0a6e00043178605001a00240788d3f0032004437c832d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39230 : (runProg 6 (evenMask 217) (s39230,get4 s39230 0) p39230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39230 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4565,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨Z2067,(R (R Z5872 u56 56) u120 120),Z2067,Z2067⟩,⟨(R Z3123 u108 108),(R (R Z7253 u28 28) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u78 Z287 78),Z4841,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1199,Z5535,Z1199,Z1199⟩,⟨(R u62 Z2351 62),Z6192,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,(R Z7695 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z484 78),(R Z5107 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1574 u27 27),(R Z5668 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2586 u34 34),Z6528,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3619⟩,⟨⟨(R u71 Z748 71),Z5227,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1850 99),Z5769,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u126 Z2816 126),Z6837,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4683 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5366 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z5982,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z7500,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5566,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3439,(R (R Z7765 u28 28) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z550,(R Z5141 u84 84),Z550,Z550⟩,⟨Z1595,(R (R Z5695 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2640,(R Z6660 u108 108),Z2640,Z2640⟩,Z3735⟩,⟨⟨(R u1 Z814 1),Z5257,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u97 97),(R (R Z5787 u56 56) u120 120),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6885,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1124 u94 94),(R (R Z5393 u90 90) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6030,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R Z3258 u123 123),Z7566,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4890 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1384 91),Z5601,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u107 Z2438 107),Z6400,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3517⟩,⟨⟨Z615,(R (R Z5174 u84 84) u117 117),Z615,Z615⟩,⟨(R u80 Z1652 80),Z5716,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2675,Z6713,Z2675,Z2675⟩,Z3776⟩,⟨⟨Z877,Z5276,Z877,Z877⟩,⟨(R u98 Z1962 98),(R Z5834 u117 117),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2947 57),(R Z6961 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4791 u90 90),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),(R Z5411 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2308,Z6108,Z2308,Z2308⟩,⟨Z3324,(R Z7628 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R Z5066 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R Z5639 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u80 Z2495 80),Z6460,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3568⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5744 u56 56) u120 120),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6796 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3823⟩,⟨⟨(R Z943 u27 27),(R (R Z5300 u56 56) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2018 71),(R (R Z5851 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7084,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4580 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1044,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1044,Z1044⟩,⟨(R Z2077 u120 120),Z5947,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7284,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4846 u56 56) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1207 u56 56),Z5540,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2362 62),Z6212,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7728 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1581,Z5680,Z1581,Z1581⟩,⟨(R u98 Z2596 98),(R Z6552 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3675⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5234,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u98 Z1857 98),Z5773,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2836,(R Z6845 u28 28),Z2836,Z2836⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4699 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5372 u90 90),Z1088,Z1088⟩,⟨Z2136,(R Z5990 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z7510,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4867,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5574 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2417,Z6288,Z2417,Z2417⟩,⟨Z3447,(R Z7792 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5150 u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1606,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1606,Z1606⟩,⟨Z2646,Z6669,Z2646,Z2646⟩,Z3752⟩,⟨⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z5819 u117 117),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u57 Z2933 57),Z6890,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4774,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5397 u90 90),Z1129,Z1129⟩,⟨Z2254,Z6048,Z2254,Z2254⟩,⟨(R Z3263 u123 123),(R Z7584 u108 108),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4897,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5606,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2443,(R Z6410 u28 28),Z2443,Z2443⟩,Z3524⟩,⟨⟨Z625,(R Z5178 u84 84),Z625,Z625⟩,⟨(R u98 Z1749 98),(R Z5728 u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2682,Z6737,Z2682,Z2682⟩,Z3783⟩,⟨⟨Z897,(R Z5288 u117 117),Z897,Z897⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6980,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2319,Z6128,Z2319,Z2319⟩,⟨Z3333,(R Z7639 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R Z5071 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨(R u7 Z719 7),(R Z5197 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1797 99),(R Z5749 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2740,Z6805,Z2740,Z2740⟩,Z3833⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5305,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7103 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4636 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,(R Z5356 u90 90),Z1051,Z1051⟩,⟨(R Z2081 u120 120),Z5960,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4853,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5548 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),Z6226,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7739 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u91 Z522 91),(R Z5121 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1585 91),Z5686,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2605 98),(R Z6568 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3696⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5244 u56 56) u120 120),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1879,Z5778,Z1879,Z1879⟩,⟨(R Z2847 u56 56),Z6854,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4716 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5377 u90 90),Z1105,Z1105⟩,⟨(R Z2160 u34 34),Z6008,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3228,(R Z7518 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4880 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u91 Z1369 91),(R Z5583 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2427 u43 43),Z6358,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,(R Z7851 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z577 80),(R Z5155 u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1637,Z5707,Z1637,Z1637⟩,⟨(R u99 Z2655 99),Z6688,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3757⟩,⟨⟨(R u65 Z851 65),Z5267,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z5823,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨Z161,Z4779,Z161,Z161⟩,⟨(R u7 Z1139 7),(R Z5401 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,(R Z6064 u28 28),Z2258,Z2258⟩,⟨(R u126 Z3302 126),(R Z7591 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4901 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1430 91),Z5615,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2454,Z6432,Z2454,Z2454⟩,Z3534⟩,⟨⟨(R u78 Z632 78),(R Z5182 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u98 Z1753 98),Z5732,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2695,Z6746,Z2695,Z2695⟩,Z3800⟩,⟨⟨(R Z913 u84 84),Z5292,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z5842,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6996 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4823 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5518 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,Z6160,Z2334,Z2334⟩,⟨Z3352,(R Z7651 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z456,(R (R Z5080 u84 84) u90 90),Z456,Z456⟩,⟨(R Z1498 u94 94),Z5653,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6496 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R u7 Z725 7),(R Z5202 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5761,Z1818,Z1818⟩,⟨Z2772,(R Z6814 u108 108),Z2772,Z2772⟩,Z3860⟩,⟨⟨Z976,(R Z5309 u117 117),Z976,Z976⟩,⟨Z2041,(R (R Z5861 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z3092 u64 64),(R Z7141 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R Z5361 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2100 57),Z5974,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7490,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4858,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5562 u117 117),Z1235,Z1235⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6248,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3428,(R Z7760 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5134 u84 84) u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1590 91),(R (R Z5690 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,Z6592,Z2626,Z2626⟩,Z3712⟩,⟨⟨(R u80 Z802 80),Z5250,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1894,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1894,Z1894⟩,⟨Z2868,(R Z6879 u108 108),Z2868,Z2868⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4752 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R Z5381 u90 90),Z1112,Z1112⟩,⟨(R u98 Z2171 98),Z6020,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3234 u64 64),(R (R Z7527 u28 28) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4884,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1375 91),Z5591,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2432 107),Z6368,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3505⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u80 Z1642 80),Z5712,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2668,(R Z6700 u108 108),Z2668,Z2668⟩,Z3762⟩,⟨⟨Z859,Z5272,Z859,Z859⟩,⟨Z1953,(R (R Z5829 u56 56) u120 120),Z1953,Z1953⟩,⟨(R u57 Z2943 57),Z6900,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4228⟩⟩,⟨⟨⟨Z165,Z4783,Z165,Z165⟩,⟨(R u7 Z1146 7),(R Z5406 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,Z6092,Z2262,Z2262⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z5060 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,(R (R Z5629 u56 56) u120 120),Z1459,Z1459⟩,⟨(R (R Z2478 u16 16) u64 64),Z6442,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3550⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u98 Z1757 98),Z5736,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6754 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3806⟩,⟨⟨Z917,Z5296,Z917,Z917⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7042,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4404⟩⟩,⟨⟨⟨Z247,(R Z4834 u117 117),Z247,Z247⟩,⟨Z1184,Z5525,Z1184,Z1184⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3359,(R Z7691 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5086 u84 84) u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1562,Z5664,Z1562,Z1562⟩,⟨(R Z2581 u34 34),(R Z6519 u108 108),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3615⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5207 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1838,(R (R Z5765 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u62 Z2789 62),(R Z6829 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3864⟩,⟨⟨Z983,(R Z5330 u90 90),Z983,Z983⟩,⟨(R Z2055 u56 56),Z5868,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3115,(R Z7217 u28 28),Z3115,Z3115⟩,(R (R Z4541 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4567,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5344 u90 90),Z1032,Z1032⟩,⟨Z2069,Z5910,Z2069,Z2069⟩,⟨Z3124,(R Z7255 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u78 Z288 78),Z4842,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1203,Z5537,Z1203,Z1203⟩,⟨(R u62 Z2354 62),(R Z6194 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7696 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z490 u90 90),(R Z5108 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1578 u27 27),(R (R Z5669 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u98 Z2589 98),Z6532,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3620⟩,⟨⟨(R u71 Z751 71),Z5229,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1851 99),(R Z5770 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u126 Z2818 126),Z6838,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),(R (R Z4684 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1077,(R (R Z5369 u90 90) u117 117),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5984,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7502 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4864 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R (R Z5569 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2404,Z6276,Z2404,Z2404⟩,⟨Z3441,(R Z7766 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z555,(R (R Z5144 u84 84) u117 117),Z555,Z555⟩,⟨(R u91 Z1597 91),Z5696,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u99 Z2642 99),Z6664,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3737⟩,⟨⟨(R u1 Z817 1),Z5258,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5788,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6887,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4768 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1126 u94 94),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6032,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R Z3259 u123 123),(R Z7568 u28 28),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4891 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5602,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2439 107),Z6404,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3519⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1654 u94 94),Z5725,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2676,(R Z6721 u28 28),Z2676,Z2676⟩,Z3778⟩,⟨⟨Z879,Z5285,Z879,Z879⟩,⟨(R u98 Z1963 98),(R (R Z5835 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2948 57),(R Z6972 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4792 u90 90),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z6116,Z2310,Z2310⟩,⟨Z3326,Z7632,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R Z5068 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5640 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u80 Z2500 80),Z6472,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3569⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5194 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5745,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2722,Z6801,Z2722,Z2722⟩,Z3824⟩,⟨⟨(R u91 Z954 91),Z5301,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7091 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z5352 u90 90),Z1046,Z1046⟩,⟨Z2078,Z5950,Z2078,Z2078⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7288 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z296,Z4847,Z296,Z296⟩,⟨Z1210,Z5544,Z1210,Z1210⟩,⟨(R u62 Z2365 62),Z6216,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R Z7729 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5113 u84 84),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1582,(R Z5683 u117 117),Z1582,Z1582⟩,⟨(R u98 Z2598 98),(R Z6560 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3677⟩,⟨⟨(R u80 Z791 80),Z5239,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u98 Z1860 98),(R Z5775 u117 117),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2837,(R Z6846 u28 28),Z2837,Z2837⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4700 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),(R Z5374 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2149,(R Z5992 u28 28),Z2149,Z2149⟩,⟨(R u126 Z3207 126),(R Z7512 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4876,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u28 28),(R (R Z5578 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2423 u43 43),Z6292,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R Z7838 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5151 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5704 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2649 99),Z6672,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3754⟩,⟨⟨(R u65 Z845 65),(R Z5264 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z5820 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R Z6891 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,Z4776,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5398 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,Z6052,Z2255,Z2255⟩,⟨(R u126 Z3291 126),Z7586,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5610,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u107 Z2444 107),(R Z6412 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3528⟩,⟨⟨(R u78 Z626 78),(R (R Z5179 u84 84) u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u98 Z1750 98),(R (R Z5729 u56 56) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2686,(R Z6738 u28 28),Z2686,Z2686⟩,Z3784⟩,⟨⟨Z909,(R (R Z5289 u56 56) u120 120),Z909,Z909⟩,⟨(R u7 Z1981 7),(R Z5839 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6983,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4816,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2320,Z6136,Z2320,Z2320⟩,⟨Z3337,Z7641,Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z5072 u84 84),Z436,Z436⟩,⟨(R Z1495 u94 94),(R Z5648 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),Z6486,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R Z5198 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5750 u56 56) u120 120),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2741,Z6807,Z2741,Z2741⟩,Z3854⟩,⟨⟨Z971,Z5306,Z971,Z971⟩,⟨Z2030,(R Z5858 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z7124 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4640 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5358 u90 90),Z1054,Z1054⟩,⟨(R Z2082 u120 120),Z5964,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3181 62),(R (R Z7358 u28 28) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4855 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5549,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6232,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3422,(R Z7754 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u91 Z1586 91),Z5687,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2608,Z6580,Z2608,Z2608⟩,Z3707⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z5245,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1885,(R Z5779 u117 117),Z1885,Z1885⟩,⟨(R Z2848 u56 56),(R Z6874 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4720 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,(R (R Z5378 u90 90) u117 117),Z1106,Z1106⟩,⟨(R Z2161 u34 34),Z6012,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3231,Z7520,Z3231,Z3231⟩⟩,⟨⟨Z334,Z4881,Z334,Z334⟩,⟨(R u91 Z1370 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2428 107),Z6359,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3500⟩,⟨⟨(R u80 Z578 80),(R Z5156 u84 84),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1638 80),Z5709,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u99 Z2658 99),(R Z6692 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3758⟩,⟨⟨(R u65 Z853 65),Z5269,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u34 34),(R Z5824 u117 117),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2940 57),(R Z6897 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z162,(R Z4780 u117 117),Z162,Z162⟩,⟨(R u7 Z1141 7),(R Z5402 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z6068,Z2259,Z2259⟩,⟨(R u126 Z3303 126),(R Z7592 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4902 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1439,Z5625,Z1439,Z1439⟩,⟨Z2459,(R Z6435 u108 108),Z2459,Z2459⟩,Z3545⟩,⟨⟨(R u78 Z635 78),(R (R Z5183 u84 84) u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u98 Z1754 98),Z5733,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2700,Z6750,Z2700,Z2700⟩,Z3801⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5293,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z6999 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4825,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,Z5519,Z1177,Z1177⟩,⟨Z2336,Z6162,Z2336,Z2336⟩,⟨Z3353,(R Z7674 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5081 u84 84) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1499,Z5656,Z1499,Z1499⟩,⟨(R u121 Z2548 121),Z6500,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5204 u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1835,Z5762,Z1835,Z1835⟩,⟨(R u62 Z2777 62),Z6816,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩,⟨⟨Z977,(R (R Z5310 u56 56) u120 120),Z977,Z977⟩,⟨Z2052,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7163 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1073 u117 117),(R Z5362 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2102 57),Z5976,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3195 126),(R Z7491 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4860,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5563 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z6252,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3433,(R Z7761 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1591 91),Z5691,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2631,Z6596,Z2631,Z2631⟩,Z3713⟩,⟨⟨(R u80 Z804 80),Z5251,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1895,(R Z5784 u117 117),Z1895,Z1895⟩,⟨Z2869,(R Z6880 u108 108),Z2869,Z2869⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4754 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5390 u90 90),Z1114,Z1114⟩,⟨(R Z2185 u108 108),Z6022,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3235 u64 64),(R Z7529 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4885 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1378 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u107 Z2433 107),Z6380,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3506⟩,⟨⟨(R u80 Z589 80),(R Z5171 u84 84),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1649 80),(R Z5713 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2669,Z6708,Z2669,Z2669⟩,Z3763⟩,⟨⟨Z864,(R Z5273 u117 117),Z864,Z864⟩,⟨Z1954,Z5830,Z1954,Z1954⟩,⟨(R u57 Z2944 57),Z6950,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4232⟩⟩,⟨⟨⟨Z166,(R Z4787 u90 90),Z166,Z166⟩,⟨(R u7 Z1148 7),(R Z5407 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,⟨Z3320,(R Z7596 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z5061 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5630,Z1461,Z1461⟩,⟨(R (R Z2480 u16 16) u64 64),Z6448,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3563⟩,⟨⟨(R u78 Z683 78),(R (R Z5188 u84 84) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u98 Z1758 98),Z5737,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6755,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3809⟩,⟨⟨(R Z938 u27 27),Z5297,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2012 71),(R Z5848 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4835 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1193,(R (R Z5529 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2346,Z6180,Z2346,Z2346⟩,⟨Z3372,(R Z7692 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5087 u84 84) u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1563,Z5665,Z1563,Z1563⟩,⟨Z2582,(R Z6520 u108 108),Z2582,Z2582⟩,Z3616⟩,⟨⟨(R u71 Z742 71),Z5223,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u98 Z1845 98) 99),Z5766,(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨(R u62 Z2790 62),Z6830,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩,⟨⟨Z986,(R Z5332 u90 90),Z986,Z986⟩,⟨Z2057,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2057,Z2057⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7223 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4576 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z5346 u90 90),Z1038,Z1038⟩,⟨Z2071,Z5918,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7261 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4843,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1205 u56 56),(R Z5538 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2356 62),(R Z6196 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7703,Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z5109 u84 84),Z493,Z493⟩,⟨(R Z1579 u27 27),Z5670,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u98 Z2592 98),(R Z6536 u28 28),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3661⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5231 u117 117),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u99 Z1854 99),(R (R Z5771 u56 56) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6843 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨Z35,Z4692,Z35,Z35⟩,⟨Z1079,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5986,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),Z7503,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4865 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2411,(R Z6280 u108 108),Z2411,Z2411⟩,⟨Z3443,(R Z7768 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z561,(R (R (R Z5145 u56 56) u84 84) u120 120),Z561,Z561⟩,⟨(R u91 Z1598 91),(R (R Z5699 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2643,Z6666,Z2643,Z2643⟩,Z3738⟩,⟨⟨(R u1 Z823 1),Z5260,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),Z5817,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2876 u120 120),Z6888,(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4771,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5395 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6036,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R Z3260 u123 123),(R Z7578 u28 28),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z4893,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5604 u117 117),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u107 Z2440 107),Z6406,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3521⟩,⟨⟨(R Z621 u14 14),(R Z5176 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1677 1),Z5726,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2680,Z6734,Z2680,Z2680⟩,Z3780⟩,⟨⟨Z882,Z5286,Z882,Z882⟩,⟨(R u98 Z1969 98),(R (R Z5836 u56 56) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2950 121),Z6973,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4793 u90 90),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2316,Z6120,Z2316,Z2316⟩,⟨Z3328,(R Z7633 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5069 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z5642,Z1485,Z1485⟩,⟨(R Z2501 u108 108),Z6476,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3570⟩,⟨⟨Z705,(R Z5195 u90 90),Z705,Z705⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2723,(R Z6802 u108 108),Z2723,Z2723⟩,Z3825⟩,⟨⟨(R u91 Z958 91),Z5302,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5854 u56 56) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7096,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4624,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R Z5353 u90 90),Z1049,Z1049⟩,⟨(R Z2079 u120 120),Z5954,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4848,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,Z5545,Z1222,Z1222⟩,⟨(R u126 Z2377 126),(R Z6220 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z7732,Z3388,Z3388⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5114 u84 84),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1583,(R (R Z5684 u56 56) u120 120),Z1583,Z1583⟩,⟨Z2599,(R Z6562 u28 28),Z2599,Z2599⟩,Z3689⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5241,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1871,(R (R Z5776 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2839,(R Z6847 u28 28),Z2839,Z2839⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R Z5375 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2157 u34 34),Z5994,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7513,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4877,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2425,Z6352,Z2425,Z2425⟩,⟨Z3491,(R Z7844 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z573 80),(R Z5152 u84 84),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5705 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u99 Z2651 99),Z6680,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3755⟩,⟨⟨(R u65 Z847 65),(R (R Z5265 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1926,Z5821,Z1926,Z1926⟩,⟨(R u57 Z2936 57),Z6892,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z158,Z4777,Z158,Z158⟩,⟨(R u7 Z1135 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z6056,Z2256,Z2256⟩,⟨(R u126 Z3293 126),Z7587,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4899 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1426 91),Z5611,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u107 Z2446 107),Z6416,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3530⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u98 Z1751 98),Z5730,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2691 u56 56),Z6739,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3786⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5290,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z6988 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4819,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5417 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2321,Z6148,Z2321,Z2321⟩,⟨Z3341,(R (R Z7648 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z5075 u84 84) u90 90),Z440,Z440⟩,⟨(R Z1496 u94 94),(R (R Z5650 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),Z6488,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩,⟨⟨(R u7 Z722 7),(R Z5200 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5751 u56 56) u120 120),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2743,(R Z6808 u28 28),Z2743,Z2743⟩,Z3858⟩,⟨⟨Z973,(R (R (R Z5307 u56 56) u117 117) u120 120),Z973,Z973⟩,⟨Z2031,(R Z5859 u117 117),Z2031,Z2031⟩,⟨Z3071,(R Z7132 u28 28),Z3071,Z3071⟩,(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,(R (R Z5359 u90 90) u117 117),Z1060,Z1060⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u62 Z3182 62),(R Z7360 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4856 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5550,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),Z6240,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7757 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5128 u84 84),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1588,Z5688,Z1588,Z1588⟩,⟨Z2613,Z6584,Z2613,Z2613⟩,Z3708⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5247,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1888,(R (R Z5780 u56 56) u120 120),Z1888,Z1888⟩,⟨(R Z2849 u56 56),Z6875,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4724 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1108,Z1108⟩,⟨(R Z2162 u34 34),(R Z6015 u108 108),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3232 u64 64),Z7521,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4882,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1372 91),(R (R Z5585 u56 56) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2429,Z6360,Z2429,Z2429⟩,Z3501⟩,⟨⟨Z580,(R Z5165 u84 84),Z580,Z580⟩,⟨(R u80 Z1640 80),Z5710,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2661 u123 123),(R Z6694 u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3759⟩,⟨⟨(R u65 Z854 65),Z5270,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u34 34),(R (R Z5825 u56 56) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2941 57),Z6898,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4781 u56 56) u120 120),Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2260,Z6080,Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,Z4903,Z387,Z387⟩,⟨(R (R Z1446 u84 84) u90 90),Z5626,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2475 u64 64),(R Z6436 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3546⟩,⟨⟨Z651,(R (R (R Z5184 u56 56) u84 84) u120 120),Z651,Z651⟩,⟨(R u98 Z1755 98),(R Z5734 u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2706,Z6751,Z2706,Z2706⟩,Z3803⟩,⟨⟨(R Z915 u90 90),(R Z5294 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),Z5845,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7032 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4827,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5522,Z1182,Z1182⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨Z3355,(R Z7682 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5082 u84 84) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1553,(R (R Z5660 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2556 u97 97) u117 117),Z6512,(R (R Z2556 u97 97) u117 117),(R (R Z2556 u97 97) u117 117)⟩,Z3613⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1836,Z5763,Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z6817,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩,⟨⟨Z980,(R (R Z5311 u56 56) u120 120),Z980,Z980⟩,⟨(R Z2053 u56 56),(R (R Z5866 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7164,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4680 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),(R Z5363 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5978,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7497 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4861,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5564,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6256 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3434,(R Z7762 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z546,(R Z5136 u84 84),Z546,Z546⟩,⟨(R u91 Z1592 91),Z5692,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2634 u35 35),Z6600,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3715⟩,⟨⟨(R u80 Z809 80),(R (R Z5255 u56 56) u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1897,(R Z5785 u117 117),Z1897,Z1897⟩,⟨(R (R Z2872 u117 117) u120 120),Z6883,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z4024⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4762 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1118,(R Z5391 u90 90),Z1118,Z1118⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6024,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3247,(R Z7530 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4886 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1379 91),Z5596,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2434 107),Z6392,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3510⟩,⟨⟨(R Z596 u108 108),(R Z5172 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1650,(R (R Z5714 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2670,Z6710,Z2670,Z2670⟩,Z3764⟩,⟨⟨Z866,(R (R Z5274 u56 56) u120 120),Z866,Z866⟩,⟨(R u98 Z1956 98),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z2945 57),(R Z6955 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4788 u90 90),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2297,Z6100,Z2297,Z2297⟩,⟨Z3321,Z7603,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z5063 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R (R Z5635 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u80 Z2489 80),Z6452,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3564⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5189 u84 84) u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5739 u117 117),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2716 u84 84),Z6793,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3821⟩,⟨⟨Z940,Z5298,Z940,Z940⟩,⟨(R u71 Z2013 71),(R Z5849 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7044,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4838,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1194,Z5532,Z1194,Z1194⟩,⟨Z2347,Z6184,Z2347,Z2347⟩,⟨Z3373,(R (R Z7693 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z479 78),(R Z5104 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1568,Z5666,Z1568,Z1568⟩,⟨(R Z2584 u34 34),Z6524,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3617⟩,⟨⟨(R u71 Z745 71),Z5224,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u98 Z1847 98) 99),Z5767,(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨(R u62 Z2792 62),Z6834,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩,⟨⟨Z989,(R Z5333 u90 90),Z989,Z989⟩,⟨Z2058,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2058,Z2058⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7244 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4577 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1041,(R (R Z5348 u90 90) u117 117),Z1041,Z1041⟩,⟨Z2074,Z5930,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7283 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4845 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1206 u56 56),(R (R Z5539 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),Z6200,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R Z7723 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5111 u84 84) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1580 91),Z5671,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2593,(R Z6548 u28 28),Z2593,Z2593⟩,Z3663⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z5232 u56 56) u120 120),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u98 Z1856 98),Z5772,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2825,(R (R Z6844 u28 28) u108 108),Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4696 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5371 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z7508 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4866,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5573 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2415,Z6284,Z2415,Z2415⟩,⟨Z3445,(R Z7787 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5149 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1603,Z5701,Z1603,Z1603⟩,⟨(R u99 Z2645 99),Z6668,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3739⟩,⟨⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5818,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z2877 u117 117),Z6889,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4773,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5396 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2253,Z6040,Z2253,Z2253⟩,⟨Z3261,Z7579,Z3261,Z3261⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4895 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5605 u56 56) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2441,Z6408,Z2441,Z2441⟩,Z3522⟩,⟨⟨(R Z623 u14 14),(R Z5177 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u1 Z1678 1),Z5727,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2681,Z6735,Z2681,Z2681⟩,Z3782⟩,⟨⟨Z887,Z5287,Z887,Z887⟩,⟨Z1974,Z5837,Z1974,Z1974⟩,⟨(R u121 Z2952 121),(R Z6978 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z4795 u90 90) u117 117),Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R Z5414 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2318,Z6124,Z2318,Z2318⟩,⟨Z3331,Z7634,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5644 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2507,(R Z6480 u108 108),Z2507,Z2507⟩,Z3589⟩,⟨⟨(R u7 Z716 7),(R Z5196 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5748 u117 117),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2735,Z6804,Z2735,Z2735⟩,Z3830⟩,⟨⟨(R u91 Z961 91),(R (R Z5304 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5856,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3019 57),(R Z7097 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1050,(R Z5355 u90 90),Z1050,Z1050⟩,⟨(R Z2080 u120 120),Z5956,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7339 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4849,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R Z5547 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2380 126),Z6224,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R (R Z7737 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5119 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1584 91),Z5685,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2602 98),(R Z6564 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3691⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5243 u117 117),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨Z2842,(R Z6852 u108 108),Z2842,Z2842⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5376 u90 90),Z1103,Z1103⟩,⟨Z2159,Z5996,Z2159,Z2159⟩,⟨Z3211,Z7517,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),(R Z4879 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1368 91),(R Z5582 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2426 u43 43),Z6356,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3495,(R Z7849 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z574,(R (R (R Z5154 u56 56) u84 84) u120 120),Z574,Z574⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5706 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6682,Z2652,Z2652⟩,Z3756⟩,⟨⟨(R u65 Z849 65),Z5266,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1927,Z5822,Z1927,Z1927⟩,⟨(R u57 Z2938 57),Z6895,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z160,Z4778,Z160,Z160⟩,⟨(R u7 Z1137 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,Z6060,Z2257,Z2257⟩,⟨(R u126 Z3294 126),(R Z7588 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4900 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1427 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,Z6428,Z2451,Z2451⟩,Z3531⟩,⟨⟨(R u78 Z631 78),(R Z5181 u84 84),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u98 Z1752 98),Z5731,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2694,(R Z6744 u108 108),Z2694,Z2694⟩,Z3789⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5291,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5841,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6990,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4822 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5513,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2330,(R Z6156 u108 108),Z2330,Z2330⟩,⟨Z3351,(R Z7650 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z454,(R (R Z5078 u84 84) u90 90),Z454,Z454⟩,⟨(R Z1497 u94 94),(R (R Z5651 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2535 121),Z6492,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R Z5201 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5752,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨Z2744,Z6809,Z2744,Z2744⟩,Z3859⟩,⟨⟨Z974,(R Z5308 u117 117),Z974,Z974⟩,⟨Z2032,(R (R Z5860 u56 56) u120 120),Z2032,Z2032⟩,⟨Z3079,(R (R Z7133 u28 28) u108 108),Z3079,Z3079⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1070,Z1070⟩,⟨(R u57 Z2089 57),Z5968,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R Z7388 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4857,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5559,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),Z6244,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R (R Z7759 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u91 Z531 91),(R Z5131 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1589,(R Z5689 u117 117),Z1589,Z1589⟩,⟨Z2620,(R Z6588 u108 108),Z2620,Z2620⟩,Z3710⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5248,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1893,Z5782,Z1893,Z1893⟩,⟨(R Z2850 u56 56),(R Z6878 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4751 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1109,(R Z5380 u90 90),Z1109,Z1109⟩,⟨(R u98 Z2167 98),(R Z6016 u108 108),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3233 u64 64),(R Z7526 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1373 91),Z5588,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2430,(R Z6364 u28 28),Z2430,Z2430⟩,Z3503⟩,⟨⟨(R u80 Z583 80),(R (R Z5168 u84 84) u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1641,Z5711,Z1641,Z1641⟩,⟨Z2666,(R Z6696 u108 108),Z2666,Z2666⟩,Z3760⟩,⟨⟨(R u65 Z856 65),Z5271,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1951 98),Z5827,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2942 57),Z6899,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4197⟩⟩,⟨⟨⟨Z164,Z4782,Z164,Z164⟩,⟨(R u7 Z1145 7),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,Z6084,Z2261,Z2261⟩,⟨(R Z3315 u120 120),(R Z7594 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5059 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5628 u117 117),Z1447,Z1447⟩,⟨(R (R Z2477 u16 16) u64 64),Z6440,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3547⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5186 u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u98 Z1756 98),(R (R Z5735 u56 56) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2713 u120 120),Z6753,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3805⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5295 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2007 71),Z5846,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u123 123),Z7040,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1183,Z5524,Z1183,Z1183⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3357,(R Z7683 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z470,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z470,Z470⟩,⟨Z1557,Z5662,Z1557,Z1557⟩,⟨Z2560,Z6516,Z2560,Z2560⟩,Z3614⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5206 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1837,(R Z5764 u117 117),Z1837,Z1837⟩,⟨(R u62 Z2781 62),(R Z6819 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3863⟩,⟨⟨Z982,Z5312,Z982,Z982⟩,⟨(R Z2054 u56 56),(R (R Z5867 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7168 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4681 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R Z5365 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2115 121),Z5980,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z7499,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5565,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6260,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3437,(R (R Z7764 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z548,(R Z5140 u84 84),Z548,Z548⟩,⟨Z1594,Z5693,Z1594,Z1594⟩,⟨Z2635,Z6656,Z2635,Z2635⟩,Z3733⟩,⟨⟨Z811,Z5256,Z811,Z811⟩,⟨Z1899,(R (R Z5786 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R Z2873 u117 117) u120 120),Z6884,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R Z4033 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4764 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R Z5392 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2228 107),Z6028,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3257,(R Z7562 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z344 7),Z4887,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1381 91),Z5600,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,Z3512⟩,⟨⟨Z599,(R Z5173 u84 84),Z599,Z599⟩,⟨(R u80 Z1651 80),Z5715,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2674,Z6712,Z2674,Z2674⟩,Z3775⟩,⟨⟨Z875,Z5275,Z875,Z875⟩,⟨(R u98 Z1957 98),(R Z5833 u117 117),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2946 57),Z6957,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4789 u90 90),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1158 71),(R Z5410 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2299,Z6104,Z2299,Z2299⟩,⟨Z3322,(R Z7623 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z5065 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5636,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u80 Z2490 80),(R Z6456 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3566⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5740 u56 56) u120 120),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6795,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3822⟩,⟨⟨(R Z942 u27 27),(R Z5299 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5850 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7082,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4416⟩⟩,⟨⟨⟨Z270,Z4839,Z270,Z270⟩,⟨Z1196,Z5534,Z1196,Z1196⟩,⟨Z2348,Z6188,Z2348,Z2348⟩,⟨Z3375,(R Z7694 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z481,(R Z5105 u84 84),Z481,Z481⟩,⟨Z1569,Z5667,Z1569,Z1569⟩,⟨(R Z2585 u34 34),Z6526,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3618⟩,⟨⟨(R u71 Z746 71),Z5225,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u98 Z1848 98) 99),Z5768,(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨(R u126 Z2815 126),(R Z6835 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3873⟩,⟨⟨(R Z996 u28 28),(R (R Z5336 u90 90) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2061,(R Z5871 u117 117),Z2061,Z2061⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7252 u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,Z4552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39230 ok39230)
