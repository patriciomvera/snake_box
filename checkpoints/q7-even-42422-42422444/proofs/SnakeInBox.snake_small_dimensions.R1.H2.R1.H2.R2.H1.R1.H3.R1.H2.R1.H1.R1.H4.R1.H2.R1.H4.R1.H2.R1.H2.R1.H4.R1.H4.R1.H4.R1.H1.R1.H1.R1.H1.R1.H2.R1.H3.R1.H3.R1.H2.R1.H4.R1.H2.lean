import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s29082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846689523597323) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 109955995140136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 9372063002007264231514) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007667) (lf 7453223280784909303834) (lf 1007667) (lf 1007667))) (node (node (lf 106507) (lf 1116994971498381370) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 8412634126500250615852) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1103489671851704356) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887647) (lf 122057602613296) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403111059) (lf 1008926169741606923) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 1026922976333267002) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869909) (lf 7674584199774221926408) (lf 6241869909) (lf 6241869909)) (lf 3457325)) (node (node (lf 1302559) (lf 954846689523925016) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1117019159478976576) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603340847750348836) (lf 7453250294686092181516) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3490145))) (node (node (node (lf 1597575) (lf 102258474024971) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1144026463994478632) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 1103486371437723656) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 114359544709146) (lf 2040053) (lf 2040053))) (node (node (lf 918813498284261508) (lf 126450682822667) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691405331) (lf 837769590544482358) (lf 3691405331) (lf 3691405331)) (node (lf 1728663) (lf 1103489672657010736) (lf 1728663) (lf 1728663)) (node (lf 3227907) (lf 7453376422963449479230) (lf 3227907) (lf 3227907))) (node (node (lf 116558434312338) (lf 1035953265466703883) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564735) (lf 9371864826031473524794) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 253977) (lf 8412634115505134338072) (lf 253977) (lf 253977)) (node (lf 8412670172896167501956) (lf 8265123239698251857992) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 7231799298206673846292) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 819749694476828716) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 17114783927) (lf 108862657576996) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 1026930675532202056) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 1144014369366474806) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1646745) (lf 16443326538) (lf 1646745) (lf 1646745)) (node (lf 3244301) (lf 130855172161606) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 1026904284635398168) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 9372062984415078187066) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 108860778528776) (lf 17114587355) (lf 17114587355)) (lf 3162439)) (node (node (lf 12013838499) (lf 9371954879332323426328) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 8412670172889455689804) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 7231889370199221420052) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 581639) (lf 1035927976698888203) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 918828887084367916) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 1103489670777962516) (lf 14027432081) (lf 14027432081)) (node (lf 893021) (lf 104465013653546) (lf 893021) (lf 893021))) (node (node (lf 401425) (lf 1026932874287022156) (lf 401425) (lf 401425)) (node (lf 9076653869361651925142) (lf 9371900852629469298742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 828743704423596040) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440925)) (node (node (lf 85232590957989897410068490) (lf 7379517368183718068248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 981901273039798336) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 828747003226963980) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 125905692565667) (lf 918834384642424872) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 8412697198885266473044) (lf 14698520779) (lf 14698520779)) (node (lf 17114718415) (lf 828747003898052630) (lf 17114718415) (lf 17114718415)) (lf 123154362793995)))) (node (node (node (node (lf 548871) (lf 1008889885857349639) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 125351036977192) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 9372063005305799114848) (lf 121509793849541) (lf 121509793849541)) (node (lf 13651140118577370775602) (lf 828755800259641370) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1155211) (lf 109960491499584) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 8265096202707324796972) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 16443015204) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773386943) (lf 999903583229689918) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 7527172404258653405242) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321741) (lf 7231871349203642138632) (lf 6510321741) (lf 6510321741)) (lf 3211569)) (node (node (lf 2080595991) (lf 1035911484024553496) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 8043699260418551283784) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 96766418878476) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381))) (node (node (node (lf 1335443) (lf 116553870016523) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1117009263874179112) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 1103496267042521096) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 7453250307880231714852) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 136348770959424) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 8264979114614571089974) (lf 12550824099) (lf 12550824099)) (node (lf 2023623) (lf 134702926594110) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 122058542137406) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 9150539925943575281722) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 855785093397463048) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 532505) (lf 8265096191712208519192) (lf 532505) (lf 532505)) (node (lf 98531217785703672605851654) (lf 9371927884122838220872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 828747003763834900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506547))) (node (node (node (lf 13221568645) (lf 837769595577647158) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 882782501033508876) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 96768163708966) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1117002666804314119) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 8412616117599299239990) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101239449) (lf 5682227753418909384712) (lf 15101239449) (lf 15101239449)) (lf 3260687)) (node (node (lf 84122774184073) (lf 6862963498122637312024) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019321196232862) (lf 1008916274136809536) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918371161129118) (lf 130851011411976) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342663)) (node (node (lf 15235080355) (lf 9372062965723380514840) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 8412697194487219961932) (lf 14027399365) (lf 14027399365)) (node (lf 1648386740299874350) (lf 891813891221798932) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506557))) (node (node (node (lf 1630343) (lf 102263910039610) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 1026915279751872556) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 16442884116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 7674755355251759988778) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 981901273039798283) (lf 14026940557) (lf 14026940557)) (node (lf 136901614297241) (lf 8412724203990356328502) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350171) (lf 82472499068936) (lf 122610379350171) (lf 122610379350171)) (lf 3162407)) (node (node (lf 837756402512576650) (lf 837753097870065688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235375299) (lf 1117009263874179136) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 125355399856260) (lf 1035927976698888232) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 8486511196778003169364) (lf 1679437) (lf 1679437)) (node (lf 17248690353) (lf 7453250300183650320406) (lf 17248690353) (lf 17248690353)) (lf 819738698689216523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635267083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 954873077803057192) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510062301325) (lf 1103458883646619656) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 855785094605422618) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 116553870213131) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8265123224305089069100) (lf 11879686289) (lf 11879686289)) (node (lf 12544200348022960848916) (lf 1103489671985922086) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153061708313116862) (lf 13154844740) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 5704458261) (lf 1026943867054456839) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 8412616119798322495546) (lf 102816351084699) (lf 102816351084699)) (node (lf 761933) (lf 91268592222216) (lf 761933) (lf 761933)) (lf 3424565)) (node (node (lf 6375858207) (lf 7822320290746845429784) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 9150503904843137646664) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 12349177868) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408231))) (node (node (node (lf 1089541) (lf 125351036780555) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1144034160575987752) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1103463281961631756) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 96768029491236) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 918844284206678088) (lf 647215) (lf 647215)) (node (lf 20669939748) (lf 900819985864589366) (lf 20669939748) (lf 20669939748)) (node (lf 1843413) (lf 891820486613844036) (lf 1843413) (lf 1843413)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 819738698689347608) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 8412724206189379584058) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321435) (lf 12349145096) (lf 15101321435) (lf 15101321435)) (lf 3326271)) (node (node (lf 6510092313) (lf 9371900836136794882072) (lf 6510092313) (lf 6510092313)) (node (lf 1646665) (lf 9371954905720602493000) (lf 1646665) (lf 1646665)) (node (lf 15235375275) (lf 7453178241490100633620) (lf 15235375275) (lf 15235375275)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 900819990092513334) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 9371765739143089799212) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502292496) (lf 1103496267310956556) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3080313) (lf 107763280150566) (lf 3080313) (lf 3080313))) (node (node (lf 7600842271574581133446) (lf 1144024265575612488) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 7822338321638029361206) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950489) (lf 828739306377019400) (lf 16711950489) (lf 16711950489)) (lf 3211543)) (node (node (lf 12416393367) (lf 7822194189957278826520) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 1144024264971190336) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 81373255860236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244363)) (node (node (lf 1351717) (lf 918828887084204072) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 1071957876316946452) (lf 1958095) (lf 1958095)) (lf 3408255))) (node (node (node (lf 79791760533807327459983364) (lf 981886979388424203) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 7822320301741961707564) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1103489670912180246) (lf 1745107) (lf 1745107)) (node (lf 140753864720572) (lf 7305766433879904206896) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 136351858475160) (lf 9371972910223507357750) (lf 136351858475160) (lf 136351858475160)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (lf 3408169)) (node (node (lf 221205) (lf 8043618169236979400728) (lf 221205) (lf 221205)) (node (lf 46734412161093) (lf 1117012562409111616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 7305649320498383061004) (lf 1859747) (lf 1859747)) (lf 3473755)) (node (node (lf 30239321546787) (lf 900822184887795752) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928551710733) (lf 9371972926716181774420) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753461969072) (lf 12349259798) (lf 140753461969072) (lf 140753461969072)) (lf 83571943931928)))) (node (node (node (node (lf 1335429) (lf 1116976279800709144) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1144024264971190312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989720716) (lf 1103472077786349576) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 7305793443383040573466) (lf 1859795) (lf 1859795))) (node (node (lf 112709673787525) (lf 123154362794048) (lf 112709673787525) (lf 112709673787525)) (node (lf 483379) (lf 9150593961442522431532) (lf 483379) (lf 483379)) (node (lf 14295802005) (lf 1103478677137915946) (lf 14295802005) (lf 14295802005)) (node (lf 2105593) (lf 14899675230) (lf 2105593) (lf 2105593))) (node (node (lf 117108257235091) (lf 1117015861950873696) (lf 117108257235091) (lf 117108257235091)) (node (lf 846779546229620890) (lf 7822338323837052616762) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305045) (lf 7453250292487068925960) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 12819095703) (lf 8486403077401597247512) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 8412670170690432434248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631)) (lf 3211631))) (node (node (node (lf 4630585349) (lf 900814488306286599) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 1117018059967332392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 12349374500) (lf 2040055) (lf 2040055))) (node (node (lf 1302673) (lf 954873081494143048) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1008906378532094006) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 16443277380) (lf 1843401) (lf 1843401)) (node (lf 3293449) (lf 8191264204709729747014) (lf 3293449) (lf 3293449))) (node (node (lf 10671546515) (lf 918817891967893528) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866551) (lf 9150611983537613340730) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321375) (lf 7453367386077380771848) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 2885984291) (lf 9371927857734559154200) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 9371981927318366765128) (lf 44535120437257) (lf 44535120437257)) (node (lf 15168258218) (lf 7305649324896429572116) (lf 15168258218) (lf 15168258218)) (lf 3539321))) (node (node (node (lf 1105927) (lf 981884783653765174) (lf 1105927) (lf 1105927)) (node (lf 846773498580123788) (lf 8264979109117012951084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206735) (lf 1071933685383413772) (lf 15101206735) (lf 15101206735)) (node (lf 1007707) (lf 122056931524646) (lf 1007707) (lf 1007707))) (node (node (lf 5435957261) (lf 954875276826345483) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 9371864823832450269238) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 7674476113383164837896) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 12416393353) (lf 9150359763266782461976) (lf 12416393353) (lf 12416393353)) (node (lf 5570617411) (lf 1026932871938015296) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 7305586270103599759372) (lf 15101305041) (lf 15101305041)) (lf 3490125)) (node (node (lf 6778331173) (lf 1116987273641295912) (lf 6778331173) (lf 6778331173)) (node (lf 120410416455883) (lf 9371972922318135263308) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 114359142055956) (lf 17114718383) (lf 17114718383)) (lf 9060220939))) (node (node (node (lf 900799099506311300) (lf 1008908580441292858) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 1103512760656707606) (lf 1794259) (lf 1794259)) (node (lf 14093884496544902529086) (lf 7453376415266868084784) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 1117009263874179083) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 918836583665762362) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 828752500516749320) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195179)) (node (node (lf 172045) (lf 9150422813661565763608) (lf 172045) (lf 172045)) (node (lf 55531042086981) (lf 1117015860944044096) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603340847750594628) (lf 7305658327697637818380) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 1008908577555300392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 9371954915616207143002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 108861718052886) (lf 974931) (lf 974931)) (lf 900803493189845003))))) (node (node (node (node (node (lf 155653) (lf 954846693215076376) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 112155286831144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 9150612004428334268512) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 6272640667264605274138) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 1144016568389681163) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1103490771363348516) (lf 1744981) (lf 1744981)) (node (lf 141304358887615) (lf 891817192172601406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161207443) (lf 1008926172627337306) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 1035930175722225722) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869901) (lf 90169080578056) (lf 6241869901) (lf 6241869901)) (lf 3506477)) (node (node (lf 253975) (lf 981868287690801176) (lf 253975) (lf 253975)) (node (lf 125907840311491) (lf 1144040757645852736) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 7674611223571009454092) (lf 125909316706469) (lf 125909316706469)) (lf 3514795))) (node (node (node (lf 1204363) (lf 9060220968) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 981901273039798312) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 1103489669972656136) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 7305658340891777351716) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 136347495432199) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 1827015) (lf 1103490772168654896) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 7674737351848366751806) (lf 3252619) (lf 3252619))) (node (node (lf 954846693886673028) (lf 1117018059967332363) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 8043735281518988918842) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 7453277314084833198088) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 532511) (lf 9150503878454858579992) (lf 532511) (lf 532511)) (node (lf 56629748359235) (lf 8412697192288196706376) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846502) (lf 7305586274501646270484) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 1035922479140667403) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 7379517379178834346028) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 101164466003980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023655) (lf 114360215797796) (lf 2023655) (lf 2023655))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 7527172402059630149686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2039961) (lf 16443375696) (lf 2039961) (lf 2039961)) (node (lf 3162383) (lf 8191291228506517274698) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 1035911484024356888) (lf 1677910037) (lf 1677910037)) (node (lf 860289795624386718) (lf 918844280247222336) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070879) (lf 111059801817096) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 8486457149184428113996) (lf 14027399367) (lf 14027399367)) (node (lf 69826438291535) (lf 7453250299084138692628) (lf 69826438291535) (lf 69826438291535)) (lf 3416479))) (node (node (node (lf 1122439) (lf 1116992772475125814) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 954857684640202796) (lf 4228259887) (lf 4228259887)) (node (lf 15101206729) (lf 882786899080019988) (lf 15101206729) (lf 15101206729)) (node (lf 208915397443676) (lf 7453376411968333201450) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 663569) (lf 1026932871938015243) (lf 663569) (lf 663569)) (node (lf 9076626847213796245654) (lf 8265123229802647207990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 81372987424776) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490077)) (node (node (lf 120407194820755) (lf 8264961083723387158552) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 1008922871206674496) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7010456379322219577356) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 125905692565637) (lf 954863182198259752) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 9150566961834990714964) (lf 14698537163) (lf 14698537163)) (node (lf 17248936145) (lf 7305604289999667413014) (lf 17248936145) (lf 17248936145)) (lf 126452897726475)))) (node (node (node (node (lf 155659) (lf 1008889888475185176) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 136347495432232) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 9372063007504822370404) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 7305676349792728727578) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 112155286831115) (lf 1269899) (lf 1269899)) (node (lf 35737416572945) (lf 8412670155297269645356) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531274456545771588) (lf 1103475378334548006) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1153061708850118878) (lf 12752191550) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 7822320309438543102010) (lf 103916399583387) (lf 103916399583387)) (node (lf 794717) (lf 7305658325498614562824) (lf 794717) (lf 794717)) (lf 3309873)) (node (node (lf 4228112411) (lf 1116976278525181976) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 8265060189303468556360) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788124324) (lf 855785093665898508) (lf 134155788124324) (lf 134155788124324)) (lf 3506533))) (node (node (node (lf 1597587) (lf 119852807553035) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 1144030862041055272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 93469494558756) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 139647037456448) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 8412553067204515938358) (lf 12550824083) (lf 12550824083)) (node (lf 1630359) (lf 2007224) (lf 1630359) (lf 1630359)) (node (lf 3449251) (lf 8191246189211708604484) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 1144040757645852683) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705583) (lf 9371900854828492554298) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 891813890416492552) (lf 69825364451359) (lf 69825364451359)) (lf 3244351)) (node (node (lf 794649) (lf 8412670144302153367576) (lf 794649) (lf 794649)) (node (lf 12027736546106338197510) (lf 8412724213885960978504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040878283) (lf 7010456383720266088468) (lf 16040878283) (lf 16040878283)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 100064618348598) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 8264961094718503436332) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 1103490769752735756) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 12349390886) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 1117002667811340360) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 8486403093894271664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711852185) (lf 6124949611188743929864) (lf 16711852185) (lf 16711852185)) (lf 3293455)) (node (node (lf 101715094462613) (lf 774702703086764056) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019320927797406) (lf 1026930672914726976) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 12013887651) (lf 819749693805658152) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 9150566957436944203852) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538181550126) (lf 936849887495585812) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539325))) (node (node (node (lf 1122313) (lf 900822189115768890) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1116987273641459756) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103472078725873686) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 114360618450986) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 1008922871206674439) (lf 11879456905) (lf 11879456905)) (node (lf 12416630936) (lf 9150593966940080570422) (lf 12416630936) (lf 12416630936)) (node (lf 121510733373595) (lf 6272586614173472079880) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 981871590588432522) (lf 7379535382582227583000) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 1144030862041055296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 6272631652368769122316) (lf 1892579) (lf 1892579)) (lf 3359067)) (node (node (lf 1026915284114751620) (lf 1116992771199516712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150593983432754987092) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819088) (lf 855785094336987158) (lf 17181819088) (lf 17181819088)) (lf 837753097467133963)))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 1008916274136809512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990906280989769924) (lf 1103463281693196296) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023651) (lf 882806692369694746) (lf 2023651) (lf 2023651))) (node (node (lf 5167751181) (lf 116557561364544) (lf 5167751181) (lf 5167751181)) (node (lf 97318457409680) (lf 9150566939844758159404) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531274456545656852) (lf 882796794684669990) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 17249067257) (lf 13289062470) (lf 17249067257) (lf 17249067257))) (node (node (lf 5704458261) (lf 1026943867054456843) (lf 5704458261) (lf 5704458261)) (node (lf 855787295844221098) (lf 8486403096093294919738) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305051) (lf 6494019600652427411464) (lf 15101305051) (lf 15101305051)) (lf 3473717)) (node (node (lf 10671579287) (lf 8043681219631762702360) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 9371864833728054919240) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 1071957875780075532) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1026943867054456872) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 675616918174089228) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 882806693040783396) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 918844284475113544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669939732) (lf 918834384642506806) (lf 20669939732) (lf 20669939732)) (node (lf 1745097) (lf 909834885123358788) (lf 1745097) (lf 1745097)) (node (lf 3211529) (lf 122058944790596) (lf 3211529) (lf 3211529))) (node (node (lf 87421443301523) (lf 837753097467265048) (lf 87421443301523) (lf 87421443301523)) (node (lf 96114251522628260181950494) (lf 8486511182484352008250) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 7231979435594699227144) (lf 123710025195727) (lf 123710025195727)) (lf 3350935)) (node (node (lf 10625756967207314849808) (lf 8265123213309972791320) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 44535120453701) (lf 8486529204579442917448) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973761226) (lf 84672327663636) (lf 15973761226) (lf 15973761226)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 918834384642424843) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 837764092986343468) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 1103503963892465676) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 7674737338654227218470) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 1144024264971190283) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 8265060179407863906358) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711753881) (lf 7231754255613330292744) (lf 16711753881) (lf 16711753881)) (lf 3227927)) (node (node (lf 101715094446217) (lf 8043555118842196099096) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 954875276826345536) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 5682272791614206427148) (lf 123710025212113) (lf 123710025212113)) (lf 3293515)) (node (node (lf 6778298403) (lf 954857684640038952) (lf 6778298403) (lf 6778298403)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958063) (lf 107762072190996) (lf 1958063) (lf 1958063)) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 1008908577555300359) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 8043681230626878980140) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1103496267982045206) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 104465416306736) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 1026937272333533268) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475160) (lf 9371981917422762115126) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867210) (lf 7674539163777948139528) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457321)) (node (node (lf 221197) (lf 8264979098121896673304) (lf 221197) (lf 221197)) (node (lf 55530505183301) (lf 1144034160575987776) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7453223273088327909388) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 30239724216359) (lf 918836583665713192) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 9372062998708729348180) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181573296) (lf 7305793441184017317910) (lf 17181573296) (lf 17181573296)) (lf 83567178874891)))) (node (node (node (node (lf 1597573) (lf 1143997877296545816) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 954875276826345512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 1103473177297993736) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7453376403172240179226) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 123151745286155) (lf 112711552868493) (lf 112711552868493)) (node (lf 417827) (lf 9150611975841031946284) (lf 417827) (lf 417827)) (node (lf 9003002017000365523092) (lf 1103503965905731626) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 15973417070) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 1117015860944044043) (lf 117108257235077) (lf 117108257235077)) (node (lf 855786745484361882) (lf 8043699252721969889338) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 7674611221371986198536) (lf 15101305037) (lf 15101305037)) (lf 3408183)) (node (node (lf 14966579351) (lf 9150485864056349065240) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 8486457146985404858440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 108861046964236) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 1144039658134208552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 747674512212148236) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 7305793448880598712356) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 981894679258415176) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1026920777310011446) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 1103496271203270726) (lf 2040033) (lf 2040033)) (node (lf 3326217) (lf 111063962566726) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 954846689523728408) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866543) (lf 9371972912422530613306) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 7674728314962298044424) (lf 140202833862863) (lf 140202833862863)) (lf 3522881)) (node (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 1477220814650114056) (lf 9372062992111659581512) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315693645) (lf 90169885884436) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 73735) (lf 1008906381149601846) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 9150422824656682041388) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432137) (lf 1103472078591655956) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 7305703380186586021930) (lf 1007675) (lf 1007675))) (node (node (lf 139273) (lf 954875280517398604) (lf 139273) (lf 139273)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 8190984947447971807240) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195163)) (node (node (lf 828746454143238280) (lf 9371720692151699734552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13356277955) (lf 1035940071326974016) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 82472767504396) (lf 17248821457) (lf 17248821457)) (lf 3178833)) (node (node (lf 3020201989) (lf 1144008871808172072) (lf 3020201989) (lf 3020201989)) (node (lf 13893214411) (lf 9371981929517390020684) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 122055723565076) (lf 17114718439) (lf 17114718439)) (lf 109960223064075))) (node (node (node (lf 900803497552822404) (lf 1026922976333217803) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226795) (lf 9371846803936382615596) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 134702523695130) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902398014) (lf 7674737344151785357360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 954865381221597242) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 7231862342004387381256) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244331)) (node (node (lf 761877) (lf 9371783742546483036184) (lf 761877) (lf 761877)) (node (lf 97926681079912863791333380) (lf 1144037459110920256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603340847750594596) (lf 91268860657676) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3342687)) (node (node (lf 127005875298467) (lf 1026922976333217832) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344237589254090412032012) (lf 9150612001129799385178) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974899) (lf 111060741341206) (lf 974899) (lf 974899)) (lf 900803497686532120))))) (node (node (node (node (node (lf 286725) (lf 981868290710913048) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 116553870213160) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301387) (lf 9371972933313251541088) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 7305658335394219212826) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 1144016569262653498) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1103496268921569316) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310388927) (lf 909831590682116158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 1116994970222854202) (lf 105016045559963) (lf 105016045559963)) (node (lf 761947) (lf 6494001586253917896712) (lf 761947) (lf 761947)) (lf 3522861)) (node (node (lf 516127) (lf 1008889885857677336) (lf 516127) (lf 516127)) (node (lf 125908377182403) (lf 1144050653250650176) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370116) (lf 93467883945996) (lf 134155788370116) (lf 134155788370116)) (lf 3391845))) (node (node (node (lf 1335435) (lf 4295294987) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1008922871206674472) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 1103490769484300296) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 7453232293481722200100) (lf 2007253) (lf 2007253))) (node (node (lf 918828891648401546) (lf 136348502523968) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282388643) (lf 7527109351664846848054) (lf 12282388643) (lf 12282388643)) (node (lf 2023647) (lf 1103496269726875696) (lf 2023647) (lf 2023647)) (node (lf 3260675) (lf 108864402407486) (lf 3260675) (lf 3260675))) (node (node (lf 116558232961156) (lf 1144039658134208523) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 8265096210403906191418) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 7674638242969750470664) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 794655) (lf 9371864807339775852568) (lf 794655) (lf 794655)) (node (lf 56630151028807) (lf 8486484168583169130568) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108012517094375590) (lf 8191029990041315360788) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 1116987273641295883) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 7527091331768779194412) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 855760903269236748) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 1035937872303685643) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 7822320307239519846454) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101239497) (lf 16443490398) (lf 15101239497) (lf 15101239497)) (node (lf 3211535) (lf 114362765934666) (lf 3211535) (lf 3211535))) (node (node (lf 1677910025) (lf 1116976278524985368) (lf 1677910025) (lf 1677910025)) (node (lf 1144019321196298414) (lf 954873077803057216) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114587343) (lf 114358336749576) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 11476983971) (lf 9371972893730832941080) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 9150539935839179931724) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438291503) (lf 96766955749396) (lf 69826438291503) (lf 69826438291503)) (lf 3441021))) (node (node (node (lf 1237127) (lf 1144014370239397942) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 981879282807078956) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 1103492969312894996) (lf 14027399313) (lf 14027399313)) (node (lf 2105589) (lf 7674737340853250474026) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 1035940071326973963) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 8412697182392592056374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350227) (lf 828744803935240200) (lf 122610379350227) (lf 122610379350227)) (lf 3522845)) (node (node (lf 120409073901723) (lf 9150404799263056248856) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 1026937269984591936) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 7231817308207136849932) (lf 1876195) (lf 1876195)) (lf 3473749)) (node (node (lf 94569074278532) (lf 1008906378532012072) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 9371927890719907987540) (lf 14698504387) (lf 14698504387)) (node (lf 17248936113) (lf 7453178242589612261398) (lf 17248936113) (lf 17248936113)) (lf 83565568262155)))) (node (node (node (node (lf 286739) (lf 1008889885857349643) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 139646432968744) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 16443179131) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 7453250302382673575962) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 116553870213127) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 9150539918246993887276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531274456545771540) (lf 1103478676869480486) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1153061708850118846) (lf 909834889216999492) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 172051) (lf 1144034160575987723) (lf 172051) (lf 172051)) (node (lf 105015911276715) (lf 8043681238323460374586) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 7453232278088559411208) (lf 6241820749) (lf 6241820749)) (lf 3375413)) (node (node (lf 4228112407) (lf 1143997876692058136) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 8412634141893413404744) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 909828289194442764) (lf 1892455) (lf 1892455)) (lf 3539301))) (node (node (node (lf 1597603) (lf 123154362794024) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1008926169741606952) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 16442785800) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7305703376888051138596) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 139646432968715) (lf 253963) (lf 253963)) (node (lf 837769598262853778) (lf 8486340043499488362550) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023575) (lf 16443228222) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))) (node (node (lf 10256524826167014998022) (lf 1144050653250650123) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672799) (lf 8265123232001670463546) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913153249393756454942) (lf 936849886690279432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 794641) (lf 8486457120597125791768) (lf 794641) (lf 794641)) (node (lf 15503794375) (lf 8486511190180933402696) (lf 15503794375) (lf 15503794375)) (node (lf 16040878251) (lf 7231817312605183361044) (lf 16040878251) (lf 16040878251)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 100059853537291) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 8412535047308448284716) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 891789700288266252) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 104464745218086) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 1117002668079775816) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 9150485880549023481910) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950537) (lf 6272523563778688778248) (lf 16711950537) (lf 16711950537)) (lf 3326223)) (node (node (lf 10268893333) (lf 7379472332187444281368) (lf 10268893333) (lf 10268893333)) (node (lf 4362592305) (lf 1035937872303685696) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 7010429357724455305228) (lf 6510338129) (lf 6510338129)) (lf 3162443)) (node (node (lf 15235113123) (lf 94562295316520) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 9371927886321861476428) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 999900282278887444) (lf 1958119) (lf 1958119)) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 918836583665713163) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468967) (lf 1144008871808335916) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 134702523662358) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 909828291610361904) (lf 2007229) (lf 2007229))) (node (node (lf 14026940553) (lf 1008922873824018516) (lf 14026940553) (lf 14026940553)) (node (lf 16644513974) (lf 9371954895824997842998) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066955) (lf 7231817306008113594376) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 981886983952621706) (lf 7527109335172172431384) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1613893) (lf 1008926169741606976) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 828752500785184780) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 125355869642884) (lf 1144014369366392872) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710789) (lf 9371954912317672259668) (lf 59928551710789) (lf 59928551710789)) (node (lf 17181819056) (lf 882806692101259286) (lf 17181819056) (lf 17181819056)) (lf 837753102903230488)))) (node (node (node (node (lf 1138821) (lf 1116976279532273688) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1026930672914726952) (lf 1400875) (lf 1400875)) (node (lf 990906280989769868) (lf 1103464381204840456) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 909828290133966874) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 119852807749643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 9371927868729675431980) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1103492970520854566) (lf 14295916741) (lf 14295916741)) (node (lf 2105599) (lf 13557497930) (lf 2105599) (lf 2105599))) (node (node (lf 172037) (lf 1035951068658057312) (lf 172037) (lf 172037)) (node (lf 855787295844221082) (lf 9150485882748046737466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 7231889363602151653384) (lf 14832853205) (lf 14832853205)) (lf 3506485)) (node (node (lf 12819095707) (lf 8265042148516679974936) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 8043735289215570313288) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 104463000387596) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 837764092583575563) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1103466580496564236) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 891813892295540772) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 954873081225707592) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 954863182198341686) (lf 169328146415636) (lf 169328146415636)) (node (lf 2040021) (lf 1103496271069052996) (lf 2040021) (lf 2040021)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913))) (node (node (lf 10268893331) (lf 83567179005976) (lf 10268893331) (lf 10268893331)) (node (lf 105015911309487) (lf 9150593969139103825978) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 7674701293364533772296) (lf 140202833862875) (lf 140202833862875)) (lf 3375425)) (node (node (lf 1335331) (lf 8412697165899917639704) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9150611991234194735176) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761194) (lf 6125057704176870785044) (lf 15973761194) (lf 15973761194)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 954863182198259723) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123812) (lf 7379535393577343860780) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573325) (lf 999876091345354764) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410315284664) (lf 108862791794726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 1144024265844047944) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 8486421108292781178934) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867118911640) (lf 7305541231908302716936) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3277079)) (node (node (lf 10268876937) (lf 8264916047727113371672) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 981896874993221696) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 6272568601973985820684) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 3020234789) (lf 1008900880973791272) (lf 3020234789) (lf 3020234789)) (node (lf 12175202411205714526218) (lf 9371954907919625748556) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718439) (lf 108861583835156) (lf 17114718439) (lf 17114718439)) (lf 3539327))) (node (node (node (lf 684626317392527492) (lf 1008908580172857402) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243183) (lf 8265042159511796252716) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1103503964563554326) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 7305793455477668479024) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 1026937269984591883) (lf 5570207763) (lf 5570207763)) (node (lf 16644513944) (lf 9372062982216054931510) (lf 16644513944) (lf 16644513944)) (node (lf 999920078253867162) (lf 84671522357256) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522857)) (node (node (lf 761883) (lf 8412553050711841521688) (lf 761883) (lf 761883)) (node (lf 55531042054213) (lf 1026943867054456896) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520101) (lf 90169349013516) (lf 59930162520101) (lf 59930162520101)) (lf 3539291)) (node (node (lf 56628540153895) (lf 954865381221548072) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162573) (lf 8486511200076538052698) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007735) (lf 107762206408726) (lf 1007735) (lf 1007735)) (lf 83572212367384)))) (node (node (node (node (lf 1204359) (lf 94560953106443) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1008918473160097832) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 1103475376321282056) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7674737332057157451802) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 125351036977163) (lf 112711552835717) (lf 112711552835717)) (node (lf 417811) (lf 9371972904725949218860) (lf 417811) (lf 417811)) (node (lf 1827027) (lf 16443064362) (lf 1827027) (lf 1827027)) (node (lf 2105569) (lf 7305793463174249873470) (lf 2105569) (lf 2105569))) (node (node (lf 83572884127876) (lf 1144037459715145824) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 8265060181606887161914) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 7010555456314998652936) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 14966841503) (lf 9371846792941266337816) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 114358605185036) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 1144050653250650152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 765688910721662988) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 7674728330355460833316) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 1695889) (lf 1695889)) (node (lf 65425170161687) (lf 1035927976698970166) (lf 65425170161687) (lf 65425170161687)) (node (lf 1843353) (lf 16443293766) (lf 1843353) (lf 1843353)) (node (lf 3178765) (lf 114362497499206) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 981868287690604568) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866527) (lf 9150620990736868098106) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 8191237149027105013768) (lf 140202833862815) (lf 140202833862815)) (lf 3547567)) (node (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 8043735291414593568844) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 8781388850795878055956) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 188423) (lf 1008906378532012043) (lf 188423) (lf 188423)) (node (lf 846773498580074636) (lf 9371783753541599313964) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206733) (lf 738671711003901972) (lf 15101206733) (lf 15101206733)) (node (lf 1007725) (lf 96768432144426) (lf 1007725) (lf 1007725))) (node (node (lf 3288473609) (lf 981896874993221643) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 8412670160794827784246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 76974940848136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375389)) (node (node (lf 1269787) (lf 6863008534118911098904) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1117004865827602496) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 6051225687487578062860) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342673)) (node (node (lf 6778363941) (lf 837769590141796392) (lf 6778363941) (lf 6778363941)) (node (lf 120410282221763) (lf 9372062994310682837068) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 130851816718356) (lf 16040911055) (lf 16040911055)) (lf 112159246352395))) (node (node (node (lf 900803498022609030) (lf 1035930175722176523) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 134702523777060) (lf 1728659) (lf 1728659)) (node (lf 14093884496544365527102) (lf 108863462883376) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013707411) (lf 1144030862041055243) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 981886979388473402) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 7305649318299359805448) (lf 1810525) (lf 1810525)) (lf 3391789)) (node (node (lf 761869) (lf 900803493190172696) (lf 761869) (lf 761869)) (node (lf 97926681115943859833552900) (lf 1117018059967332416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1603336999258325028) (lf 828755799320117260) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408225)) (node (node (lf 127005875364007) (lf 1116994970222805032) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 9371972930014716657754) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007715) (lf 114359276273686) (lf 1007715) (lf 1007715)) (lf 918817895927611416))))) (node (node (node (node (node (lf 548869) (lf 981868287690473483) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 123151745286184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 9150621011627589025888) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 109960223064128) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 8043735273822407524396) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995624981) (lf 1103503965503078436) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310257855) (lf 936853188446388286) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161240211) (lf 1035947767908483083) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1144016568389730362) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321749) (lf 7010510420318724866056) (lf 6510321749) (lf 6510321749)) (lf 3178801)) (node (node (lf 778271) (lf 1026904284635594776) (lf 778271) (lf 778271)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370084) (lf 7305703363693911605260) (lf 134155788370084) (lf 134155788370084)) (lf 3424613))) (node (node (node (lf 1597579) (lf 109960223064104) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 1026937269984591912) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 1103492968507588616) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 918828891447050372) (lf 136347495432203) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 7822257256844736544822) (lf 12282388627) (lf 12282388627)) (node (lf 1826967) (lf 16443113520) (lf 1826967) (lf 1826967)) (node (lf 3293443) (lf 114361960628286) (lf 3293443) (lf 3293443))) (node (node (lf 116558434312324) (lf 1117019160485757030) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956087) (lf 8412670162993851039802) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 96766150443016) (lf 69825498701903) (lf 69825498701903)) (lf 3506491)) (node (node (lf 204817) (lf 8043735262827291246616) (lf 204817) (lf 204817)) (node (lf 12027628456416746422278) (lf 9150566955237920948296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720617126) (lf 82473304375316) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424627))) (node (node (node (lf 11074084997) (lf 837769590141796363) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 7822239236948668891180) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 1103489670241091596) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023607) (lf 7305703377987562766374) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 1035937874786959432) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503480342) (lf 8265042165009354391606) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950549) (lf 5460866824533992112136) (lf 16711950549) (lf 16711950549)) (node (lf 3244303) (lf 130856782774366) (lf 3244303) (lf 3244303))) (node (node (lf 1677893641) (lf 1143997876691861528) (lf 1677893641) (lf 1677893641)) (node (lf 1144019321196298398) (lf 981894675969933376) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587295) (lf 122054918258696) (lf 17114587295) (lf 17114587295)) (lf 3260743)) (node (node (lf 12013854883) (lf 9150620972045170425880) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 9371900864724097204300) (lf 13490512009) (lf 13490512009)) (node (lf 1648378493358686254) (lf 855785094202769428) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3473789))) (node (node (node (lf 1368199) (lf 102258876825611) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1008900880973955116) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 1103496267847827476) (lf 15101206673) (lf 15101206673)) (node (lf 2105565) (lf 108863060230186) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 1117004865827602443) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 9371927874227233570870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 7305586267904576503816) (lf 122610379350219) (lf 122610379350219)) (lf 3244321)) (node (node (lf 120409073868947) (lf 9371765728147973521432) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 1035944469373550656) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 125355869642914) (lf 1026920777309929512) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 8412724220483030745172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040730801) (lf 90170020102166) (lf 16040730801) (lf 16040730801)) (lf 774702701744422923)))) (node (node (node (node (lf 548883) (lf 1008889888743620632) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 918844280247222312) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 134703328747588) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7453277323980437848090) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 116557292929088) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 9371900847131911159852) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 134702523793446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708849987774) (lf 999906881764573252) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 204821) (lf 1144034161448697946) (lf 204821) (lf 204821)) (node (lf 105015911211163) (lf 8265042167208377647162) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 7674593206973476683784) (lf 761941) (lf 761941)) (lf 3391797)) (node (node (lf 6375596055) (lf 7527172385566955733016) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 8486421118188385828936) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 123151745089547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1117012562409111592) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7453277329477995986980) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 139647305891904) (lf 647199) (lf 647199)) (node (lf 3422855189) (lf 9150422830154240180278) (lf 3422855189) (lf 3422855189)) (node (lf 1108007568218308758) (lf 1103490773510832196) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 111063828348996) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856673923078) (lf 774702701744554008) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96111964126363120197550110) (lf 9371927876426256826426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357932668928030) (lf 999900281473581064) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309887)) (node (node (lf 794689) (lf 9150539907251877609496) (lf 794689) (lf 794689)) (node (lf 8486430125394151096454) (lf 9150593976835685220424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 7305604288900155785236) (lf 16040681643) (lf 16040681643)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 100064886784054) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1103492968776024076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924214) (lf 7305793449980110340134) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 1144024264971190279) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 9371846809433940754486) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101141145) (lf 6493884492663606050824) (lf 15101141145) (lf 15101141145)) (lf 3162391)) (node (node (lf 10268893321) (lf 7527046284777389129752) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 1117002666804314176) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321745) (lf 7305577262904345001996) (lf 6510321745) (lf 6510321745)) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 900814488306286632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 8412724216084984234060) (lf 14027399305) (lf 14027399305)) (node (lf 2089199) (lf 12349243412) (lf 2089199) (lf 2089199)) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 954865381221548043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600047) (lf 7527172396562072010796) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1103486372377247766) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 12349472816) (lf 1810621) (lf 1810621))) (node (node (lf 14027202705) (lf 1008922871206674443) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475160) (lf 9150611981338590085174) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 7305604282303086018568) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 981886983751221386) (lf 7822257240352062128152) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530236715075) (lf 1026940568519524416) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859779) (lf 7010501415318493364236) (lf 1859779) (lf 1859779)) (lf 3440987)) (node (node (lf 1368103) (lf 102258876825640) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973613744) (lf 936849887629803542) (lf 15973613744) (lf 15973613744)) (lf 83567178874887)))) (node (node (node (node (lf 1204357) (lf 1116976278524854283) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 1117002666804314152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 1103466580228128776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 12349292570) (lf 2023603) (lf 2023603))) (node (node (lf 95117487743109) (lf 119856096297024) (lf 95117487743109) (lf 95117487743109)) (node (lf 450611) (lf 8412724198492798189612) (lf 450611) (lf 450611)) (node (lf 14832804037) (lf 16443031590) (lf 14832804037) (lf 14832804037)) (node (lf 17249067233) (lf 13960151120) (lf 17249067233) (lf 17249067233))) (node (node (lf 696341) (lf 1035951066443415563) (lf 696341) (lf 696341)) (node (lf 855787295844155546) (lf 9371846811632964010042) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 7305676339897124077576) (lf 14832853197) (lf 14832853197)) (lf 3522869)) (node (node (lf 14966579355) (lf 8412616101106624823320) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 8265096218100487585864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 107761535320076) (lf 131407143526567) (lf 131407143526567)) (lf 3162479))) (node (node (node (lf 2483101701) (lf 94562295316491) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 1144037459110920232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 693631316683603980) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 909828290805055524) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 954873077803057163) (lf 1187975) (lf 1187975)) (node (lf 20669825044) (lf 981884780365217846) (lf 20669825044) (lf 20669825044)) (node (lf 1745049) (lf 999906877670932548) (lf 1745049) (lf 1745049)) (node (lf 3260681) (lf 7674755370644922777670) (lf 3260681) (lf 3260681))) (node (node (lf 12282175639) (lf 900803493189976088) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309471) (lf 9371954898024021098554) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114603743) (lf 104462731952136) (lf 17114603743) (lf 17114603743)) (lf 3408193)) (node (node (lf 2617548835) (lf 9150566928849641881624) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 9371972920119112007752) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 828752501322055700) (lf 15973564586) (lf 15973564586)) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 981884780365135883) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 7527109346167288709164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448525) (lf 16442818572) (lf 14027448525) (lf 14027448525)) (node (lf 1040507) (lf 114360350015526) (lf 1040507) (lf 1040507))) (node (node (lf 139277) (lf 954875280248963148) (lf 139277) (lf 139277)) (node (lf 135802102669479) (lf 9150503894947532996662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 12416393365) (lf 8412490000317058220056) (lf 12416393365) (lf 12416393365)) (node (lf 5033746499) (lf 1008918473160097856) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 828744804203675660) (lf 141302345490641) (lf 141302345490641)) (lf 3457357)) (node (node (lf 55528357437477) (lf 1026915279751708712) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 9150611993433217990732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 111060607123476) (lf 17114718415) (lf 17114718415)) (lf 83571943604235))) (node (node (node (lf 7379382255801213173892) (lf 1008908577555300363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 8412616112101741101100) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 16442900502) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 107763951239216) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 1035944469373550603) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 900822184887844922) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 6493992579054663139336) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162411)) (node (node (lf 6241345557) (lf 8486340027006813945880) (lf 6241345557) (lf 6241345557)) (node (lf 55530236715013) (lf 1035951066443415616) (lf 55530236715013) (lf 55530236715013)) (node (lf 59930162274341) (lf 8781388846397831544844) (lf 59930162274341) (lf 59930162274341)) (lf 3162463)) (node (node (lf 88858040197222780681601030) (lf 981886979388424232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 9150593986731289870426) (lf 59928551661581) (lf 59928551661581)) (node (lf 974947) (lf 7674737329858134196246) (lf 974947) (lf 974947)) (lf 900803497418096664)))) (node (node (node (node (lf 1335431) (lf 94567328481320) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 1026932871938015272) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 134702523547656) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 108861986488346) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 774698310208405636) (lf 126452897726528) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 9372062976718496792620) (lf 3959873587) (lf 3959873587)) (node (lf 1728711) (lf 1103486374122078256) (lf 1728711) (lf 1728711)) (node (lf 3195139) (lf 107764890763326) (lf 3195139) (lf 3195139))) (node (node (lf 954846693886673028) (lf 1144037459110920203) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685099180) (lf 9150503897146556252218) (lf 12685099180) (lf 12685099180)) (node (lf 1008927827197329612) (lf 7231916385199915925512) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3522871)) (node (node (lf 999903581552459926) (lf 7822338305145354944536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 9371900862525073948744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 828744804740546580) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))) (node (node (node (lf 2483200005) (lf 981879282806915083) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 6863008545114027376684) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 1103478675124649996) (lf 16040714439) (lf 16040714439)) (node (lf 2089207) (lf 7674737337554715590692) (lf 2089207) (lf 2089207))) (node (node (lf 1302667) (lf 1026930675263766600) (lf 1302667) (lf 1302667)) (node (lf 11437260579116744491030) (lf 1116992771199598646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2040009) (lf 1103496271471706186) (lf 2040009) (lf 2040009)) (node (lf 3195149) (lf 122059079008326) (lf 3195149) (lf 3195149))) (node (node (lf 6715326495144419672198) (lf 1008889885857480728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833775) (lf 9371981919621785370682) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070927) (lf 107761266884616) (lf 14967070927) (lf 14967070927)) (lf 3227973)) (node (node (lf 11476967587) (lf 9150593950447406153752) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 8265096220299510841420) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 91269397528596) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 319495) (lf 1026920777309929483) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 900814488306450476) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 134702523645972) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007709) (lf 12349423658) (lf 1007709) (lf 1007709))) (node (node (lf 5435957257) (lf 1008918473160097803) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 5682263782215928414216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391773)) (node (node (lf 6107389979) (lf 819738699360550936) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 1144026463994478656) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 6272586616372495335436) (lf 1859683) (lf 1859683)) (lf 3375445)) (node (node (lf 6778298373) (lf 100059853537320) (lf 6778298373) (lf 6778298373)) (node (lf 13758980291) (lf 8265123246295321624660) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 6272586621870053474326) (lf 16040911023) (lf 16040911023)) (lf 116557292929035))) (node (node (node (lf 1138699) (lf 1116994970222805003) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 101166076616740) (lf 14698569923) (lf 14698569923)) (node (lf 141304358953199) (lf 114361021104176) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14161191059) (lf 1008926172358901850) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 1008908577555349562) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321755) (lf 7453223270889304653832) (lf 6510321755) (lf 6510321755)) (lf 3440941)) (node (node (lf 1279072873453092876) (lf 918817891968090136) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907571876035) (lf 1144039658134208576) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568224772871192612) (lf 7305676342096147333132) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3440993)) (node (node (lf 819750800901554310) (lf 1144016568389681192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 9371981937213971415130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007699) (lf 7305649328194964455450) (lf 1007699) (lf 1007699)) (lf 954846692946640920))))))
set_option maxRecDepth 524288 in
private def p29082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1822352c7a30c11004635280108d431a84008469f8d3e00427a4c05f1e913d7607b805d1eb93f4e07280431eb13c5e0468f169e2318847884f0580a23c12784c08d1e110f9e04783e6814f022405340a38112028a2c3c6230b0d07fe03381fe840f019c103420380ce080a100c067040108160338204845702341154ee3811a3b8a1d7c069075d04fe032813e80ef018c03b407d80c601f2050c0890141027e044809e814b022405245858c4616122c5c6230b15162631185888937189424d407980c601e232ac6210ca93b460458ed082d7022c0b54169811605a20b7c08b02dd3bbe0238eee9d93019c7644f7d85063df27e8c56f005d1c0638987a10e013d1e06e8f469f9f15247e6c47909f13f2e2e786918d2a1a42397c7790e5d3c1e0238f0680eb011403a4fc988b6104a377c43708291a9e00886a70ddd3f1e079814302553f16015839e9f8706f40f446f98df2086a776c0491dd91b26031804700f102ce36480b29f8303bc21980d09edb03bc21a80d082933db404a4075829201d27dfc43f095d1d063a086b09f7b0a0c1a44f4984ce3d227ddc7430e9f1ef43a74fb9811a09c40684fb7852203427dac45d0be51a8e0c580830d453ece05e80cf0525001615d80048d4703dc15d86a29f6300cc04a4faf8d6a1bea7b4c0e70be53d3e23080d08d9b1b3405943338cea0cca096c05b028a04b23adc0b901960a4a361c54d0eb507e636180b283db07b40fc47a58f861e9430449dd864a27723cdc15702391ae602d820b006e01ba2e5c14501b60834130800488a71534229400d8cea172a002c05b0d721de437781f7001a00147a746b980b61ae436b8f688e5b1e6c3964f57802202cc7ab869e8e7f1eac39f4fad837e09623a4c7330e913db67b680b29f5701341248fa9837e0792362c6c501651d6e05984530eb61b0a7d3c2770bd53e9607382929ebf06f47af4fa38d6a1b0210bc2f9042d3d060338f409f4306547aa4f9f810a085a7cec325069d3e6e3e887238f861c8a7ccc6d30dcd3e5e073824f05253d4604480e7049e3d42353c7790d4d19363268f958cc61ebc3e187c09f271c4c379c7a10de53d061398f409f2318a4326476d8f861db27c7c2851f1b17042f647b18f661ec2365c6cb01653e2e327846d0a021ebc24687618f861d8239ac29905651c861a787350e413e2622e85f09f0f0a641584f85879217ca7c1c29f06520bf23e6c7cf0f9a3ce27c0c29905fa3dfe39087cf0f5a19327bec43701a13dee22085489ec703947b14f43817202fc7a14f7785323dda37cc0b31eae1be237bc7bb0ded1bb63d586ec8d6b1eac35a4f4780be08347a34f7980ba04b2351c05d0d453dde1588f2905f93dd63e787209ee70ac47b8cf370c991c2637c870905193d1e01a806e8d7f1ef435f4ee59e8e0a32357c6090cc63b943d1467b8d5e19ea375c6eb1edf1ef437c4f6d8d861eec35e4f6381123d8a363c6c701651d163d587449ed71aa41464f6980de000c09547098f7a1c227b3cf6701651c2e38580b28da71eac3694f678da61eac363470b8d921b5409546a381661b1c35186d302611aa6354870a9ecb02247a146cf8f761b3a7b1c043013d3d8602e803701b605147a2c06f01663d143584f5f84fe019c16781fe9e9709ec1a446e99e961ba27aec18902553d6e13f82e29eb3018c03a46db8f7a1b6a3a0c7bb0e813d5e3de86c49eab09d41a44f5381661b1c35186d302593d46026809e9e9f04ac0378f4d8d9e3d2e3dd86b083db1bbc05986a90d95079e0f3801903d905b6045816c9e9306ec0fb4f4781661c1c7a2c7bb0d853d0e025809e9e8306f40ff407b80c601ea79fc06704fe06f41004f3d817202ec1a44ed59daa192a76bc01b005a07921e5c04907951abe3e686af0f7f1efc33143478c523b5a1a2c34701960d1238fc6950baa1a32356c6ad0e3d3ca679487208393071c0e4861e9e7718ac3254f398c523cb278dcf1b0e413cde3d7870f8f861c3a355c7b10d561ce41a74f35850a0d3a799cefb005d1cd635787349e6318c433d47198f9e1c62797c5510ec21f0c3be4f2d8cae19ea795c7cd1e531f3c3864efd85661c463318efd0e213c9e22285ea9e4b145c3384f23852e07d416047638f661d8a790c6350d193c7e3b987830e4d3c763af876b8f9e1daa78dc7cf0f591e9e26e86090ede1ecc3d34f198f661c4278bc27b04553c5628b83e108253c4e2a887b10f661dfa788c6930ca93c3e318832705813c3600b802b07313c2e0e081bf06313c260df824704553c1e03180eb00e93c1607e811c8aaf0d8c2ab4f03863a0c62780c0690c860eba36ac79b0da93bfe33187871dfb1ecc3e24efb8382070c30f4ef98bd617cc13b8ef78882034277ac51b08291dde3dd87769de7146c20c4ef194d60c745824eef80c603ac03c475b8f761d6a2abc08f08720f9a2a9c5570aa619c2775c08f06ba3baa1dec43300d20ef41ad83ae8797018c07683cb00f13bb603180ed079601da775c40308620f9a774c663069e1f043e187369dcf136c331876b1dcb1f3c3df4ee3838a08aa770c64d0af61ebc3c2c7c30f093b7e33187010f421f1a76ec51b0ce13b6e32c852909c610a433b4ed989fe137276bc64d0cf23b563d68ed38f9e1f32768c10702d53b3e316864e9d9b11d423b802e9d97196c14f832305f53b260e28279040d) (q (ReplayFast.packedGroup 6 0x18a432b8083010e21f43c1884308ba1574290867709be170448383e120e5423682385050a1e241c84688f6a0db11cc24d42ff864a0bfa830c51120b21ebc830876d07f6245c823862320f5418639187e31256195c43e906d0f050fee82c87af0eda08ec3aa83fb11ee1b7c28380830102412a82dc5170c5215941f084f320b616ca462c5c10ced0fee3f1892b0106021c040908f20c2418c483851509360db41c5838f118a239422583faa11f13f427f8509120e2394846c47321170e3c24d5089826e421632384aea103191c170505b8b82148433b48a1852e0c9c161435f8c32161c2c2805506be0e6211dd05b0476143c47b423b8fc624ac314864f20b614444729081120e11cc31284fd0cc2020404287af0f5a1bf43918ed3210a19c443e884304760f844505087871e1622450d05b2102241c27e87e3125618a427985211e5a0d344505085a0b6142c34e8916a1070f841f950818a0a416a83fc7251e321cd283ec62520f71a74338507984463c0a83bc52109e941be2dd906ea0eb1d8c39250738b7a2484838c5650b6541be1f088e4a0db16fc421506b8a2e0f8427950698ad200ba833c6690bd5419648390638a4a137a830c083010e11ac23984e1120d417e3b7905d8ec6123282dc10b0106020482c87af0dbe05fa82cc7e31f2224aa82bc7b1091a17e432747e38d2a1f8a82ac5690ace00ba828c47309e53ede23c84f490fb020c042831d10f91f8e81b89170a6e1f8a430c28f1f6d1f8e2e787e30ede1ec4430868aa0930c7433847e38106021c3f1846b2092241c826c50509c1412623c87e2a05b140481647e3a09a23dc81b89170a6e411c3f1807f0a1e412448384f520a21164233863f0d1e1a2c0ca90538bb20342828d037122e411c29b855c90c3190431a88611d9e24a2827c5cf0d15413681b84b1122d0ff60438081088a1174472851107f9412e08b817ea09340dc48b8083010e40b425888f6a08f020c04384fd0a261464483902d11ed41167ba86dca08718342da5041844616d281fc77309bd40f633185f50c9d40ee3df82991eea0c0281cc223062540de0d788a0a06b173c2f550338b9e1a3243ec87d20630a64180502f886a119c068502d88da1382815c087085207e2814c01703c9409e28b84f8a04b098c1a6832ea047188c0f450218ad616ca80fc263069a1b2c397832e8e831d04038501d8086028280dc01d02d5406629f847909e5405e0c9810102d13f460c682bb02550fce23c85130a6213ca06cc0d9007a0fcc04a4f6b82d205b408384f29db33dac36b42f9845e3b6210dc26703760be415d821a9d870f3c03e4eb98ae23f4275bceb9084210ac75b4eb99d86107c75c50158c821a2a809c51b082540463e783988ddb10cc1d7421b8dda086a807c46d09b53d960738f64a01b01940cc80d0a01709d414950098c7e1a5c29b868e8bc317843454fd981d63f62803c5650b0940162e785b69fb301147ec50038bd219c2800c0cf08d13ffe0ce83429ffb14743384ffb86960a8c18c4ff9838615940f44ff784ea06747b64ef7833a3bda7fac353074d3fce2e880d09fe301541cc4f7d833201947be4fef8f9e0e7277bc2831ded3fb62b285b89fd70a6417d4fe99eee01ba7f3cf871e520bea7f2c02d03d13f8e158870f0e6e0d3a008cf790daa00427f0c43308d13f7e3588f469fbb094c3384f779eee1ac21adc35b07313f6e33485f29f333e647bc470981c21c227ecc1531eb13f567ea83429faf007c0f246e98dd23d223e4c43f06b60eba37dc1890f911bb637686fa9fab0a0c3454fc78c7e1a2a7e0c4630be53ec622d85f29f071a24141834a8e13097c3844f819dfe15fa7bbc6cf02593d86074840f01453cc61ad839c9db3097c0dc87098e1208623e7c36106be187a341c2830d060d2a3e5c6970c7e14dc34547c98d621b3c7bc47c78e321c321fcc3f90eb21f12376c6ed1e911f0e074809e85cb191c17342dd85ba185c17240f781ee04c2006c42f00190526040814883db017c0f6467b8cae19ea3e0c62d1f011ef60c18f60842f021410b44538842114a351c26b0d451eee0c18fc68f6701a47e0412d830604b22e5c1830b951eae0408fb08f43196c7bb479f8cb63e0a1a3c657068d1e7632b8f3080e7016c039406f80b601ba038c05b00e1138e32c84e289bf196426f44db8cb2136a0fbc05f03ed025604080948433021410c4161810605821d4c06107510f5604383d4874f01841d343ab80c20eaa098c05d026104be02e812e8257017409543d3810e0f4a10dc08504350f5e04383d68cef195c33b42fb8cb60bea270c65909c1137632c84dc8f2f196476c43018cb60c0217fc65b05fd0bf632d82fc8cf3195c33c467d8cae19f203ac06500e91e4e3d987928e3b1ecc38e47878f661e1a3c1c7c30f811d563e187548dfb1f0c37e46df8f861b7a350c7ab0d4107e63dd81f88e9b1eec3cb473d8f761d3239dc73d0e751ca639e87288e2f1cf438b47058e7a1c1237ac73d0de91b9639e86e48f031e0c3c047738f061dca3b3c7830ecd1d663c187588dc71e0c37147958f421e523abc7a10ead1d2e3d0874a8f131e843c446a58f9e1a923c7c7cf0f1d1cce399879e8ef71ccc3bd475d8e661d723bcc7790f391a7e3de869e8cc71f2c33147c58f92198a3e0c7c10cc51ea63e386628f471f1433146098f52) (ReplayFast.packedGroup 6 0xecc69f914b19c644d48a2912ca297055c24c84d4a28b060c26b80f302e23de467a86d109de1d3c8a28d428b4f18f42d343d39f760f4a8a4c3251e71451e00e8013023945161ab83d2a037031480d51438f5e450638782b0a27f07647c350bfa17e194266fc2bb0e15331e89e8cc702e6337a89ec17902e2332289dcf53096e1f5a89cc0631a6144de0318ce2a2473c44891513580ca018c67451338d324312898c3e9073d44be2bd85fd0f4544a60328063225144b603480631d7e0edc6a34fe38226124a723c2971fc5388e034806700c6342c711820f1c8d44ae85b82b0a253449c670806500c633960a18ce4a24f05140a38d9ea24b007400981229d8f032405b8f2508d1396672c8ebf0b1e3b1a891c0c7018a019c03282dd0c760b8c1518348a2431e042858550a23f0c9c3ce911d869e1cec3ea511b8412349a88cc065028a051c6d35117917a1fdc0d888868b4f01a403385d50b4d44562619115035206bc4055115913206ac3f8511384820a4a877c10f21dd44464318734a21f019c0328339221b0a8c173510b80ce018c6a28e570416390a788c6351e21442603480670ac61692432c66d10c9001e35b8747076e0e9c0038070a20f16bc2d885a0a04b061481251059e9a04ba0f6c26103d901de02180e500ed440e39f8750a20310fc1d750ff8d2a178287ec56b0b4143ee20590f986ba0f9a87bc6410d191d4e0e481fe86670f542e387790ea506260c8826f066503de0c480f68d9701740c786caa1eb11ec1b4861e87b3145c1ec9018a1e7039403c50f1872a01442c449ab821e045c4d550ef822e1ffa876c7af0f0a15e23d3c5050cb20a7c0af87a6a1d7175431e868aa1d311c4873c6470c3d43862dd90e0a1cb011403d48af8bf217ec45750e388f213cc43e84aea1c30dcc2bc50df86ea41ca244c603091215fa472c5651fda23942d950dd87c2105a86dc5630b0943663ac878a8fc7161c2c280550fc5435e2b2821d0b6910063d487570801435627f852509b5434e1bf838d005d3f1600b8fc4a1a316f40eb8289047d433e02780a68deb1e3437a8210a19b07d472550cb8ac60eb42d250c98a161932863ce5f1b2208c473750c58c72195238fc63d0e3d429e28d90a6a187077415a46098c1243063b3848a9b5317342f64d4b9b5205cc6a550bf8f5e1c3c39a50bd9f3206ca85dcf71056500960448015011a00940f4825aa17315ec85bc7890e2542d614b810f056542ce14b82b287430e8433150b18e223e1a857c7af0e1e3e1a853c08f0112117420a50578a0e1f143d1876720ad3846236848c9007043c08b8802915f1234454c2b310c71c5c3b44849802a00940f2414b806601ba094c14b0252212401180bf027e130c431832311512196811825a909f1ea43c485788253052c4248129115e2194192884e915f0c8c19488ae825304a40a583210cce18fc253868e9a9b158c30f489784b6221600a802503d1216632d87828587023c0469004829702fc0608343004604fc04482c30296429c0458e1085870224045814d910a3532094c849004602fc09f814d02a242bc01180bf027e0534852884910b218b414f8129018202fc0448343112e0c8c161888505fa1c8c38d50af82be02240458d6102f236a2856c6ad0f7142ae14c8efca153149426e50a5811e022c7e64869806601c47d187aa909321a4424505da0ba1e8a6d5c3fb0915358e2e785f09a9b36ac0bc8d62910b05c40b98d4c90d3008c05f8151027d21264348849017e03041a18089214a2214853c1731b1542960458e11110b06bc191832710f2402444250a384f2071410050a19e9a04aa84fc273213542765138a1b06e628420e5c1cb039a187a84dc1bd0401426621483570b1e0eaa84bc26b03221b1a84ac195061e05a2849c62f0cf142461388241211f06fc11547cd8f9a1eb2470d07d01a2022c18c48b1a11e22c41ba88e0a11f0de41b888be8e833e5476742c78e820e9a15fc2bf0bf60b1a2cac4a306ca1a2c2ca83aea11b0144091507d811a09ec0684f5380ba3d4a7d7cfaf1f3d41be0dd8f9ea0cb01540174da58d2e1a2a43ec43910f9368e6d284a31b453d9e0c18f67025d41660ca830f04f60d0a823c30f1e2d40de25884b90731028e07380a298cb3c6439c492b8ac215ea494c7630fa5248628c8670922f18ec483c6990ca9049e07d81688243049c00b8120847708ec49490370976245a47bc27b0695239613e8f0890fb0d8c1d743a18dca05fa1cbc39700360e82421c6990ce11f8e1ae839887fb0a5c38b82b087f71d9c3e2423b84761ebc82c423b8eda0fec49087e31256020c04383fd0cc216ec472823b208e145c832891684771c8c1fe83fb124216f4421887d0cc21db411d808720fa241c837908f11ee4234338811718c9423e1fe83fb12421c8c2de884310fa1894338908d8d3a40dc48b507d8fc624ac0418087205a418c47b907d122d0ff63f1892b0cae1e0c1fe8505120d0ff684689170d3a1db482387550e461f8c49586290a22143c1fe88e511ee3c541f0862508e20e442798ef50ce2148443e809f0c96039c3d685f11da62312846c50b0fc624ac32b8782a0e71d843c285790c06122a830c50d06f20ffa1fdc3fb122e1a7482c87af0eda0fec48b90470c4619c411d90590f5e1c8c3b683fb122e4184472908d208e1eb476987e31256))) (q (q (ReplayFast.packedGroup 6 0x82c7164d17816e004c36c8d168e9f15643a74d17823e33560bc8cd49a17004c7eb4cef818e02dc1494cd580d2366a129c0b70026027c0b8814701b600d4062806900ce019402c801d0496094c18e81691c3637fc7058e191c0a378c1aa86b901e6336435946a980c601a408f81790d5233522a7c54d0a9d1aa6031806900ca339c0c180f302863de436b86a9016e004c04f822d19de348468b4cef80c601a40328ce7030603cc0a18f790da23dbc0338d0b018a007413381bb1f3e0bdc0b48cee9a4302dc009809f045a019c03480631a16343c1228cfd1a42082413080e10519343e05b80130492027a66cc08503761a7a65dc013003e3f740f2479b8c32126a08fc11f1976018c00e80130f36338a65dc11f227122c603480631a8234fc1d98d4490270ecc68747d799b20ecc669477b9a3e0ecc692474f8ab619c23a1c3b111611b6622e80a0823f1b6408f8069225a01a44098dd48db3047c034912d023e0ed436c81571ba51b6608f83b5228e374a296c52d0ef61b6208fc3b1019202dc01080130fae047c1cc84990e860edc1d28dd88e870ec401080130732126489b43a5a06e11a208fccbb003a004c08f8dc9074a1f5c89b83e90856019c0328dd91b7e369c201840f1bae35440438357006603543a190991bb91d0e3a1874f07a937263eb8063076e338a228c6cd0eba11423ebccbb0fae44ea65dc0691b9232ec8ab4da38e2e0ada65dd139074a10ac6d183b10042004c6e48399081e100c033806500b2373c74a8df11c963644043818f01aa372c7378cbb02823aca6e5c0671c9601946f8802100260e642018e9500b2179c74d912504da42640a08ebe9b9312646e74da380d2018c6d1849919c237241db8dca9b473a5c8ac8063076e368c670515980d2455e6d18dc8a2ab187430b84aea2a73cdc1595151818e031434b834a99770374106826103f23d4c358800300dd32be65d83b9195d160685b8580a2970a141068e22a233085476547cd8f9a3e42887c31d02d1384601d814883db08240f648f39ee242ca46bc02100261894311839c916322c446b837311e537b6320910e8757140470843a5874a37b41d5510d9ee21cd2759c49922491f5e24c87d69bdb12c46d147d782ae449208fc49902ae047a1d2c3ab074a0ec4032911512323acc3eb89150c56192c3d7870f0ec244641da910d229613546f6880aa29712dc476848f2237181c1595119a2320eaa3ebceb307561f5c88cc063102634c23ebc3b100d2008400983b70fae44b424c9109073944360ab911a9d670eac6d18eb3074a12dc88d4875864a216c43a864722193ace1d5806900c63aca6edc5fb056536be38790b29a9f36bc0b98d4e875744ec1d283b1019202dc0338065226e0edc1da8dd91ba636fc6d38ddb0aaa1f8423483e90806103c6eb8d51084a0eac01980d5122a163c6eed1191bb94486106882ca237202c036882c9d3f12ec88a43a58a960e9474f91369d7f1d1c3a286d50d8e002c7bc4e9f8a963a7a759c8131a553a7e8a383a500c6055c6984df38ac6161a493d11b1a21206e0ab82f49027055c8a348058ac215e21d2d1511be6153c1d287d780ce01a472785c107624454032914b02ae20141da91531ca23ac42f385a70fae39da402d11500ce01a472785c100ca3af472a8df90bce169c73e87d781ba083413081450306001440a834710350e968a88df30a9e0e9403480651bf2019c72a8ebf222a01640ab80db028a204c40a87d71e7618ac3d687b71da61e042a884ff100a150440d8f390cee170c7b343a5a2a237cc2a783b1222a019c0328059076a454c8908e511d66055c06d8145124e20543eb858f074a3d9c75a8e9f068e1a2440d5121a2a237cc1d891152295249e8908926a2a7452c6fa51518a9e0ec406480b700ce44ec1da8dd91b7e374c2348403081e0fa46eb8d51010e10941ab803301aa45446ee833384da163c199515180ca369c0338dbf2233179c6e2820d04c2016488c81831e890f4e38782b687570d5c21280c9018a16342d3854909ae0f4c1d5513b80d237526f9cdf31b9d37b624c81451bd937ce1d8911500d237cc26a84992259448632891210f6d44b674883b51d2537ce25b8da3803a004c092454f80d244b42a78e929acf05e40b88d668a9f44ec1dc912d0762445403480650a9e368c8a581451be5453e31186709b47153c89d912d00ca051c0a28da28a9f44ec896844b089a153c034806700ca004c00f8e551bf23754079812d0da21b5435f86b70d723d1c7208e7d03ca08b412787ab1b35422e238851d211544263219108a29b18a433b4e4f8c8615ac2d447fd87c216ca2a7d13b077244b4224844b089a44540ab88150ffa19443d787ad0ec23b4c3eb810b088a031c05b806900ce019402c854f09261ffc312851d09323aac6f984191c9e3d9c74e8f3910361a5434486710be2451612882929ecf0aec1358f6699df05c4677513b80d244b40318d40a25b0edc224844b089a11141d89115019203140338063225a34c489a8d11227613540a091450a921a542f5901b0d1233d43518d36a2770edc031911507620ecc69f914b19c644b489a80c9018a44ec34a85490286451289dd115225a018c1db83b31a7e0ec489a914b19c603cc0338d11088a032406285eb0306050c89d914504d615243448d36a28b0edc03191150762) (ReplayFast.packedGroup 6 0x18c6848d1f1a7a0984070842b1ea50086064802107ce19b43a18d210aca356427882d30592187a020c0f307621b641a98041015e02ac7cc8f790dae1cbc3ee87d900c6349a3ecc06700c61f6468847dd80c634da3ecc0c9018a02dc031801d069a0aec81281b305ee152c0bc817102d211a42038cc88db303cc1d880c9016e018c68f8d33030603841a68f990366152c0bc8cd308d117a6002833308a215642a78141023e03cc033806300b217a436c842506ae01046848d1f1a6609840c180e119bd010602080f300ce018c02c81830fb234746828fd1057609ac368870b0d3e336406b81b71a26333c7d58cf68fb303cc03380630fb2341c13183a48fb303cc3ec46d980c6350a2f4c005066611442ac8141023e03cc033806300b2007c2f48d0d1a72060c1a980410db21a7c66c81b71a3233fc3ee904702e233c23eec24902f2335a3ecc1831a2d0e960c183a48faf07942c445e9800a0ccc22885590a9e050408f80f30bd11dee0c78d168bd3018c0c1877b0bd20384693477b80ce018c69382611a2117a62128f528ab317a404380630ab2101c6a145598ab20ec406480b700c611a43ee84c90e9e1f7c1b88c228bd302040318cdc8ab3020c0408085018a018c00e85591992333418581688ab3020c04380b700c6004c66a80a1080e33c2228c00506661564031854f0ef6060c0a0811f01e601642288d3b06a601042f487d90db2336434f81791a3606dc3eb8d0f1a0117a6031834d1a6a018c69d804106a6060c2ac80f300b21b6466c85e91a351b663688f7888a30014199855900c6153c3bd826101c2060c0a0811f01e602dc02c801d00260ecc20f82530db20d34699817119da425468a808502f211443eb83e901411b660708183217917a6031801d02e24254679454f8666047c2a788b08ab3019c03188131a11153e1d880c9016e018c61685e90a9e19bc2ac8ec708d2406c208913c8a9f018c616900319de0314031801d04a20c740b4913c8667349400283b5023e0ec406480b706661564234840d082235c2199cd25000a0ed408f81410762032405b8d570a9e1b6423483e911ae1b142038d790bce3abc75a842506ae0cca6bcc6c51ced235e1da8d710762153c06d88d71b4e1b5435b81790d7236248018cef049a35d236cc0210026132436c8d7108ba0e626b8c1791b2d1b6605b80130db1355e6928005076a047c1d884bd00ce355c0bc8d7a9aaf032405b846900ce103c7284d25800a0edc08f814100ce349472b8d5701b60edc01a80f322163fa26abc54f076e39fc1278cee9a4b0edc0bc8d9c9a43018c89e4cd3880e334a68bc261074b03847a941f38d2a19c20f8c11f021644a40318d3101b600141db8e9700d244b41d880c9016e008400981f11d2a100c1d241f1800a07c408f80671c963d1c73786b91c7201946f880f3006a01bc02c8087084a0d5c68b86d10f76060c6e481f30d8d345e0338e4b018e02dc02c8cd92226397a0f8c069225a07c408f80650d621b3c00283b71bde342e0c1855b81e63de20f8c11f00ca0ec446b80c9016e156c234840f03e205e46ab455b823e01942ad85590ce207c40bc81711aae33546f04cbb831e3de20f8c1f1023d1b1605b8013081e0282354cead07723af22a7c0f31975094e2a5854e83e303cc7bb400584a61aa408f814701b6031405b806900ce019400e801302f205c40f88e531bee366470e8183013e05a411682f7000a3d441228e3f1cca1ae40db82671f5d001600e80c502d20bdc03280691bee019c7298e7b0d8a3d1c10680050d623a8c37b909520de39920f8c06900ca37e403480671caa047c685817900d207c46cd4cbb9eee3d1a657c517082907c6062801d02d632ec12986a9023e02dc00980a1013e07c47a88245077201a46908d25081632bc7208e67010e082c68b4d25877201a47564d2180d2108420e8caf081613bc7554caf80d23aea0f8c183003a03140b482f7028e036c03486c5195e34840f8841d1d7532be36280b700260284062801d02d6145c0c1816905ee0ee40a380db00d2102c2778caf1cea3aac338820d0b9615342108005057207c474e91510fc1348604280871cc639e4187820d000a3a82362c069003a098413582671ce2425472d41f1816e004c04f822d030603cc0a380db006a01a402c81f90d8a1c2c3588f6f00de3d1c69081f11a1e3e7c72d4d0b82e201a470f4cbb84a6047c03486690cde32ec2ae81711a16387a68bc2670f79342e298901a9977094c685811f00d2359c685866f0cda19a4354811f1976345c2a7882d1a4a348268bc06902e23872685c6a900d2019c66a8d0b1b3235e42a78d172242361a6acc0c7018a0c141a14d1780ce01a46bc80c7016e20b4149820b049a35c2685c179023d335606280b7003a004c887809e84a7094c0c1806500d237e2129c6a9023e345c1298d0b1ab233526e4c6d301e61eec0f886a09ab3032405b83b108d201a42038411197a01a433890030bc63b04136814701b601a402c8ebb1cfa40ac7ef4d0b80d2019c72a425384a6047c03480671a1605e46bc4d0b84a61aa408f8d5900d208341058d0b1cfa09347204d0b80d2342c6778e2c9ab3051c06d803500d2019403786b10d9e05e46ac8da781e604b2129c0c9016e0ec468b84690d52047c207840704a5349606380b7228934868a580691c46)) (q (ReplayFast.packedGroup 6 0x3ace23586071d65447688e8678a33707541584eb39d66126a70cce190dfd466615183390629465e1518339062546560ea90dc9b7b19646de510f8d26443a6edcddb0bea180485d51939f22464677087af0c0a45028c7c5fb225546367028650a3170c843555189a16e24aa8c3c1dd03b227528c2c2730bd9460e0ee81d913b14606285850517ed3b8e0678ee2a2ff112c2a8517d8c360c4a8bdc2a31a2d45e65af809314d92f6e314862b17b545de2b481e10b0d45d625b898aa2e707545195171821e261a8b7c36d0216126a8b6d0b9056d45ae1518335062545a6288850b17a5459e285851117a9459628a847300aa014424d5163864e3ba28b0c2891dd1457e31082a30c76187a8aec5050a162f7a355c6ab0c95456e14285f0a2b33c4c7c84e47864e391a8abc5bd0f054306860878aa2a707740ec89cc979314042868bc8a0af045c82b51518f0e1ce26dec46d1b5536e608988ae9b6b36d46de858f1b71452e20285eaa28f180c2464faf82d63ebc18b48a99152124a4edc1d913b5451628687a8a2871e3c3d6513d8ac218ac770513b852e18cc35251398f061ebc79d50698b16161c1c99068a26f0c8479a51358a162fa2896c50b16c53e9e7d385f29a9b191c6a64f839f063b3a892c45d0ab9448622d85eaa23711742f5510f8c6a1a2a86cc3ff21b215fa885c1170a1e22ba879c04d014d43a60ee90dd852e0ac26d1cda30cc51f766f98e4f0bde1f747a04369805a006c1b450bd8d3217aa84cc0ef0525425e1fe8662a0df3b7c11e47d781261f143ac83fe86d30da41ae87d6a0c7143c2858511177d411e02680a0a07714445e250378f161e3438b8767203a0ad2815c28504a9349633187c50e2e1d9c692502584aa096402680a101d217ca80ec6070921406e190834ea02b10c421e85f09ff712040b384f49fd307644954fdf8e2a1c5c3b386630bfe12427eec3390c821a3a7ebd11b0921394e08b88ae87f70fec24948af915e394a7e8c11720b93f06186861e9f5f05ac7fd4cdf99be1a3a7cfc2a3066e0c4a7cccf031f2b0c4c0ca816a9f173bfc2bd4f83852e450a7bfc09d04b13de6321861e9eef06bc0d489ba9e6f090c2f84f219c0a193a771c0cd06953b562fc8f2c9d8f18fc30f4d338d2634ca760c0051195221e00288869d7f057c8184eb5832a0d22759c10b05653abe310869b0ce13ab60898f8a9d570bd463e4ea38c620c9c33c4ea18bee192a74ec8610be139f67948fea9cf7196c8554e79864a3e4478d8fea9cef1d9c3c54e758e6a3cdc7c846af819a1aba738c36906ba1612732c1cd037e161a72dc193020205aa729c64f0f5e38be38787611a4938b68a186509bb71e0c3d187af1e32376c3254e2387f6124270ec7670919386e31b85a09c333c6415b4e0b8e1a0ac2702c3d30f5d37fe01782ab1bef11f430f4df588fa04ec8424def8c3204ec0844de3827611f40844de18a4a1f323b7cf190edd210e31088429bbb006c0f44dd78d3a15726e8d0311e523e1a6e6c7211fd5372e8a98ece9b930e4c6d3c1e30b1136666e38dd10cea37326cbc7251e320aca6c3cf19216535e608b82b29ae318a47bf4d278c26349a6adc3250f41356631c861e9aaf045c15b4d3d8356261a69dc3cd02b534e608b8d358926218c15b48b5800a22d2699c6350d1d349e2b190e29a4b446c2464d238cb640ea1d0c1170741348632b86290c99347e7ca86508b2b12a42ca47c18cb61f02003c0df000d347602f90968fbf11143ef4d1b8a2e437268bc62521d1345627f906299971a747e0421784d2085a229c0e308a5071e0e38cca8bd3065c2f440af832e02ba164c0e70591344e193879c9a1f06747c147bb80ba1eea3d5c0d50f55343634a90ea9a13010c8794d078d263c82682c2791dc533fe28888de99ef020c042903099e7110413e80d099df33bc67f820d1c5d33be104820b1a4533b632b86591219337e30b831299b7077411e4cd9837a07fa66bc8d911be131c4734cd583ae16f44954cd384e60812667c029002e07a2665c2cb040533260de8202941f15942c348d78c3a0b8a458c441033a1a242a448138a823eda3f0c05102491f7e1db86a88fbb19142b185a08fb3045c5cc477b99ba1d0e0bc8ce28e5f0de41ba8a0e8dcf053c1e7807683ef06dc13581f68db3039480e46c588e613d2093c197024d032631480c88d5f0d2480a83428bd310ec27785488ab315bc1ef85b28a9f190c2d04451837a081a199c22304a90b261228261809e027a129c5bb0af107c6315856121da192a08fc2970d5d00862dd8ee0800b0084002811f04c207c4032825283e30ed403281f10d8a37d2130c0212269094e0bc8d5a83e301941db8dfc83db147424d41b38a0211b42454021804207c417a8021096a43bc08f40c99daa19da05bc1b703d90086199806700c6344425e8005023e0ccc01080b7083e050407980590986060c07182531ef21f8448c86d31ece3d4c373826103661aac32840b782f202dc03186c519b902de0318d44815f13bc0b54021866607c408f80050a9e11442f480210762032405b8469080e018c0bc8cdc8083183c30584ae804305042ac804101e6155426480af05921d0c01086230e9d0b260318407059210ac0bc8cda8593018c1648179199d0b26079806700c605e4665877b19b5008605b801301420082057c18300ce) (ReplayFast.packedGroup 6 0x4c60c78130a57703a421884070142006c1f352b98aca16d295bc5cf0bd94ad62e785b48d8b145436252b38ad641028aec507115d36be6d787d091db457431c88eca50318e4452515d803a004c324915d25021fc4443864709660bbc894c12322514ac61918eaca50345742608886a2bb06bc405503987a216ca80dc11721653bfe14b90529d5b0a6417e4e4f853e0b0248ec15d0f3d24661da8eb0922b0e2c2c248ff9dfe094a476c80b1d8213040d58814917b143c24948998cb60a6435248758e1e196c14c86a50f0613f4759480b9016246400284bf1179216e14f8323058120b62e790709017202c2e7885b122a18ac324864b0f721cec44c869500ce17b4142887505da20b243ad01b21ed202e42d89150c56019c032891d0c961eb4769880b0a421f3419088991a2621d2405c85b122a18ac00288bd0c92019c260880b05e620b2405c005117a12cc476806500d21304405908508f23ab447f485b80d2019c72785a70b8224741a383212072216c1938898a07301a403380650c8a4a3480fc61b05cd3f2618e90388d4f4104111917c83ef167491741b7836e1a9c0fb4d0b8286342a75bc5211d6d0cee34a833a9ecf14747e44ce58a1e4572199c31d06651c2e2898ce4858f195c940400d84de0032096c05f1ecd003e02e870a800f061480f4003828a001c1db86d5025a003c00182c6a55f011c79952ad8a061e8a955d1f70e3d4aa608b8734a54f0a64829c10f2175175e2eb90528a7714ec87f52a58a4a1e72951c04900f54a86044808f082d4a7e045808f09f14a7609d82e2a53748d46fb42d385a6187a94cc567070a161294bc58b0b0e159c1cc4dbd8a0236f294ac61b0c260b822cdc59b0c3d4a4e236849092bb0c944ae4349833a0d22948c19701a146c68d885070a1a2e2a947c43108d14a3632285a4a4af495c5c2528b8ad2161a944c2410be1472e32391caa50f462c8da42d985b2187a893c5d304e217c2672c5311f6d33868938ce519c14a1614c926ca50712f417a52818cb2196c597527f870a11d424d527d8b9a16d293dc5fb1e5949e610a8feaa4ef022c0468318a4eb0c848d7525f811e497a939c5490bd249c60ce8314a4df19a42f64a3f864e0c9451f526d864a0bf2935c0b501820a4a16fc2df236a0bd2934d23521cf11e48734fcf9f9e13da138c27104ee16d2933c5651be6173484885b4a4cb09c411551cf8172473a91fc5650b0e48fc931c0550b09474630d81c123a149860c98101027d40a60149028a4bf0d74017525d944a07d45f447318b921ccc398525b83ea286275bc4271d6d0d9e1b383e6a4b309fc10048a18c62228292bcb4106462bd2795cf2b1f0d49562b290710b7206fc9205253956e149455c46ed8dda44042f747c7a1ba1f1c45052518b9a41c221bc5f3086e17b2915c645246a187a90ed21d245548c61928aa293ff27b44ff83231419277691889dd13bd493e1448236a49b0754108524b83aa3e1a924cb69064a2ca2923c2e30206187a922ca2b036628c2921c49d094a3bea6fbc6471bed49062dc85d3045548fe2b285b91f52161a91ec1b3152148ee8d4864ca46b0a9491a521180ce031c9084f61809e3d8291cc2cd0c3d48de25684a10c3d10de21b8468a46b0a9c0175233886a11a2918c327065227ba917c28104012cf633b867d0c5e2cf41928b80a45b17e4245522b960a0ca455f4ea99a6239bc1068e4a88fb191c23e82a70c3d3a06740834d1d5148a629080c885cb22c42a4819b05c9489e84484d4a44b0c9417d5223864625ea910c2ad0f9d487e57d8329156948761938325155d04f609e9084a4371c743e9521981fa03fc30f521785d20b7a73ecf87064a39f290ac299052e2aa2857d0af1f2147868f08ea2905b20b442d90cd1229484e0fa8f0ea4230194062834905b91a16342861ea2db07748b6520f8c86168a906c5810561464e0ee9192a41726dc28189a2a41302ec05c834a91c3116423388e0a40f09d41a5520586721c7a901c327069d47f61bc91fca40314dc68651ff85d619528e4d1c90f7d477e8ef823ea3fb0dd45c8445f86f2117a19dc33b0bb21a3222fc3751711115622f845501a1463e8c7857a9f930e1c7e451fb8702126a8fcc5bd03ba1e8c8f2c7871e320adc158810b0c0a479424d51f78d2a175468685ed1fee17aa8fac6950d1947ce34a90f6a3e30de41ba8b8aa3df0bac78851ed851228924edc1dd13b508e60ee8289047147ae34c863723d30ba432a51e78bf21e5a8f2c36d0afd478e68991e19e56437270cc1dd1c3208f28efc7050f19477628384ff1729476e1ba81b2a3b3170468351d783ea164a8eac1d51429474e0ea8a1ea3a3161402a81e4a39f033423451cd8c7a1a328e5c47b0c3d47263b584dc9e5f3cbc0d951c78a420c8469951c5a1a616128e1c2cf062523de18c88f706294706144911ea377158c8dd51bf850207fa8dec2971df946ee1d6854ea3731374290868ea36f14846864f139e26193a8dac13705c946ce00c802d073135363118d4ca3632e1c2848b96a07b40f438b82b10c0217ec32650a988da42a28d7c289069d46b65fb846d17d51fde00287f6a357468418951a98c5218b43158af2a34f0c5418b808d23414696045808d062d468e2388ec6a3430aa4155802ea07b1ee481e45ad862616b430f519f8c4607ca8cecf2b0565)))) (q (q (q (ReplayFast.packedGroup 6 0x18bc3188b9b174a2b2c0d982e705461da45a6936d16251a8e3e8876103662e848ee8fe289cb26644c8899d132618bc33b89290365125e34c85eb26e637e434c85eb0ba217cc74f8621092e145c27283970c72150c50785650c3e21848e8421b8d3217cc6cd93770d46129c251821b0d720edc67446a39d3e1a642f585d10be6128c10d8d9b1bf21ae41db90bd0c421a8c69b8ef7033a0a4407384b519ba387c02987428d471a642f585cd0946086c35c83b71b3617cc7d386a3057634447338d308d47128c10d86b9076e34c434c85f30bd61734251821b1d3e17447d38d9b1bf21ae41db818301c6107c03090bd0c42399c688826b0d4633d40cb84b501a221840738cdd1c3e020402986c719c61b4c3dd46b99d3e1a642f58fa70be617346cd8df91a8a036c74b8e911df23bdc0cd81971d4e37f471081451d623d7436a86b702e636747cb8e430d72399c72b4eb185720aec6698e569d231a642f985eb0ba2366c85e862101720a4407384b51b3a387c02981791bb1366e251821b1b3634fc75883b51a8934fe1db83b31a7d366e34c85f30946086c3548e9707663a42354c0eb02b201f210dce9f0d3217ac2e88fa70be64de46a086a91bf242f410d8861096a37e406880e71b36188470f805302f2375270fce1f141e490c0f24e1f872e0e741ae8ef5195e15226fcc015004e4cf49a9421ba6f2350435486990bd617347d385f3033606740cb8df91c3e3a4c733821b1ca9399e31081c7092a0b5a10dc21b02e6366a10dcea51f2e39043ad82451cce082c10d53798d3217cc075807d02b23a4a9bbc0eb009201e29bad23f072d4dce7e683e10b5612d49b8c7e3072d07ae1ce802d03d5071e84f8a0f038e081c00c802d0739071e310863b0caa08040e380191fdd42f634c82c30b9e42f488785eb0aaa445280ec117203a3bf29b7c15f1ab53de62388f78a6db1cec7ce536b811e02340458317063619bc30e84f8a61f045c987536988da4d9e088848c91b7143c288850b11b6429c4785365821e376a9b1c51d071e4a829b0c62f11894d7e34a91209f9f030c05f808f01163f3a9aec269001d4d6e3a785f29acf023404582a31e05353e6b38d4ea6b3030405f8342a6af023c04685b8a6ab030c05f84bb0a914d4e25a839c920f18dc48350fd811a022c18e8316a10f3dd475645d58c7a175487e4fb188b619bc33483890832162c7a88fb09c0b07647028f909e6f19a42e78f3725691e6e28e838f0f36421a9a8c5110f054d3e285850f16494d36015847f204e4b84279534b863a091413a8319032a03429a4c66126094d1e282850f16454d16282850b16594d0e285850516d9087e18e9341043e46aa9a0c02f02ce469a99fc5650056088c15590411fda3c0c21e816707cd4cf6046808f1fd9369e1ca8da6a677088c18e833304b6039c05053398ad2078484353378a823f1a99ac29d021a0aca999c50b0f054cc6616933119853e8e7d187aaa6630edc65e532f837a07da996c78522834504302857ca65716ec8c7518785da32aa7f2c0551fca0e728b9d18722e62a5a994c60505614c9e0bc8c46a64b05e46205323822e26ba983c5bd260d4c8608b8b96a63f026c12e531d88160e7a87fc117173915162a290fea637045c5f54f318c4618947985319819a199421a8ef8a62f07744e141298c2219b493b8128878b0f14684531588ca17ca97bc56b0b694b460ec90aea3af18cc8eb50bd8b9e1a4c85e92f70bd9334e9688cd30bd94c4e7258df105763a2a7c9cf9324991e3e14b863303ea466c2c9878f0e194c462b585db0b6940ae10a902aa61f143c77e530d8646196c7744fe785323f9a985d0272613049c279530783ba463a982c1d9231d4c0e407930190164aaa94dd29b005d4bfe31f85470d1d42b6194862d1c9e42b47c85271832e49c2727c1f51c9d249e97f89271a054bfe97f820d041638c297fce27041e3922673c05b00ba018467352fd841234428c9c6290b7a464a97dc47325a94be631285150ce14bde8878ff71a0d440e292914c86f7144c0b5435586aa0f54881837aa5e30ca414f82fa815f088c18b83130c36041405785b8a4fb15ac93e40ff81f603fc27a501388ba404a5c1c5cd20412c0e0bc92f0957b2e0c5818329157901ce06a807290b718cc0fa885aa3cf1494769876b23ce19da97ac50f0f054bce0b88179186935960b881791ac94bc60b88d609b6735440b98db2a5df07640ea8a4c9af708346bd52e5806e4b92976c03700e10b5e102820105ae07222efc56525d908962ef82250b694bb61388f6ca5d7072c1154f6b832a0c3c7b552e989ae05aa1b0c36107354b9e0e58f16a5cb083c03743a986ae10941d45221802e4882971c29f05f94b860cb8168a5bf3ca417e4d5f810a020c6af52dd8b0607aa910c02b07353b0e016802b244109e60768ec2838b071413c81fea5b7011409152d981de0f1403c52d7a5ae2dec0d5898ca5af06bc0d489c0858b017402f82c4a5ab0f8481352d38a2614d427a52d1850208128c8c5151025463e8c885f7231d46468c8864a88a30a042284a579f0e295a967c41d089d07ae02a81eaa59b10ec1f352cb8ad6168a964d0150ba216ca963c3e509e54b162888d20a5873dd417e52c180aa497a3e3c6310f8d4afe2c78e92903f02340448257103d4af62128357074d073611581cd0b65) (ReplayFast.packedGroup 6 0xa3c11683eb190a32d47cb824100aa066c62886d7226221a21f5c0d9001a18941f586b5089e311c0bc87e118c1113e311805503d2007c31282410dae0e7c1f4800d045a066c3f08869186200d403886bb0eba113c0b88c34889f114c2278c530836065c03546b58c4a320461c817918b6049602981248d670d7498e40d981b20fae1278c8883ef012c09240d9816200e41b6800d0cd6189420c80d918a230e41dc824103361b5c03886bb0eba114c6299043088207dc62783e709de30d40b887e1186107de1f592ce81b300341168865007218840fb8c8501b21b0435a807102823aaa0fbc0390c4a066c03886b302f21afc3f080d918cd066e3128141028e42347104135a64a3882099cc5702f231a2058c5e70c1a322412085b480d7188c336829110c23ee40448896801b1884006881b001a18940358141024101ae643800d01f2188c6678c7d01f631ec06d8c6d01e21bec721400d8c42003417a8caa801b321c0358623199e03c43108141026a0604099815b05da0ae40068c5b18d600d409580db0daa1adc4328dfc801b0a3c01481350c22183c0998109032a182c3108c8700d6056c17682e70402163415c8197028203c401b80b10bce219400686b101b64bb2006c1810d9e1d340958c7918de003463a40b1805204d4308860f026604240ca860b0c42321c035815b05da0b9c15c819703020504078866b0cca189406d855d0336489c1d880b100e24284639419b83ee17aa058c1350c22183c0998109190e065c14883b1016104d609a860f051e007401188610f66182c332829103363efc2f54e4390ca4bb23d9c01d0046182c30787b31eda04d42574e218c420bd462f4cf5822e24ea64dc1d91469321e148801701be30b400b8079898201e2054c0a918211bde31082ed183d037e7ac8c2e8163188c66780b1006e33d2058c0df0c46333c00b822d18d237f435886bb0dee1d742298c8702f2314c12280a119360fa40dc844f016208626fec14700e1066e00e80230c2219943078ef90336065c0844cf5806a316a66ed0a3213e096a565c2f521012196565860d0c42330c2f38cab05ea055c634817910ca315a617c62105ea307a432c2450b691eae31091868daf00b400d8864812b035c04a40a98dae1de436886bf0cd608b41f48419082e02543d585e710fa02a40558c2f0b1a171a354c079002e0114684860b0c221aa4170909525e6317a565c3b115960ee461686a919552b2e1d88acb1a12337465c804f1e61337622293309597199422285eb076219ac311866d0c4a32e41cb8acb082a16bc12d4acb8cd6188c312839700aa10541ae839c8ef718dc2a9c5cd2595082e71c8e4b041634c2272cf03032a0c4a02bc6990c42015c25a84e50ce2154c31c8655098633d42f68cdd1bfa3884565877a92bb25744af477b82421dec3514e218c42015c27285530986366a70fd1d103cd37f60748411246533d685e805709ca1a6431085530c7219c426184a7093a195421a8e9f0bce03bc9198517080a4d542a48b830b663fdc0658ba519e937e630f830d0b713716236905f09b536fe19283271551139626184e500ae15546cdcd7b035606a45034d7b927e06bc49a4cf58c360b9c1754ce98a923f3c0684cdd8d3219542e985cd093a2e9631082d689cb015c34c86390caa18842728cdd0bda174c2e68ba499bb188407782730526090c93e8ba5893a0b5a272c0570d3218e432a8acb0aaa10d474f90bd09ca179c07792330986129c5d2875b0a923ee41f085b6974b090c2da85b705d6186c0478ff705cd2b2e0ac827889cb1a6431c865509ca264e26182ea8d473714671820d1b7d139634c86390bda24a402b8555086a3a7c85e849d094e2b2c23491cf01d2264c33786990c4217a427286a305ce4124589c10502d12b2e2e9843508c22b2c04592909597249c21a92d505ca186c1518f090b72101c4c9cdb30ef7264c3bd81791af5264e0bc8d8892531a6431c8655096a055c09048c7864e48c245ccae116560c8c5b54743a2a6282235cc5bf047919de13885d30bd9125e32b865b162d015e25d8056843716ec53741c78c7647a202bc21b0a42130c25a8057217a071c5d881ab1339071e34c85eb0b9a17040e38497132a2eb45d0862f08da140433b87d10ec24d9a24bc6990bd617342e091dd035626644c9862f08da19dc3e887610eda12340b88796838f2e5c0d5899080af12d40e3900704361a642f585cd0b82148485e8f152362015c46388d511722304459862f06f216ec33b90730fa1015e10d84b5038e3c548d885430d3217cc31c86550d52129c24e84c3200e17ac2e685d11f4e3a7c85e862101a2218407382d70d720bac0f384970cde3f342d583e524d2015c0858acb0e862d1452f8a01168624a45a54acb9322253449b898f132e24a60ea83791a691d0e3a181b123622e5c5098bab03aa47c469a4743836229d224bc6990c4219c42738121092e015c30d856f0ae2042401746b98bd213a442184e505d61a8e80f849689cb0c1479e44978c42187c8af82a52481071e34c85eb0ba23e9c2f98e9f217a37e40e38197096a034443080e7097617a42a48caf26e9071e25d84c30d3217ac7d385f306da086c2e685c1050a148485e84970c723dec458819b096a071c27286b90e8619dc3518b9703622d1235cc6b90e872ec40d88b508d73)) (q (ReplayFast.packedGroup 6 0x1f82758c229039d3aae14c82b4903713f43d1427f85c20b8c13f881a9d3f09fc10342538ac2094a748c6330581399e0ec8e309cbb150472bc47920d5390e3c991d69c631ea433187890e2e37f2715c97125f625b2710c5bd03ba1e143878dfda65215ea6fbca3f0c324b526c4c7d10e1e1c8c39a817124d936165b481c71301352e23991e49a73079c7d681e899cf3ae42dc4cdd93260bb2661c3cd072d32d683a8eac993b14248bf4c8f800a3b041a388d0883f107c0014c878bca19c263dc61b054e0a948e24c7985324832293c47307c24c2c24d44498892149c8ac49678aca28fc2c58d1b009a09244b34c758712162a637c62b1ee531ae0b4816f032e13ca397c72f143e4274397837114291cbe397909c935b045c08789ac98cf143c69c4c5fa45a193a629c5650b0e161402a8fa898a33f543474c4f86460ca45a84c4188620f9a2bcc7a30bfa15e261ac31d04464cfc7cc4c31a6123f32615c5cf185318fc8fa4c27a43a2bd2612c5b904b610f487d422b805a08ac13e85588b4307642d082b698470f848024c21897e12d43f14c1f8ae228fa60ec04700f5306e8ef857a9833196c32645a38b4649f260bc223063a096a60ac1d905323dca609c69d1db9248634e89209823283c02a900698172e0c93e8557220d243e2e692b29217174c7f9425386f2094a481c39103d90f2e37d83cb120618ac9808bf48df70f2c60887ca8797304431485fb0bee2fe41e58bfd1462076415887130f1215f42bd8c0b0b761a745d491211799168685b857c8797304c314862d15ce18ac5ff85631462188c487890b0c4e12f44dc85a1075a2ea4036869d1be6436c1e586fb1a61304e314862b17fe158c9074c118b9e18a431585cd17fd1bee16581fb1bee1bea605c37509622f9259fc06d1a6108ce0878efc845f08cc6c48d75045e361259dd22f0b690d8683883610b6521a603388689607143c08b911109251f5e2df87d695e716fc049851120dd1c0611b870105612af62e092b8955b08a4869900687970f2c78385f29557088c2dc4a6d805e15c41148a3f87c216e24b3c09f01d23c523e1c50f0a162faa2cfc66708261f0c20b41ff81c2167a0fbc1f703fe0c9c19489688467259c72e82331c61259e11a82311c552576027925e912f036c00140a5880e0292095c12b1e9a4b92434c1bd0df5219625f82f490370724100459f84ca1b1a250c151027e128425692388b3716642cf861e8b2f165c2cd46c38d16184c2d94423830e1b0a16cc42304de1b1a081c2a702060b622d1c56b0b5e168a3d9c0dd25c91b0e21086c28f57018c07580d08e9b021413486c68df71f3c83246f7a0fe3ab2373d1af18ca466a36bc9570d8316fc4d046a98b7a1aa235fcbf1115e302a354c5bb1509179e2dd894e89cb2c0c6a5444f94560c944fa441b96ca0c9459343c5957a2cfc1918af287832bc45bf8323167509161228abb06522c02122c327064a2aaa10bcabd064e0c94556412f895204ba102c2051482294c1948a6c840b28fc528832314b907fe0fb9223131907de4ae89668373487492b414f95720ca457f413586522572097c49f0c3d03ce25f80df89820bd2058c31d09c901e6006875a80eb045c5b4406b822e26c2021d235210100c6087811712a1003e34a92fe801b02c40068625001e0ae437b83c10c42003c15c82ed18be4c9400782b901621bdc148804300f1003e058822d001e019c018807501be30bc37b8c29182a05040718183025e056c60982cf02f203cc3dd8c2118221b44122824f1ede307460c81b9089e085c20d8421182e01ac0cb8c2a825f00340fb800f0cda337401886650151037e007803101621994148828f00f2006410080a98b9a17aa03cc07901bd01d6058829100ea053a018c00f01621834305866d051e179c01884ab0b42337410286e705aa307a018c00f01620a3c1e2803101524b6461640a98c161844310801903fe0b8417a8159185900c6033843300d60f0c14880a90d923d7c01881348153019c219806b078602c43368291051e1afc00c81ff059e00c402186a904b500c61e18031030202c41488c2f182a056c0a084bd025e012c02980a91fc11afe96c86f7059e307a1e2c5e7001e019c058860d0c161844336860f05220a3c2d0909f19ba428c1008205011200640da80df078a0b847fb84ae878b05640ab8c15184a339c60c8c1d182600fc04280f30f761b4434f835306ae308c06c8c2683ef18940fb41358c463f0a007c0b1001e306c1e28c8e801f003c09a80b1029f30bc09b86f6826b003c148807580ea053c1e28fd302690f1631086b4801f003c0588621078a0bd435f8c1102f2055c60946bf8c42003c1e286b582b20bd2359cc5102f2319a1e2c0b1001a182c308862505c61bdc620817918be0f060aa92da801f003c308860d049e09140e780b10cca0f042f583c518590f06058800d0bce30b403480890cd6010c68483c1005e0d8c20986d8801f091405886210d66179c35a82f5028230b464e8c77198632f47ec808504ce060c071841f001e31a235ac60b0c220b8c3d546b3816219942f58c2d079e3422007c0f3001d02c6655862105ea054463b80db0162188465582ed05ea0ae40a0818310ca4414976444f810a4d721f5c0d510d1066e3108eaa81b3013c31186250d6502c606d886501b202c400686230c4a) (ReplayFast.packedGroup 6 0x258c2618aea9b2f06bc0fe491d8c620ca433787cd0c9e14843d78fb70e4624720fec22d063a000c15e866108f219bc0fe8d9f1ca62ad20fec1fd1b2e2afc31c866923fd365e116831d00060af47c78fd509762e1490e8d969fab19bc7c78fb702ba000c0fe822d063a0af41a2908125ae0ca4318879f0e521f5433c85c102420bac6938f051b313e3e00181fd024208b418e82bd068a19bc840853105d64b5c1948d271b8e3c1608b89809ddb0d14177898b170a487469341fd845a0c7400182bd0532130c7768b85157e01d490e8d970a4207f26cbc00300ea2afc14c866f1f6e05746cb92e29ddb08b418e8003057a19bc23c8d9f22162ad26cfc62d0c9e44343d787ad1e0e1c8c76983290f3e41d43ce42bd8cde420433082bd160e2a8457d8631022e367c26188af1de1367e14b896920a63bc425d81ab15fd0af633082bd0cc2367c2618c31022e22bc764c1af16693916595910b1681367e0d48d89835e25ca15ec345097612f417782bd154e2abc6c388ae857b048414b8d871b3e371c15e832721762d026c3c117021e25ba618c1af1649165614f8d891a2507f68ce879c8393361c37040498cf23e3c1a74003896a01241ec866f063a12cc23c866d0cd2000c0e4854123222ce480b859521090726001831d1c564844336866f00920f740e4864708f24a7c7228c3112064204017923500860b8c08481fd1d6930c6337831d009211e41f08c309d07166c1714e4580060c74715866d0cde0124259864708f24204871827f0a862c4c96a4e2b896e0bd24d0c6690be617b4230890a80070bb418e86691c56012433783e1068a12cc23c930b09e613e40f684b70946405c7228ce103ee26847428deb1d0634a4207842501b6000c7434e4580ee3bb46574e2b8a824644628c63f0d1e06546284d279b8e050c6f549a1868a07dc6e381791b1507263238479054a072484082e2809312cc33484b500f611e418e866f20e612c425b80490936042c1fb92d71f221ebc387873511db2be4103c1af16390126103866f063a23b425b807b0cd212d4840907309320d741cd804905ea33844d089a5134625b4968893891db11e46188c6b2442126a351cb5f1cea2be21fbcb5d035e2f4a103c4b7040d09ae13582691c89081e03d83f7071e19a4337831d096a12cc839847909ae19b425882070a42150c25285650c3e0a5458986a325ae23b40d48b5c91db18a482946a392fe2694715905f1345081e337831d210212cc693866f1f6e3f5418e908107ee0e3c1c28395096611e43368207095e187c0829050840f19bc25883f709320c7484084b3096a01ec23c929f0c86191c47686a300520bbc1c782070b0e09349518ce11d5224e2351c385072a45dc01743f78cde12cc18e84b508f2126c25884b7210211e4336858b0b0a093478286130ac60bd4872827f19920a067548d9a80f70fdc35184b7200e0fdc3518499072a4a64334866f063a12d425990730cda420403d82f50c8e11e494f921124d248d42b1827e80f70c741a282ef00f633840fb8e8a840f3b2410382812571319e0e88c669807218c15a46a3863a0fdc1f486a30aca300a82fc3250f99300e33485870b0a09347c24b3988f21504409863f0d1e3b1c0ca8b128d7f420487146a38aca161c3f188e487ef16ec83283f7097a26ac33084bb09720c7433486a3115e2c9c8378e750d7d1a8e5f78b39213a2ed21fbd0650b7619a41fb906f0d46300c08b8b64980716ec08b8ba5835e2f9a351c5bb0cc21afc2dd831d20be39d42cbcc03035e2df21fbd06508f2130c09085bb13560fa425f83970c7219a432a8cdd1ba619a432a83e90cda0fdc3978d510db2094435185ed05022e941658596a13b0dc45815081894e405c7db43c1a2162fc2122c245078141de12185eca0cb0c74337866920c941d60ae9076a0cb12c425984b720ca4b5c839c541266e464431f90170bb6438a837c5cf266d419625a84b7096612c42dd90650c5241cc83785211f6e05742dd8f910f5e1c8c83a9285035625d283ac5bb1a7941ce59892a7137541be2dd86610f9a3e443db878120de45fc1928b4aa0df16ec3308b1122fe2cc2832cb7d180606c44e1505f964e442c59c50518c3601a41cd925f0382161a635cc6b09f1412e08c811b005d410e28093689b8b14046e24f798c4a3de21eec3dd269902be18e80aea067083c97e45a78b4e1c7a80fc50f20951bee2a586fa9fe71a548194fd98a3a47ea112c56d0449070e0e192dc80e700cc0394fd58a2a41422a2c63f0a89357e0408d5e9fa7018c9574b3da29a2cf27e1c43b24e51106153924685cb11041724fbf8b7643621d0c50f0741001e070800699b716f466d4e198b7a38622d3c5a723ed3e9e28090a89f2f1a64890452d8a5a156a24fc87d093e166c9074f3380a23cca750c04f06ba102c1cd48d78c2a235a64ec6510f5e1e143d88ddb22de15e23bfcc9d0efa1dfc3c287b11d4243827bfc71d0581393e3198e4e9ef70c447bf91a09ee7080484f928a83f73c9c2a841cf83f6073a7b7c50502be47227afc56123ad248631289209ebb1a7428d91249e9b0e3c86d4f3d9d3e3b2418948bd822e22f20f5c05503d53cc61cb839d009e3bd243ac1f106da3cec3d788750f5906160c381850f993c1e08b8b6a9dbf024c2888edf047d3c0e2ed90209df30e242c24edda052))) (q (q (ReplayFast.packedGroup 6 0x7f40f88b3701562fb20f8ce450cb6415c0d78b6a8303049c18e81fd1b3d049e09380df030207c421c81f10cde037c18e8003045a172c23c84f50a420c9425b82330a1606a44df42338cae19ec2fd81af046626fa21ccb79080312dc0d5898a83e319bc23c81f109e90f1e1e38ef083e30c7400180df0a4208b432b87c30b9607c4192867b0bf206bc7e88bea83e3195c3e187a31e320f1a0c0c1810c52000c32b90c8830319bc23c812709ea148440585430a7e4a7c20080c8824f0c7400184790cde4a7c0ae81810a4214fc2a1812709de05a400e84391842195c0f887830fa24534200c5c1080107c6314831d03fa000c337850b0a1e14440f88aff16c60a6425b9053130907c623c8ceb269e2c7424d908b06da35c406481f10b8240845994ceba2923e6c9424c21863a07f4610850b0a1e367c5f64c2188720c7406f81fd0006308472284b726ca25ea610c439063a07f467592d7096e3082675c31d03fa000c6758d9f896e4b5a675c65b05324c3c6cf4439863a037c0fe84390b4730240d78b8488730c740c081270a42405c0ae80df000608b40fe86690b4612dc2e58ceb1dda2de42858299087133ae19286571d5a1c943948f190cc605ec39a45a38cae1f0c3c187a30f7e1f4478c8f750b46172e6758b348b470f1c192927b24d90f1e03a873483030c740ae80df03fa000c3348181078e12cc26085a30f86365c32b84390532172c5944d9796822fcc055c65b0155168e18e83c7098212cc0ae81fd00064b5c690934f0b3601ea296c50b163910e632b87bf1eea3bf4987810f08724a144bc84b7165110e64c584b71b0910862858b34878f0c743368479202e12bc33790e30ad604bc589906b239e13cc2d1859d20cd072e3368e82830311e4337831d202e12bc06f81fd09ae19b421c818102c60f1c871856b025e0ab40e5927c878f0d1425984c107860f1c09082ef19c207dc7438dc71bd63a24210854d0a5935c65988b750b36301248ec91d157134965f58d1b896e26fa613cd1b155e309c7564d1b99d61e7c9588b8499d706bc7784b398a16348221cc4790cde13cc18e9017095e19b4589861f087201a423c866f253e16ac20049a18a162fb2200c6691671037e18e84bb03fa0c7400180df1342100418e84b518622bea200c4b513424d3c6758af9160e2bfc32b8401097e2bda675c4b51342045c9a78d250cae06bc59b49a18cd226825abcb5706e22d22200c37108960fec0bc8400934312d44d081c70532196c98790630f7e3bf47ba8ceb156a3c1c0b8879e99d7367c0b8928493430a6432d930f19d6268206fc4bf01bd33ae0878981035e26a24d0c2991dfa01ec28586a3835226a22e5cd871a49165603d8325269d0f767699092857b130c8ff40df897612d431c84790cde4a7c18e866d20d64b541f08543162605a488a861f002e15947f78d1b0496026c48585b68157143c08b90aa80f7143c8964003815612fc05584c1057a037c2988521063a07f4001807b07ee0f744bf810f0d450f76103905f0b290d8e7038e031bbe172c67542bd8156116c33485f304a20f8465740ab81560d8c06f8543000611e415e41fb80ee4a8c13c8418815702ac06f853100f6015c1fb40ab8156000c06f853106c60c742a1852103fa01ec23c831d0cd207ec15ec66f063a0f7494f83e118d6007400b839d1a3609444d041fb8cc20af45ed864f0f6e1e042ca80c920be17040fd8b1c8157000c06f866f063a148405581fd00f611e4336856b08fa439c635829507c20af42ca862920be42ec08b8b18967321842f6436381be19bc18e80ab03fa000c03d866d06c62ce423c83e10aca11f46354c21a2162daa59cc53107ee0af459c85310a4230842b18bdb0c9e1eb4769914918a306bc5ea4c2188f211f43f18c6a9673442c58c4595a2162f1a1b1c66f063a11e41b1802b0ace0f746108c6a86c7037c29891150cde02ac23c929f0cda0b842b2926885c3078c50742bda2162d4a06fc2bd08f219bc27980ab063a3edc80b908506c601a4323929f01be010c17082dd00322c4c0658595075a08022cac0df0156191c23c831d0cde3edc80b9085057a0b74871859d0b29166e6b892848b2b19a483b92f681bf0af40558479063a19bc7db9017210a191c06f84bf21c61dec165859481bf037c23c866f09e60f8418e8fb7202e4214323866921c6173493e859504862c4c2f882f5097a473a2cac66d0b360b9a1f9d10b144d0af618e866f1f6e07f43348fa11d6a0a0c2f6426d9e0e3e4403a41fd88f219bc33686690a824cdc59c85ab09e502ae18e866f0cd202ac2a08c51102502ae0018661063a08b415e81fd01560c8c19288b9022e22bc61384c309764b5a055c22d063a01ec00182bd053207f41a2866f2102135c33485950a961c2c1f98531097612f42ae815d05de04847568d271bd63a246e3872500d6060c29681790f6202ac6c58f9104da101c56b459583fa08b418e8003057a16546cf8d9715b624740d48beb1db3130c4d44d9f835e2fb22cac1fd0cc2165496b84c3022e06bc4578c088b2b07f4116831d00060af433781af0b2909b639187370e521f54392871d1e3243744508f0f1d460acc1a7855b04da082476c45958532198426b8d9f0b2a14840c38fb702ba4ac439287291e321c743ea82b311423a8c0a1842f0a59367e08b81a9115e) (ReplayFast.packedGroup 6 0x42fa1f5c3eb042501f629b831d007601f429fc53f15fd166e0d4897287130e24803453780760c74086807d00064d144578b2480fb06bc29b8003063a00ec9a2810d00f914de18e81af096e111e0d589688663231c58b426da46a00bc2b88d16821b1fbc0858003063a19bc086859b04da11c424d84b7096649fc1ca8447110e0cc4087895e888f043c3fa433188e248d468b8d4d20aa14dc0b680cd032e0ebc09e426d821a1fbc08b8ab50c8e000c08789811126223c2cd831d0cda09b423585650662161430f835d246a3724966855721110cc64728a0e84db0434087811713021fbc55a81370c8e269c0018b6102be00ec5b1859b26860c7433686690aca11f42c2816f0fe21df43d7826d0ce60cc4393877309ba1484827441d842a3fb2198c15f111a224414c8ead06020c84134877f0aa2038c0d2817906621cac39686d301661eec223841d1aa62d4c2058de484db192413647f18e461db475684dd06421dfe29085250d1e2daa2cdc117021a166c25b9171021a12dc4d3877f021e263496889348eff0434337810b096e11c424d803b000612cc407831d0cd218fc2e788a305861a2c30d856f0ae214842a384a702da042408789850fe21dfc017890312fd203e087897c8b37043400189a716ca2d840af8a0503b24b443d0880f16d504360d7810d096e269c01d80030b36045c0af8bde8b37045c4d380030076043425b8ce518420c842cd82990fde19a45ef8adb17da191c3478521144a194471687af03b21c8c3b68be70602137c613c21507a23fb2610cead0e4a30663d88650821b06bc08649c18b4e2662407c321185504364d382990fde042c01d8003063a19a44058117021e258c404880d135226cc40786470a0a057c08a810d0b36270498189bd0c563cec71687af0f6a1c8c3b687951d5a0c8434792ff21ee1484253816d0b82137460c860308de26ec60a81b70b2530663378471093619b41ca927f246a3b1c0849054934f00ec18e89a7096e3064087897298330c740d7891c9363043c4b549a7822e0c7448e803b18611fbe08b831d0fde247401d810f1b120c743f7891d007612dc618491d822e043c57d84b712d106b60d68f568fdf045c01d831d0fdd228e2e78f371dd616ca3f7c2b90f7e0c8419487ef096e30ac96b47ef864230ac45c47bf9d9e1ebc391817125c519ee21e83e684af022412b43f187e21612035c10f00d5172e2dd8e668b3b08742db45378c3637ba246c1a1056d10e610a927c87e341540f1858a878f45dc8e2432b822e36ba119d01b154107f632482ec807712f401d41cb9b0a2dc403a80d68087030491a8042834f045c55341a1822e2caa0a5c11701ad010e3238f5b0085052606a814a81bf043c08b89a68157043c782403b815600ec25d84b100060c740d480de824f1d841d540df81be060408b8d870b36057c4d340df81be26bc73a896e81bf143c45789b712f20eac14c815f0ebe3dd493640ab807612c425d8003063a19a4055850f022e22bc06f863f0a6e1a3c19081a9136e25e41d5815f1969037e0d489c8815702ac1909009035226c2055c1a9134e26bc4b789b102be14dc75687251e321ec4055873481af44441d540ab9e7634344d6403b896212ec001831d045a00ec25886690156442c5b0898116d62bec087863f0a6e1a3c14c815f0e6a0c8496f40ab896212ec3348b7116d206045c28ef1075618fc29b868f02be1d7c190908680770c74116865700762dc45b481811de2228c4c5850102be11b4821905d0ebe1da40d081a70ed63dd4372871709c21374756901f1d56109c19583f11c2100ee33986570c5202ac4c187ef130225a4280815f08da045c246905d0ebe1da4769876b1eea1b9438b84e109ba3b6c756901f1d5614ac19583f10076035c0a440ab821e072c886866100fb22bc57d4003863a08b400180df015601f409384b103fa072e0e582330a1e260457d8b69021e39d2119c6570f463c6469083c683972dac6cb898d0a1e4d92093c4bd015501f605584bd063a12c4385815d03fa01f409381a900d6166c6c3412780fa02ac25e831d03fa000c258870b02ba06a46ed850f1362166c4b7407d81be19bc18e80ab096212f425c870b202e14c40fe800308f2365c0938647210a438c17a807c8303043c991407d8242405c0e58b130172065416e859d1b3201f46709322824f04841a282ef243a371c99190171a4d02ae0558233045a0c7400180df024e2ce40c040ab846608b418e800301be02ac32381270302189c21c891d15fd10e690a8dbf087214fe0d484b712e510e660c817b0e6a1c340ba92c2846708b418e800301be02ac32381270302189c0fe8233166e485460c817b217508ce0558647063a07f400180df024e08b40c081af160e2b04285865b0e8106060fe85a303022de40f8c1a91a35060632b81af1de2142c14c8efd021e45d2093c0ab0c8e190c31380df063a000c116818103fa049c32b81fd0cde142c3df8f7503e219ec2908fb702ba48ec61341f18cae48ec90e41818156191c06f831d000607f432181270cae48540c0930f164906060558647063a485406f800303fa190c0938657261e02ac32380df063a000c0fe8643024e2fac5f48adb215a2892093c127166e2fb490a865b261d049e6cb81270cb63912093c50b247502ae06f831d03fa000c09381811b2e)) (q (ReplayFast.packedGroup 6 0x1a7e0d789948a9b001475c44978bb64aca181c5351b4905b628b83e10b6e0c0c3384131800a19642e788bb1806031a095c0931885048e2b792cc81e7150469940c78cb62bdc32d80f316161804063870f1af1031e32d8123161e125c0638b150d26197c39b877d025614842a884450b9e341c190915b069d04ae32d8497018e05b458a41238cb6031c25d8b1481e7196c06384b51629031e32d86010bea442c063905312d5031e32d84b7161501a632c8ee680cf0374095406583a23e0a031c11322190166697854d1a5900e6289907a803b14548364005800a06a40794005803a001443287f6803f135c1f34013810e020c6f240058982007406382e9000a3b044138013000a076445f81d101e6019c03280632066161c6f9861b0c26230c173862b2315004e00e80c705d23b0400282b90026007c09188c31e7618ac3d787b50f0a1c3c3ca82b11f0e181414a829b053a21ac6f688d10072283c0f280690b2201642c940698b8207c202cc0051bda230c033858f191e0c848da4039800a209c3ed806900ce019403180590026007c45f81e90efe39046818e271bce00e41a986a30d3e1b44098412380d2019c2b5928c818f001409180c70986232a3ffc65925590b7614b8dca83fb1a5c8e64123803a134c17640c783fa0072062c5bb0ac223fa00ec01d018a031c09187fe818f130406340c5818e0314260848321dd031606280c7003a0b72351c58f01910b7626084b9102a4574405401d828200740099129024712cc063c0c702160314760801d00261a8c45a82dd02451a8e00284b1096e445a16ec8af0a0e12f440540c780ca018c0ad8ce10fed031689184bf018e0314788834b000a354c42840f385ba227c0798013003e44240f440f381e6019c031820b10450b7607982dd00d2019c35142dd80ca03cc03388a506420b746b4884a914b1704079806900ce01946b8884b05ba235c4528689210922964528347115535c607980671ad343344114d5380ce019498948a5914a1a6407992810ca9221e3fe861920d503ce07988869a9b08a418c4d45844641e418b86110c360a8c0ce86710d06410269fc61f06224baa48cc7df1a8a246475e47df8fbe34fc6a04d4388ae11846744d279fbe0acc30086071c4534962e091e08ad315a40de85869a470d040074c038c7e0cec34a8c290bd617b4345833d1ed9225e75b8d431d8a3aec44b8dfa917b22f408b8c029a3702040438d6899e7187c276c4ed08760d9a16cc0e305b133ae18e8312996b3b3424d4c31a3964a6a610c61f17eb120423f802e96af36440bc8dce9367011c0f449a78fc204942c4495f955610f48204935809a07a248ec4670be1099e32b865b168108662dd8d22837706ec1338218877f0efc43e488f8ae208842da488d863a088c12c47f18a1e045c6d147ef811a33ca3bfc56103b215f23bbc6251ff91af632b90968d473a6c95f8e4a8a6f143c81d452f9cd636741188e7e85a748d416944dd8ad604ba037c03501b6051c037425f810a097c36344479fbe0aca200c085010235fa1f8cfbb25790fbe34a92b684670fc48bb90d283e3088c95c414b8b7a0a240eb8c1a81231054130841280fb01f45eb85bf153501f62de85bb150500f60ec9189227d00ee1f09020800700ec03e8003007a024418e814b166a460411981f117d508ce5fb815f0cd2120c08b92a9111e1c34575876b1eea191c3f841cb8c5e1494796403d807a052e0d78090807b000c01d8669063a14dc25a8ce5012208b401e8bf5165a28b45ef92a90e1a1c6442d8ae3038e06a44d9403d896a1fbc334815f007a2fa40a5810f1352071c56d92b10e4a289438e885a829719a44478adb012b071c351403d82be11b408b92a903461c3438a876b1eea1b8c3b3902d09ba4a1480f8491084e0fbc01e80950a5e1ddc35e409180fa00ec001831d0cde4d0c0a58aff16da2de40af84b516c612fc954811708da1c3438a876b0dc61d9c816901f09220f44048836d082e2d5a0a5c14b000601f43bf8b708297072c03e814b08022da20e5c14b096a06ac446414b845a0c74001807d090619a40a582330282071c0e58ef0846708cc3b48717022e1cd42234233822e0eaa0a5c14b123a08cc431c863075505b62e7910e820f05bc0b68e5b020e00ac06683af095d1e5e391876d05fa181c3cb48a3832e05b2407c7250ec60eaa3ddc46d0cb6417229bc07d0a6e08b43dd8ef100062dc40af803b16f2203c5c285cd25ee408410a83d120623c7c68a480f80fa14dc11687bb1de2000c5b8815f0076460432186690e3e0c8475687270bb61a2c810852107a240fa3ddc31d0a6e01f43dd803b1d911fd62b58f788f77203c3dd803b00fa000c29b81af17ee12dc3fa488fa1663ca4958480f8f7600ec03e80030a6e4604321831d1d9219a439a870d0ed63dd43f8815f035e2fda3f8cead250a06bc1908c0917ee46b48dc47bb807601f429b8117021e06bc69245378f7614dc01d87f1101e045c08784b5111b130c4c0480f901e12d406b8b62901f130c06b81ab096a26023f8c5370f7600ec3f881af09861fd639a815f0e1a3dd494292d703524c0a3f8c03b022e043c25a81af1db11eee01d831d0f7606bc3f7c4c30b351eee57f84c3088d14de01d80030a6e2db43bfc4c30356260a29bc1a90076000c261810d835e26ca03ec07d021a) (ReplayFast.packedGroup 6 0x9ec7f9421b8b7a086a181c63f0d7d01a6411806885a7173c29a83030fee3f2c30a8641256a4164969416183b2158414b913b1c1501a6034863505a62e545858b9902be28440ec81610f410b4e03482d307f21a542e48b490356071c4be45c98d2a06bc0d481c713290fe603482d30bc20fe42e4846d0df22d2c5a68ab1022e0a642b0863302be203c17e91c70f4d1be60af86c325621c9436dcf1920351b0e0d78ac68bc32bdc0d78b0e87f3001495593590e3d05861908ff280d301a40b08b4505760fc60d78b9682c3058416983f119ca0fe42e4cb4709f706bc5d043f9803211b427d85c9169e297c5a485bd26663dbc3d7852107f117262e485bd0bab06bc53a45c98b9243fc3dd45c988da00643d187b11e7606bc00c8bad236e3dba27dcb4b08bf06bc5d544458aee38b21f8c0690d2a10b41f880030ce110b600282c30b9e1a54305860d001a3fcc34592b5259217c40ce827b1e9d0fe66868f3b16990fc62e78695229609a21f6c5cf0f950b4e03482bb88ba06d634a903482c3442c58a4131838e265a091c0050d2a14ec8178e9c81e309ec0e680f125cd01a685e8068818f401409192b480d301a45c38b89161204ac00c8b91171a11b45c780c7158622cc34a85cf07de05842f540c78c56158414f80c680d300640348ba3172a2e9c22f85bb0a1a1e8c3d8876318bd01a60da85bb0a0604c400c82bb173a198c39482d3173634345c1871f24fa14841e88321042a01a430382fa85a7006489c42bb836a0de42e785bb0a061a5400c85eb088a09a41e883f884d300142e786950bd60fbc16186c30b663fdc3098ff2836b04c45cc8b4b176a06d40958bb2836b140c0da85cf08da140c34a8f3b0f5e1c8c3b0876d03660fb426d85210d16184c32092b522322b220dac5cf11821a541f785eb050a05849868ac882c3001432090f71fee1a2a098cb11161a2c2c1bc85bb1b7904ae2ea85571e0503c630a836709da1782063c6a50f5a3cea00cc0050cae196432d80c70262233c46a88d3175200643118565095a2e4c15d84730a2a2194078816702ca04ac1f183e509de4684017861f036a08a478092b91216034c0b08ceb14f6212c0498c55187a3114626819104d210ac37c4161800a195c0988019018e19645d480f102ce235425682bb0a2a1594239886502560f9401782292572174c31191a102ca0fc2095c00502ce14542b2847310ca3fb41149299005d03c600286570262031c00c86230cb22ea446a84ad057614542b2847310ca2e4c36284f9113e0f9453d91a101e20c6c95c8d0f05a6212c09540f1800a195c32c81311752031c46a8019095a0aec28a847309f20f8c1f286230aca21948d0861f1e021b1444f8a7b1726196c11485af10d600bc42580f1012630dc62c8c45189a10b413785c903161e6436d8160895b00142b283e10b7208a42568bf50726401a256c00507c215942dc822925aa029c1ab830b07260e0c9a042bb8262195c32c8ba908f204c432b8659175222945c980190aca188c06384fb09d213ac7f69251155608a41138311061e29ec4258d3f0126311431c86570cb204c45d485130cde00642b28623018e04bc91384ad159e3cf461982bb187513ee00c85650fc604c432b8659175222943378b93173e00642b28623018e2aac27d8a7b0126212c45583150556045c4d38d50915712946fc48a58262195c32c8ba908f200642b288a50fc604c432b80c70032188c5a88fed061641ec1eb48a58cae04c400c85650cb22ea43f184f8913f0c746a2465f87221df200cc657026219645d480190a2a2d442398bb70cbe2eec26383d68cbf197c32e8c9c90d71b140ce851508e613e43128227061a16c41f8d0e70695006609886570cb22ea423c8657026219645d48019173e2edc46a80c720d64b540b380a7015e0d5c50c81e7024a076408b8c5c86af001496a816520d60f8428b90131e2a11846a1890b044e16da053c00525aa059c83583e1061e339c2db8ef708c2026465740198262195c5cf8bb70cb22ea41cb8019014e11e41ab40a78262195c5c983790cb22ea4063866f07e213ac05386d1844645f455543f18262195c33780c70cbe180432e83170446045c53d8fdf21850d5e0988657173e2e4c1bc80c706ae02bc053ca7b01263124053804b022e318a1abc6570262303c5a88659175213cc1e8835707af06bc5d843578cae04c4063865f0bfa1a748248a7b012607747df40198262195c32c8ba908f2006402b83d680330e5c0988657173e2edc5c983790cb22ea4063886b0cde0d5c1f284eb07ae0fc400c86d10c3616c418c46d1981e031c8af86d124fa18dc7e046d18cae04c45678bb91d3e496c64943f1800a04c432b8b9311aa031c8d0907914f6029c0498c4887af0e5c0988657173e2edc5c98379181e031c5dd86d1177215ac93e86431f810d5e0028cb70cae04c432c8ba911aa031c5c184fb1966059c187842719ce16dc00d910119620d5c1f883d690d7195c09886591752031c27a8305061e210c93e8bbb0da22ee2432c39521e2126a428c0a7219e012c24d484b814e433c026858a904f145c1f08a3f1ed613da098c13110471a548374815973a47f45da480b800a2fd4963802e8fef144c29a86190c2613cc2d583028fb707744cb477d800a0e6c96a816714d91b4632e85fd21da3cea351c54d0c3d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc67d4033806a00cc6a84eb99a623a5c1db8e929d6f49641714e9f8de2084a64ec8d119393a768a1864a9d3714145f24e898a2229f2743c5110a0a2c6a741c50f0a0a2f82581c661051207545814a6d841e29b273fd28502e21cd22bcc64b0f5e1ec43c2857890b307443cd4177a56205dc42c4e6b8c061242716c10b1c590cee3cd838f2672078c00243318c5a0cc2007c003001e096e046808904b5003e001863f0a8a003c19d87f7263e0342722c171256138b61b6801c9c47142c28789a886630a5c1984e1183b24372705c1ab14cd34f60348b9e96eb3ddc69e8b748b33184c2cc491d8d3a247220fc0db083d381e22e8ef28da30c7436840c3817a030a5dbc069176d0d0634b8340991f159c6474d1b8106346a701c4751fb137fe287901c984b30942da4a6d80b63d120dbc05f036d0c261848a6c983716f460d47d78a221f5a46bc08911ad37ee1398f72932b02344ca45278a2e149a09ac2f70269234e9b588d29187196c85842398b7a08e210fd0fd043d030e06188c28bbf4cf42ef48c1a34a23026fcc69d2091093e6e591bf2375028e12780a29bdf143c89a4ded898249826f5c2971b491a0e0ca86828a8f151c7e34c2982ca0f1427b861d24e10f160b284f8842f085c1e245d78d2a4bfc2eb8c2897932f245e0850317c1317e2878c5e801f0cf40074de58a1e142c56d4ddf8a22142c50e4dcb8c86432a6e3c51116b136f6285850f17cd36be287850b1449111e14b811706f2111a6d2c50f022e22a26cfc47123f12c4e238851509e613e462685431625367631486789b331c3438c8f0e9b2f3e0c4f64d899f062b826bfc9dd0cf135e65fa8163204d35c618e8cb1996209522c1c69d1f6912563118583092935a604d8414972f160c5cb45d9867e17648f94d53871e16126a2cbf509e5350e2c18bb88abb12742ae4d3f8c46159423e4d3396a616fc5314b3ba1462cea683c86b11a21612674c5d121f1339e100922f230932de1e49006996b080491790d6937b06a40d789bc892b125430f4cb3832a3ef2658d04704b132764598d1698f7186c63d4c93983a4a8c2c54c8f8706161244fc58b0706227a63dd1d10b0d0b5e13982d68d1f118422b80d0868319041a0853d0d1d3196111832119d5318e289867098bf14445e04c59a2162a2a62ac61909e5313e23c85430279152605c80bd0a91313631284730c3d312619a833701a1310e001825a987b19942f9454f8b9a0eb42a747a78f4e17aa61dc517195e13cc04c8bf4986f095449a825898671164068454f8ad6153a618c45d1e62404a2ccc6190b3212ba610c69d2235300e31484ff0a4a3c4a5d0c5bf1dbd2e6e7c38c651f392e5e4598bb88d4f0c743534b0382fa08fa537c51114dd29ce2828a728f2f0ca4952852502be1e5c3e840d7969e06a44cd8b1509922e7487f8b0301ae0db440a8ba707c2404a563c50f0a162e5a562cfa702e20eaa53ac643181527061f285b2918f07149074331822e42ea0b6c16d156205b46278af682db0cc419188c7159d031e34a85cf018e3fca034c069096a05b22f0c1d72279150614b8c6e82db15045da816d10ea17842de831d14f121d60b68541176a01a400c84b1175e142c33187170fb629e48748acd0ff7190419c8ff28fb71a5418e92f90eee141a0b6c541176a1a54034816d0fb616f42dd8a790c6a2e423edcb1500322ebc28586630e2e44fc50b46f98b9e300a2f0c69500d21ddc97c85e10a0e086a2f0c69500d24be43bb8b8d0b7e29dc283c63f0a0d17262b0862b10e915062a084b700d115062a0869500d2265c2e4894d0bc216ec4c7863580061dda2f0d305126d17263fd89970b7a1f6c89e89c08a8305b429ac1a903562d22283c6950bc103c65a581b11755031e07880c682f705ec85f43f18a162c3a084c109120600ba181c5110a162e2a15dc541060505b62588069a17a05b45a283f100d205b45cc8b9d0a0e1ebc15d8019170e17249a845079d9e3cec5629205173505b637c86350c420fb429a888916961a5403480190a0e2d0c2d38b4d1402173c7f9816d06722d1c558846d02c1141e5a48507003216ec1bc811707f51be629a910b169d14d637c83ed0d2a41bc03486950a6a30842de81af14ea2e84990831d04461da48cb871721662b1a610c50f00321e8c3b181af174114d65d587d917460eac3b48717036242cc29a899697432e8499083aa800b001465a47ef800a1fba607c00518412fd60028bf4980700146014bb9800a30c2136c00504d92e3e0028f32955b00148254233800a08ca021c00500850f1e00283c694db00147bd49a7800a339a4cac005155925760028c7a9217001448548ff800a2572470c0052581235e002934a843f001410f48d5800a48aa469c005268123460029054919f001467448cb800a37fa461c0052631177e00285de918300148d545d7800a175a45fc00524bd22ee002926888ab001422a48b5800a2382459c005246922ae00291a0914b00148d3489f800a41a2435c00521a521860028fb89097001483e47f7800a21823e5c005205d1eee0028ef68f4f00147fb40d1800a0342017c005005d1e660028ecc8df30fb488586bf835e2eba2f0c5cf0446031c34545c98d2a086c2e782d30446410406386130d150fe62de83f88a6b071c56443f983ba1fc20e6c5cf07c2308c3fe81cd0c26) (ReplayFast.packedGroup 6 0x125c09186fb08721b5a091c69d0c820d042e782c302451b5e5108b2117b6305234bc0691725125e1f68b0680c70cc40bb8a0f1a423e443dc873b00c60a8c24b85a91e7a1b5a2d4cfc9226e0cca2cfc117056e15dc7eb449796a6045c7028a0280c70cc425e8f910f5e1c3c0314331866205dc3fd85110662125c2dd8f5b0af20db46ed810b003a4c1c6908a1f1a3d125e2dd8d21260a15e41bc8a2a866314442dd93050af20de424b83310af20db46ed810b003a4c1468f865913ed125e19889f4888f15ac46a40c78d2a031a198c65b1a3d048e2ec81230d15031e31292f9018d05de0bb9349066205dc2238cdf092d13163878e10892f192417681d9260a31f437584971eb63b6c2fb8db6892f1a546798aa50b3e0a646378ad4888f0cc40bb844719be2b62223c17706623e4469087af0dd61c3c70881771c0a4b4459685f6866316ec982817683fb125c0fe4177888e27843168a030c961ebc387872306624c1c479901b13a2286c7ad817713e50cc622389e10c5a280c32587af0e46283c36b88f306623d6c72289f2888f14442dd8447260e19241768d210af2376c1b6837906e6042c2d487410cb2196c6068019035e1a5c00e84c514591a5e4fa8a251456288c4e986970a2641222d4c10b141e19244f689e3109e007426285a910ea27a2223c44713bd1a4634892b4888f14442dd93070e82111c4e6865b140a3d6c4f74a8b86421a9a43ac10b260e44e40d7865b0cb2292c56d8f5b1515213e43a8ace8bef045c56845f5842a39e22bcc5790bee17d44274b2d9eb62a92223c5110b76111a54bcbcf0b7e2a5a545cb2d003a2c92457cf6b115e2a2a71fc1171bb535e62878e88895b4cf4256447b8c4211ea6b8c5711d6115b62398eba817f005c05f41cf8ada073a61dc56f1c7d04267018108884702e46b840b5816a30ea071c0e3084502fe05f8d7890171b04405480f822e203a184c08b0611235e07388d692b7294477f895a9ed700c42de89aa85af0b5c1734cdf83b23e0a057c223015e337a67cc62523450cc62dd8a1b06622782375c6eb19f2249a37dc5bb14422c845e381d90532045c6e890bb02ba057c38586fa9eb7088c99d8efd1db6005c00d801d133e186c3409078933f2aac4af83e680c718a44cf8f5b0226018c79081d913e53d6e58c92d11435267e4b692a9133d2c9e62f89ab1cea25d46dc8b269eaf0c847a7c5c10d4d3d2618688b49e8b16ec9624f3d9516045c7024e3597e236e44e248c78ad6231a67cc62d1ee1207e67c83b51c691bae70889268a8307642a046d7903e1baa360c08b011e13da2f3c6d70d82179a6a2c8bf1a8909fe09d827e99d3170481c4c9d8aca16e467492b8943f196454a4493892606cc06f4395943e0b9a1c2c395070a32720e7c2a5039d3cde31188ba9e672acc5528e7915b13ca659681b316493c7e91e8a889e23173c95c4f0586423faa781c10f129d309618e8223184905267d181489dfb4cec0278c169def14441ff4ef5832e0342465c643119529164e985bf1435287e85191c2889f113c50249278b7616f4522481f8b7616f44e846eb93ae16fc50f452d8a2214b2117c08d011208ba1f7c7f707dd08be1178927103d1a462b785cf0d2240120ddcf490dd606ea779c151095d3bb643e91010b6d1a1e343868902451a06058816a8c7b056449345db8d021aba051c04d014516a62b5863d0bb63bb478185570b513bb62ed81c525ed104605d828f04f632c412c84110be13b660eb8f8a818b0de40624cf38c36185c75a821d2569080e2b4820297a72fac1bc8bd283fb1a5c2ed92f721d607f410e8eec8b3f18f42b590eb19e63c0a22ac4551de912262cf92a109112f5e14183488c2b184c30a8ed9069120565eb88149d6b1a542e78eb51fe50e6e30c856f0736126a778cc410bd53bb629e83429dcf16d42db856f07cd3b7e4bc832312c93b6e99d804b182d3ad67ff868a99fb242c2da4b078d522c1a1a4ceb5069213d24e0c02f07ca269a357ccfd011a15344e0802e8d231a5496683e70d5e1a4276cc28304f616d2767c5610b252fbe5f78ebc9343143c4d04e9b8a1e3a6a766c50f0a0a2a1a765d2b11cc23b2a764c51509660aea063c6950b9e031c3454dbf86da149a5bdc5bb0cc5053e5bd8dbf029d3b164208ee49ce716ec2de8a7e9cc308540ae8df6960f2f642df8a9c94c316ec2de8a60853f2c1c14f8ac09b5714842e088869ab30c4c1a58c458626065418c47c990fa1f242d94bef805231aa233c4670be5122687a802e88f711ec6ac43dd87ba1d7a1fdc7a907f636ac3c48488845715bc1158e3e96f72cdc5bd832315d92e3631886791efe1f4a545ca8b0b7616f453e421b84362e342df8a7697af39845eb8bee95172a2c2df8bc0954f143c2828be2917322e490f8325064e2a9a52ec6570cb63114590809314b92f5e1b8837517ad39861b9837517891b062de86c096f306ac0d48b788463398473982311b293b064df81af13151a7e34f897c930b260c29289849d7b49042d94ebb805614541f28c6a931326f44c44e55a6ae2ee271fc3df0b7110ee21d85b69b5b0f8c80c4d65876a38fa6a7c4a50c3d331e6a78cc7076a35946a881731b59231e2e688c724f9105e28e84169a0317ac20285b299fb16d42db808f0a9933ee029839c880b101494743b3876a395201accfd1a02)) (q (ReplayFast.packedGroup 6 0x10b409ac6950b9e000c615854703e610441a14115807e0fb40c28115026a06bc01f83ed07b206140fe81150c4a14740d08321121e46a432587af0e1e07e45608e11141907e63e69253216a12dc4c2413583fa189428e81a10642243c8d4864b0f5e1c3c09a86ab050a0ccc0e88f83056e043c25b89628343088c61d831d0d4e3f2418b8c87061104d655c8e11140d045601f83ed07b2061408a8135035e2b0414f862d20a612dc4c6413595da053c59b81a117f1045611681f9035e3e443d687191da61ebc3878629058e07f49a18579266a04d416e8f83052e0b1485a811503a615d43d2828d22064a943cb846f18060cb443382d8851b12dc4c14135a4a62a843e681ab096e04d20fccf910f721cec3d7870f029e48543e68347056210bc0ec82ef069e0384132818705f20a3473c870710ee21cc0fc42ef95fe2ae45b681a182be1f020c2c3d907da00fc0fe857303420c74111890f004a30ec8d4864b0f721cec0c2865f05ba3e0c78381d1182e16a404e88aa830b46a432587ad1da61ebc3878185035e3394690864b0f721cec3d687191da61ebc3b0870f266a167c56d88ef17d23a8c4509203035217142e183a4830b0614177852522063d5c3e642ef8b3a2d8a0d0c3ed07b200fc177865f05ba068478383230f7d0bbe0018ce51a4211140d782ee888b3e443d7870f030a442c222459da0362ae2222c8b91bc22d8a177cf910f721cec3d787610e1e4854158844503a20bbc79443d987da07f401f8691032f0f8428b8fcf08f20f647e6906b032e1be420a809b119e242c2ce46f98bc61674347469187da07f401f85171f9e000c479465f9bca249a121c45d0d3a173493e85f1001a090c60943ed83fa00fc125c003182600342c141ad844635620c2cb6120362ada0b1d0a708ba1a7428d83e111e63c5420a804f0136094412585f11bee269c0b1890a807f07f401f8695030a1ddc18f82c30df106160fe803f12fe06140fe803f1cba33942b98069260e1d047c183ed0c5a06b21f6c6510f5e437c68f8659150d06b632887af0ec233942e785771e3e1a5431f868b0a423c9c789418587da00fe45789a5007e4c1c25b895a807f07f44d2851d115e26ec32587af0eda1c3c3d685730cae464c32f884f1a4200fc1c38f671d660f440c28f83052e15d4352418594964354524403f8c961ee439d884f1a42195c3d687191da61ebc387869105ba3e0c14b8e11266a00fc2ba81d30d4a0b140c288a11a26480c75181af031e10bc13280e11d8906165328a5f106e299c881846f08923784137818503591a4652581af1481197e28e8fcf08e612cc83586910a4215bc3e682050cbe0d5a4d2c9a51376464c4e9d10b13a3298c0d78a88939b148444348af8c5218b445749bb896226ea183d27d060e1fd24ddc1fd134a30842e080c90a423d724d2d30722162a3a4bfc5cf26bd15e668f85791b7e0b1a4a7c5171f9e029a493ce5315c123ce28b83e11e4a183c30684f3204e1ff40cb85d3121623b63478d68915f4c1c5284875a20633a486a40a787c22aac3688619014d213e282850b15211d067298a468df711cc348c7fd20d617de2e0922883fb1a440fe806303a23e0c56981af156507f6348806303a23e0c03181d1231e249c2fb8ad524fa07f448782151e6517de03181d118de3cec14c87af154a1c3c18e82b7124217da375c0630b76074481e46d7844632c2348c06303a24caa32dc3d121a9018e507806302562d6432d81af179d196e50780630cb612c462f465b8256283c031865b07da2f6232dc0630256283c7c887af0e1e196c15b91d31502000c4908e531781196e08b84b1178114ce1548d70892f0f4410a85b888731ebc38787231cfd01263d687b91da61cec024417b8faa3a8a095c12b02f610e424b452d896e271224bc1af0352018c50784b7137510e6258817a86f7000c4904341854616a2177ce7920563e720bdc17b0256018c50784bd05dd0cc68858adc85df442c5d242078666081c0068038840f0dec99d861b0036267a0bdca0f00c62dd41038a0f00c6317c4d58ddb141e018c62f817b06822c9c0918e34840f04845078063135619241778dce82f7283c0318c5f115d04ae0bd84b7025505ee50780630256371c4c3810f26ca16fc53490bf1eb62c02095ca0f00c6371c095417780060c7a095ce5316c9031e1bc849080c70cc421c93070256031c0318f5b14fe142c6ed84b71e0504ae03180c70b7a0cc47ad8a61096e05ea063c3310872018c06393050256196c6ef8d1e825714b424b85791c5a376a063c533066210e40318177018e1b5c28a86eb0c821bec10386410bb204ac7f98691064208547f587250f623cec0d78bd08df72be45aa812b1fe6057c5ad83211d5a3c6c79d46eb98a22d7a36bc0630c4a1aa41988bd50662018c25b81ab13491aa600181f2818f0c7c3548641018d14ce21c806306623e443d787230e1e18a44768e7f0532414c25b897e85b31a8416c44979d0e347c32c8b1a887312c4031417b8352253a031c06320c60cc47298b53035e2efa031c33102ee018c9838d790682143c0bd8b1886830a8c1bd4063866205dc507806306820a8c1bd8439260e376c08b8a7c86f7305c99d90791f920ccc46b8017032a05ac1bd895f0a660f8c62a44398ff62c1a1a0c3411bb6045c5e38b190cb644e49008bc28683) (ReplayFast.packedGroup 6 0x1ca473f40a39f0e2c5a038c31d04463eba019c0ed1ce200cc1f39007141e033c05e843d193a444c2f7403381da00cc2f785ab0b0e17343f880ed006617cc33386991fb617bc2d5858501c60e2c73885af0b9a028c069858700aa23042e08463185601c412c82ed1a1212dc14040718d8a14841c5847303a2214407580ff0cfa1f441a3885122d21c3c52e87831f0e01c207fd16701fe04fc0d78c08827f29748d48d9504623a9c32683f5150903fe8bc8d9481d705b40a782050372032429781af08962d7a071cc2b01da00cc2f78e710b5e17cc34c85ab0b0a161c7ed80551182034c1cc82ed1d160f34754898c81a7023c07680330bde16ac2c3858500aa39c479b40a381da00cc2f785ab0b0e161431184f10a86185c87380ed0066028c2f78e71185616ac2c385850fc616bc25b8499183a3f6c2c3858500aa23042f98699202e17bc2e68eed05e1028e07680330bde39c461585f30b56161c2c284630bd216bc7ed80551182199c06980ff0202161c2c285f30d323f6c81482ed04b234ec36c80a281a724542f986990b0e16141768ded00aa04940b48d3b01723d64051cce11d5235ea019ce71011e188c07584f1141e00cc86d856300aa23547a085cd241d01c652d85bf163d01660f181e1005d00ce50780eb09d6188c019824d04820532019ca0f01d600cc3ad902902d100ce0cf8a0f213e028c07584eb09e2118c61585e91ce203b404786231ff605943f08e1f07c61594803827101a21eac30f87e300aa034c4ca80e300661304175863b05e900ce1d8889f19c200cc02c880900e100ce67083b10065038e80383b10aca023c311813f02820efc250896300e200ce01986bb0eba3a5c2298e9880e334a46978cd11a5a09ac04080e2806700cc038419f941e074407584eb09e2118c61585e9050a39c4076808f0c4645940cf88ab1ff6087c468802f0b0a245430f81bf26ee3bb40fb86391c563ae20fbc1f70baa00645d08277835e2e2a0fbc01914be2e845a1419f941e067c126831e833f283c84880eb09d6188c0a6cc87257104e6309861b05ae4a52075c5650b0e159407586690cde10c47db40939a6a2a3c0498bc681d7139c2f2843d25f21f8c218808f01d60f1c3fb8139033d03ae27385e51ce24be43f182770146161402a88a518560a4c3ad80eb205201540478623029a130409fc8bb027d0536092808f098222ec1758ce103ee0532273ce710aca401c2da8055114a4242218c4ef09ce283c07685eb229e16bc126843088d3144c2778dd688c703b434e85eb0b5610f42c290f90b5e1a742f985870c4600e412685131bae13bc218c31f1c3e0c6a076c565200e03b423184b126e103b680383c9200e283c02a835d086243e42b2808f12fe03b479b8cd881db283c218900721f21594076862300aa023c1ae88ba81db401c1ae84310c46159450790f926e211cc27686c50a863c0423480ef01da03a406986390bbe06fc0f082ed1d52258c745826b1d26431c74c8e6f0856061c40e8ee48bbf30ac3118565200e283c21890f926e211cc27686c50a8618e4321835d1e0211a407780ed11c212dc07d810102ce0bc61788ea919c2251c4a28933128624c419481f9068d150e30f8efb020a2382276c431011e15942a18cb70f9611a40769007141e0154311843121f2023c1ae85650a861f2c45d8cb712fe015c9b885df09da129425b875305ea0a023a9c6230ea51f2e34e86770f95150e21890070a8643e23a1d1530e8607545344685828226f40d58b7684d31a543428268901f39cc54b46858b5e3bc220ec29902be1a1440783d1083a0c023b7c3791bfd1a1608b815f1d561dbc81641ad863a188c053856503e2088c6e48c3b118222ac1419079016206b476886849377075c4f549a78006400c12e4343817602e41a149a58f5e1eb43b68ed310e926364ee89fe930b143c49d497f817640024b1c05b00c234aa40fc81f1c65256e1c7858a924f4c5c4ac48f385122e8244fcd3b0b09010e1c6837f008621aa189d0a324b20c4a2b3c6230c32159c100427fa2ee00bc0f1889e8403191c459827f005d010e09d8579008608022bcc6470af1235e1f0923e918b0a9c6f148af8a2e0f846354877a11e33f2146c117051a3c741d548738c823fcc78883391e2d213e4629070892b22cc24a47fd8aca1ff23f8c1bd167515b623985150aca31342b6886511651f062c2858700aa2ee23dfcbb70a4a2e8a3cbc383072622ca3a0c11717e11c1e48585ea8df3142c51a4691822e28a232fc1171519154e322927d1a0a154a2ffc50b0a1e2a221fdc37507f5177649c8379127516760ee81d9125d15e6153929c8aeb143406245598006065c479446f85463f221fdc3fb0bfa17fc860857e888b38ec71e83b700690fbe15183391f910fb6282893c87b303bc619439d87b63122196cccf0fc10c8e97b85b90bba0d9a013c015004e0e7495043098d2a173c6b18ff30d16067434742f98c3a2ee212bc08d04ad0bbe1ef802e85b31e6435142c78ab216d4114802e858b00b46ee429f8b7a3b62146c15f1f4d07f61a38dab0f9907e6752858f1c9906862de81dd0cae1fc20bdcecb0ffa1ca42e0817a830b0f6c2db4115863a088c1998c171876022404e88ab11823b8c46b403f83fa00fc08a82c30d2a061418e8223015e401419e83db07dd06160fe8115007e))) (q (q (ReplayFast.packedGroup 6 0xea4048869d0a2e1a547e78665013202d41148bf525aa059c18884a504d50fd645d9208816b145c048869d0d2a3f3c33483e10132221c61482290bc602d44854091812202621e6d2ef139607744f342bd8c720af21e2c9db1476075454e408d8b3a023210fd173035e1d0a04cc51707c242946fb8c1f184616e42db83f502ca18642e9890b0d1e13cc04c821e875b26ec577409187c2145c048867106163f32048c5170c1e0f142798091075a32ba048c60f0a2e13cc1e28091075b115c23088610fde17b2048c3a90a2e3da404843a98a2e0c741d4914f004a029a1d4c69d0d2a253a1cec51309e641ac3f143138aca2aac0f081e3267e0f9401742e386da401a16dc03309020d22127cfb30eb621820b4cdb9132d03063158e9d0b2502be28d8eae812b02bc0b4809516c502be46380af17ce2b6c51280c1098a1c6a060cb6315b603045448a2517d2216c592829705b6484c1908bed08a63f22057c1690d322d8c56d80c11512289412781d121ba1c3438c82e317d202bc42d831d16490b8e0b486990c6e0af216dcbe924ba3a42127c1690d322b6c6f9925d19a6337472540af96c62fa451280c115122b6c319925d052e4374386871910b60b049098b25064202bc5f6416982d22f9c07b8adb17d601960328a0e82d32fac01f80f797d62d8c07b8b2502d217040c585cf17d9062e192834682d32fac5b180f7164a05a45f6818b17ce093c10a931117d218ac60a8a24849f2fac5b180f7164a05a45f6818b17ce1904478824f0b762efc2ec91f306120c841428dcc849f2fac5b180f7164a05a45f6818b17ce4c14512418ba572085450781d11f0e1c348f98f751e0905a607b8b2502d22f9c2fa92b882d303dc59283250f9a061c1a38f910f721cec1a788eb018210bc477826501c23b943d7870f227d03de0608a8911e201ec1f7822308de2fb41908f911a420d1c3dc85c10e7607c42db834f17ce0a142dd888d177e026c1ce40c196c6030456d80f717d618b4512864b0f5e1c3c8ca40f781ee289414480c115b608b44638203217a159492e8e4917da09c43ad83270696393207bcbe70b7a03dc03d8663144a075c06083fd15b503de32b80f68183030404ac699012903060608b2517d61fec5f68f9101822c940b487b50de62fac151834706422894144924d035207bc8da89a882d305a42de8be70b7e2efc5f580c1164a0ae4116807b0b8241c495c87fd07a208a45ef887317da18a47c887af0f721db439d91ed069e062426f84db02e2181c85d416997d60304592807b1a421fec5f640c18182289414481d5173603de85e8bec81832fac17b822d0aa62fa4315864b0f5e1c3c9258a24811b255c0ea894080e7146c031404381ee023472582b9079a0ec469880c1008636440398e5e81ef0234507933d0af2191c311804d11a20f1c76b88b3246e0b8a021c08d1b96283c99e81bf0086401a060c0c1026e02341e68ea9141e15e4259908d1ea22d5a060c08d267a191c4ae82e280e71ba4039408d941e0f341d881bd018216341d6824f0572258c0b4808b011a02240478d911a62397c74a8e931c2e03541d484250e8e1d1436a80f71be20b6c745818b0e9905a631180c10ac6283c0de824f08fa21ac86d40c1941e332484d80c1037a010c2c28a0f1992426c06081bd1e7e427c30d92950ace04ec0268051019648bc937831302d213921e6c3cd200d137614b8d9921650efe26e83be8a5f28448858a1686870d0c42544f198d219c2256d15119a911fe37a8cd4847f18ec90b407b89fa08fc03d8dbd007e1f0c421852f1b5e08fc03d8dbd1bca3844389878919aa231c6f7417b83a2283a03dc47f134208fc6f2906319ca01ec2b2817b095a4d3a23fd0631cba339211fc4fd047e210c3e184f10bfe11fc4d0919f0a9111fe27e823f10861f0c7c886290f5a3b4c23f85211e5a165427e823f10861f0c27885ff0a8615269838dbc8a8733948318673095911fe672906309fa08fc42187c307c241ac443860f0c3211fc2e086710b72209c1a385e30b2a10542098229009e234a278c5431b7a13f411f884309e21f0a2a1cce520c613f411f88430f86236c8cf89a11f221eb476989670aca28fc110905b07262fd2278d3491b5d08fe297807b09e237bc6d7828903aa08fc6de856119aa306c3c687170a8508fe2788def00f636bc0ea828920c63ec4563823f0de21ebc1098f3b00da1f0c48b82e91c4508fe6d7807b03aa0a2433086fd0e1e08fc2a1c179056d13c603d84f10a5f000c2ff44f19b5e19a4278822d063e0a8c3368ce50ac6439a278c6611b7a4c143e181c70352388a276c117021e2642273c10f12751286342898889330f6c377907089134aa4386876b1eea40b4613903088c72e040d489c7035e12f4603445591623f0c2db44538c3630ac18692b4887b11cc45744318d3a000c63143f582ce27021f1c5650a2e0f8423c84ad17dd0ad615a90370e2a15fc194c7671cd50bc62df87a285af195c8b14293822e2e52140c11715bd05ce0b98d90831309bc21781890cea1cc2135c02f0f9e1222118d1831472075454d421f995e11542a44205a08a407a0fbc5651771067e2b282230b16309451f8efc82db18c4160921b0f3905360fa919505123e4a09fc7610e1e4bd407fc50f0b3d03b60fa8f93232903ae1948e4e81c7314c95c40d38e2e) (ReplayFast.packedGroup 6 0xcd62bc857300d226748c990af1f0625344b58961063a11bc19a869e8b033ba44618663050a0744394927904a915e60ec854e89cf1e140ec914082230444273454f8af20fb62c089850a9e25042c08661128a463c046862507da251c27e8589128617244998df91b350fb62c083ed05a6142c49f43ed87da16022c4c9450b0219842a78941231e07440318581128a162449d856b0df60fb22c4c58109061434280807b1272420c49e45818b02162425a8cf48b0325142c0854f12821bac49c45898b12153c4a08581127216ec6ed84b5128916262a789410b0224e42dd893b0bba349a2c0c5811b3619a43328c128b0315e44a2854f12824c1c497910b0c6a24ea2bcc579097624fa2bcc54b1b35153e0b98d9a8a93218c859427fa67a09fa063c50d018d073602781cc814b03a405240fd81fa1f8229fc50125250cee9b1833a817f00a405f453d9de61352297c6671a0100de01b8a6c88bf14f4343439b8aca0e6a083c8a3020d10a63608d4486ab28041aa81af14250d5625d821a86270a8c1898c348437285c10d8a13085228641aa8a17085228647c887af1402086c5098019087227c418e817301e204fc4908a108853086c509817300d10d564e78173232603c210dc54b0a5e284c50081b1096e24da0edcbbb22162e7a0b4d10b161504c60788ab102e61b0a078cb4b0b1215e45cc853f14ee15245888bb701e20fa402781691746153c5da8f9101921ebc38787610eda403c3ec8429056e3f5c0ed835481e3117c564853f176e162400c821b0f061ebc7c88bb50b021a6407881308b032edc2c4853f0032086c3c187af1f222ed43d18f1909a2265c29f8a770af22e6408991d5056d05a62c4857917321524588804f0f7e2eac25d84bd02d22ed222fc5810a42117a2c4c5790a1e2e6222fcbb7064e15e45cc853f14ee0064287845f0436458450a445f9eba117a2c0cbb70a7e29dc8e08a148af32d2c258845e8a7f14fc5a544118ba6104229fc549162214fc5648a15176e0c9c14b890f1766484c38e85790e723cd22bcc223063a0ccc61b81d11a4a223a29fcb4b0af2152458882a3176a319429f45798a922c44151831d0c421a640d78bab015e318c103822320f23e7c2a9cccf02d515262a48b4b0a9f06a426189968a932edc5da8e750fb2043c25b89968a87000c0574335854618a432587b90e760c8419a8337068e0d3c2e082850d3a22d42f8453f976e1f342908b4b035e2eac18e8bb7068e1704314864b0f721cec1a782851eba247436b45398aca4cf455588e1035a4cfa298cc4908dd137e3228b830b9a15ac310877b0d32386c7cb86550596127a16dd27d043a17344478b830ad6243c2d390db016a1f8c435866705b629d224cc54500061a542e78ff30a8e10443fb8308892f3fcc89b83088903132c04a42138b9a15ac34c80a9042617b2171ca0f03a20b8c234caf3092e1f5a067c56524aa0da41f380cf017a033443b427f8626067a138cdd90772374a129cc8f04fd084e138909883ef053c0fb84bf166907de0fb854f029d07de599862b0c961ebc3c2853f012a053c0fb81d1042631d42408b3084272c74507825283ef192c3d7870f0a7e355c04a414f829e2cd40fb821180f6394c04a414f898608444fc8973029e07dc587806d192611a4681421183a2283c0a741f7829e05ec0a78a0f042212d459a84df166618ac32587af0e1e0ac414a814f03c2078c24c862310f207da108c4b5166a2c3c4fc849909be2ccc52c821105122bfa108c62b0c9629643da86f30422084c0f7806d15fe25cc315864b0f5e1c3c8cd8295250d137e25a8b350ca21ebc387814f0ac6283c0e884990c8a0ac414a8c4d09bd0cee28e833a89bf3d346054499896a2cd40a7806515510b061608a0e829f053c59a86510f5e126426f8b30893312644b98117096e025226fc48107a512660d48afe829f2bfc2cd8b31029e47ac5878b3113f22ccc25a8498898b07641448e211d3d12662b0809506ea045c2d0448986e616ec0ec85811c21053e4fc88c7029e2cca240c1d913f111a625f84c3161e30744fc897300da25cc04a81130242338a160c1d121b9094e1298b30829f2aa431981f5242a07646378b35098a1c6c3c882c11d9e0c848ec814e88cf32f41da8cb888b30bd475b43ad875a293a20ac1d9128904ae1f4812a87170e2c80343fd8a3641221ecc0d30cc50d7e239835e834f069c15b43a9a4c6161a1c1d0990bd509ae317911c82e70ea42b2869d02e6188c28d867104d609447a880e70b120e4c04f426b82e63d7422e869d0aca449c28d933d093209ac29c80d084d705cc70383a9052205cc1c183930aca188c28d869d0ce2117499e826b11560c7a1d4c58302e50e7628882f086af057c24441738aca05cc1ab8565073a09c40b9933d07521c2c0b283d908d10ea699e869d082a02f406684590e0d0e760b985650d3a4b241ce83a907fa105673883e687fb159499e862300721c2c0b2830b19f90ea634e8466873b05cc2b28357955648fa135c69d1bae15746a742279f664b220b9c5650b0a15942c384b90aca05cc29884b108f20e720b9c69d0aca19dc3118c9d21223c249ad40b5a4ce36a204cc1731c2d024632382de809f013c048869d0a2e1a547e7847906ad013e05a804f0a2e024434e86951f9e19a41f0809918521054113868e816b)) (q (ReplayFast.packedGroup 6 0xc7497c8891203e045c0e4417f835e0884079869305a603941028083010207dc18e820b0e2a1b8c80f809508aa1ddc67f817e84170b4c859901b08aa0252079c3a101e503961d080e501e722b407981af123d03ce10283a111060c7420c822081cb081411082d301ca07dc42e833901e503961108693040a082c433884703620392105c2210d26188418e9049041606bc426420ba33213a47ee420587420884105820504b6131c48f425b84b61156169810f09962032102c20b0106020422a82d3040a025222ac3a10106020410288fc84170e840d784d70442020c040820b19ee1c9c37183b9a03e06ac44884cb0fe50e861dc80030442020c040869925f222441d08867040b081467b4445810e02042dd8379228a10fe3ab8ef687430ee4110862100061a64792888b25f2224432b8083010209fc44e85bb07410ee60d782210c42020c04083b911361a6c289904910ce33dc39386e3203e131c44843b98cae088403f83b9063a029c13f841911be244c2dd85110106021c04087a90cc61d5c37283ff02fe0db41bc810b003a025220cc5131d5d0ee611083b9097607da1dcc083010a0bfc39386e30e4a3c641108083010206a480f83b902e6120440643b984420ee448984d110210ee689f882f069b12ec110c8a7044206bc48d4221869a0ee448482d3125a195c0b98923010602041d082210b7a21121dcc8a7010602041dc87750dca06a440b84c9203e23e21dcc083010e40b41a6c4b111f1093e742834d1cd9039e073824e86c73c648ca882481cb071c3f540d180fe034415c8083010a357c70480e501ce0b4416783628433020c04288d9043221ba1cdccf710cd0e160ce88ce868740b43ba86e505df020480f425ba0fe33da110c0830102407c1d086dd1eea33dc43f804f11ce16ec13f89228417225445682d31135065e324810682771a542e78545104630ac2a38ee70a0e0d0a09ac73504d1041e00a84b1096e041a08ec73d07a9046e35f8b4e8233189400a87db0269041e2d5803f16e902660d78a32811f3eb412e4053802a00fa022c02d0ae2088409d4035888a00d41dc8d64802b12dc00b82a7002a011408e4051811e0bba022c0150c4a014c028804b008a14744d38418808b12d400a805100c6046c25885aa802b11c425880991206005425a84b722ca046200ac015002e186c23880991206155c2d9843f0036191c2598c0b075d005600b80990c36369c2388903003612c425b84b5002a04ec083824104920154023849b0966199c02292c907cd01160e8861b05460a9c0b785b30b82065c03480450a42455416684e4832f0a8c153816f198d04ee2da867b0b71041e04c8471096212dc4818106802b005c1518099002a0a9c152861b0c8e000c28a8b13189e00746d6916511fe1fdc12e4099802e0a9415380030132096c0178e03096212dc083c4b50231026600b861b26ae005c04c9007020d01160228458820f0a940f44099802e0a94153838503d1011632880c90f5e1c3c05140178c8e000c68b87f50ae215942b78045096212cc09d809924ee41e41f7822308de31147768017005e11546fa4017802e45940b54099827612d425984b71a2e1fd432381970a2a041c7fc804d05ea02620cbc13b096601142588d170ade15942b887f50c8e000c2388625093619c402a839b032e041c4628025005d04ee25a84b70fea191c00184710c4a096c105813b0d45065e72e8196841712d425b8045096211c4481811980c616aa022c7f5023212dc25884b5023a0144022804b0416310a22cc17d03562eba08cc1190fea12d409d4455800611c4312845924ee41e4111845502ce253c00e86a300aa3d6a22cc19d1e963d5461b420b85ea428c1058d9a804700ac00b80230052188c5cb413b82760a9c014864708b22b2a2e4ca0b035e28d22d5cb791d81167e31187971a8506d60da90070a8a208c87c882c836b4cf42ec8d230d1e06d214fc561053d16760de8934838307040df86811e15166e8b981ab0119165685b88048b1314340ec82b58b760de415a45798cc2463a2b3c73503ed0826104894b035e2552104c1a91c1505b614b91e3064e447c104816c8a3f3e1c0fb44df89be231a134c26909ff12ec0f9449986da319a0f9c1f312ea05cc134442da0e20d1401941f383e625ec4bc8f910f5e195c09f896f096209a60fb81af12d107ce4bc826912ea15e49838949000618fc3f6932b12da126421681f284d325e460c8268892f17ec325426992f209a424b910b12dd125e1c7900684d3125c311863f200e3b0c41182691e21125e4bc849712e20b4c0fb84ff12da283c28481d10a3e25242df903c8a3f0b4c3f680030d2a151469185d90fee4be4068931509a913fe24b8e5d12e1125e39c863f0fda176427f849712d113fe4bc87ed0b4e25dc315864b0f5e1c3c0b981f709fe1a5432c84d712da283c0e882f11292000c0f081e3229e0bd42b3851f05620a5468b44ad8ac238440ec90b888ff0a240eb847e866b12b48d7432983b20adc2d083290e2905f60be80f102e61a7a0bec97d0af20cd44cd80190b12253410985bd133215842a78e31029705f40a545898af20cd44cd86990c4215cc034899d003216244b5890f2092266427e85610b2a263c2dd8f8a8b2b0c74057869e8b130c945cd8f871cfa0a1438682151da649f44cc8f8d2125) (ReplayFast.packedGroup 6 0x1fc109809f045200bc14b800b015a020c043810b01f603e415b80bb1ec63d94060801319e2383c0a28066818318942d88a0f2432191c08440bb80fe08a401780fb155a00d432480830102346c6b085b122f60bca04fc2970c0a01fc08180bb013e357c07d802f141e030408440bb80fe020c04380851c1a16e407d854c813f01fc1ed840b0b160424060802f01f6027c7a1831b01760342084c1510069040e14b86050a3a00d403f879b0206042420580050182054601f885e8213021c0428e29055e370a081c081010a35ac1578d50818300d403f80290a6615c40e782c703de08ec2e080c0820300d40bf87ad1da61ed43ca876d0e461c3c03f82b302161e6c080861908ee1e6416382290a6617040f78103039e08ec3158ecf256a0882081c0a5006a00fc42f8ea3256a2492080c17f0e1e00d4159810b0f3601fc109851d032e192424d82370452040c205824f017a04240a882f4817b01fc114802f0816093c7b083870c4a0c2c187810104c23d8c164833b017a111c1d783430c260e521a1c0a5010e187c25288971d01093e0528083010e385418782c9049d040e03f870f006a084c3128083010e02040818d8d1ac216bc2d8830f1b26187c6c584a51b1e19d48bd803f19f22492081c07f045200bc38780350566042c10986250c920d0c0848d1b02a216c408182f2868701fc114802f0e1e084c312830b061e040419d84470c8e0e5219dc0a5006a192401f82f309920bfe0d78912846f05fc28e870f0566042c24d8387032e08dc3128081010e02146c0870f0566042c28e849b00fe084c1df879b070e1df477580850102357c72d8d550802360c04280811afa00d43248081010a107c35a8ccc846f01fc0418087010a102c7b08e0d0b7239a42b5854d1dda04047318f631bd2107c68c42138c3a0a54159810b1c06240c45541978e1e05fc01a8197033e074415b82b102160a5419d827f186905fe39180a5006a01fc10982370416236467b886f014e05fc47a8173035e08420bfc20b042608dc3dc873b11d21db438780350106021c0bf81d10562463c30382c18cc213820bfc035014a05fc1a0803e846f073450781d104161bf40528081010a20f411b82891051073637e80a501020734105883d21a220a20e6c76d0e4602940418087010a23d4471902d120a0734027892505fe21ea109c21305810bbe03180348583082c1f487230e1e1bf403f88f5141e074410c883d21ba33dc42a831310dd086604080850d71084e01a803f0eaa084c2dd83e90f6200d417788fd05824c1c03d821907de20f2177cf4500690b0647e82d30ffe23a212dc50309c108860528083010e0214492922510f6013c482902d22f623d2109c087010216ec830420b8dbe020c177420599ee21ea0bfc76d0e46020c043820519ee05fa102c72319ee21ba0e4c8350eda1c3c37e8083010e020404281d1047a0ac433085bf0c0e21b4270925507c221c20bfd02d10e103ce3918cf70e1e0b0442340e590da0cec43740a5806a020c04280a501ca03cc6e88867009e22540e488910a3a05fc41b87fb115a464c7c8889d0f5e05cc1c785650e1e226c75989a482ff0294042808301e63744433804f112a0724448801501c903ce0e88a0f113a076441240e5806a00fc42680651139029605287af0ca200d2052c03500c607444458081010a1bf43878723014a1ae441b40a5806a018c0e8888b00fe0e6c86e884d06264cac44e4035806a02943f98221097606ac44d40a5806a029425b8204814b00d4052884d01ca20dc1b186e0814b08841748917044100d601a80e5014a039e0d78840814b00d40728221035213443f34035806a06bc0d4882f02fe1f9201ac1d5051200d40418081010a08dc38186e3035e06a480f80f310ba1fa42648854806b00d40e88a0f006a07740ea8830806b0394110820b042603940f380811aea03940f3825b010e02147b18343006a38a485181a91c4a1f940738cee806b03947b180a500690d0e25f8220806b02040428ea110fa00d43fc80f1021e386212dc22101ca021c04084cb05d247ac2698c7f1c6e35b443e8ea11ec6207c45b83f901e1082e10582210512245c0b982e91b35082e0418081010a08dc38086ff0e06180478c86e315e60adc0d7901f0216335c0b9908b012903ce14b8081010a0a240ea870081cb088425a834d01ca03cc10581c9120222540d8880681e708840798693038e0d34072820b0106020480f81c90dc21b6c42b420b812a06bc44842058106020480f889082ff134411040f381ca020c043808101e6243412d820b11f903ce079817f01ca081404a825b896a0882102c9010393020c043834282ff05cc0728ced010602140bf8895120a072418e887105fe1c9478c913f1055072607282210d36188433880af0a32237422288e882ff088434d80e519da18840418087010207240bf8205000619c428c88f5041740b43ba86e5203d08162828087010216ec22287c50eb2000c1ff867103520dcc28c8801099e22da0bfc083010e020444e817f0b7640b41bc843f0ee1072610287750dca000c0418081203e0722102c083010e40b400181c984421a6c3108671015e146446c417f844212d444840f381e606bc45640f3835e03941108083010e020444a8d150eea1b941dc40e5840a0884041808101ca03cc349817f10ce)))) (q (q (q (ReplayFast.packedGroup 6 0x7245b38a0519aa1e3438b82b709a202aa0e6cb6514c616f40e48b670bc228120e4c0a916d207240b98b65112628140e68a63039e2dac968890f15f5073e38f8d0d08be0cfc01f41cd81522da40e4817316ca464c9008b6a8393224c2d3889324fa2e0c2b580a916d20724487822914c64c1c5b2862306d20ea446540a98ad62e0c93e85cd0c421a64483877b1c3602a40e282cb0786127a0e4cafb170617345b5807b11262da40e48b6521b637cc93381d10bde100c16d8d33118507269688a04836f130c0db41c3835602520dbc1b523dd065e1c185ec8313402c21b417f9ca20ecc688415b8b9e3c442b286950c4618fc61581b50d1609ec75a830d093a3b1a0aac0191035054632887af0f06348432c8080825b295458a806901e2464c58b40119e1a46cc1564005800a004201bc005006d04ae00281fe823300140db40b7800a02da086c00507490426002812c820700143654101800a347207dc0051ea5001e002800681f3001436640b3800a02ca079c0050d8d039e00286a081cb00143de40d199c2056c00940c7818e07641aa40c7896205040638f910f5e13b41e940c78ae601a45cf81132319028e05190af14a903062ea8a5e817b005426a40bb80ce3aa2058c209260e2dd2056cfe703ed02961bc81d90b76162430286070afe39dc063409f8b7a38c2043c087035606a45b64087821a260a042d10b17c1020e0f38062810328c40408c010ca21ebc3dc870f0e76020c5fe808515ce07647c38e21165e2a54151822320f22dcc05885530b5102160418bfd1462020466f8c0081072dcc0b981af17f1020604084c302e62fe44dc81b116e502065fe8081096a2f92040c48301023a6c041408189060202041ca310d3212fc5d483750652044c4dc8083038e2b9a041ca311c2212243898bcd0f12137c3bf8bfe81032f9408b8e9b180245741e58ddb0c96197409f87ae80cf342403390e516ad01fe04789b280cf34240aa8b56808b34446a0858f1a9100ae21a8ef4802f0db429f40139316019c0f980130056482c4d189b70cb2005c93e8b830b9a243c10a855712b216fc3318705008a270c11c8944808b436c77587dc802f019c0f9802b1346004c40c8463002e16ec2df89c312b215940cf8313008a2cec1f682f5219a259200bc0130056268c4db87ff0f0e0fb400b8fe91385019e009802b2416268c03389c30b76105446140678aca004c4db815f02f6356c6e889c9042a4ad2015c0170056019c4e485cf010209a414c8013136e057c03f82850e420bf2040c32123e63b7a03fc6951f1216aa033c02b04d2004c4db832502be356c37b89270b560dec0c0402b805626bc28e8625002626dc282865900ce256400b8d9f1385019e6fc85aa806b3e7c8b585a9199e01c2015c117002626dc2a483ab12ca1da4151873b0e2e0adc0e885a900562562009c01313920b4c2d5402b83aa2512009c017002607cc02789a30cae270c2dd802b12b214443d187630ede041c4d7402b9386004c0f9804f1346195c0ee802b056e07742dd8181073a14546a5402b809e268c78c839c8027251419282990dce256400989a302c616aa009c0130b76270c00bc1730b55004e19282990dce256400b850d002618944d740178cae0f62009c509086226fa005c65711e5001601a80050f5e1942002c00b000a00d4105802b00260fbc7c882a3002e23f2009c01303a2002c015803500c6012e00781148057082c00580050e4600d47c88cf711060464437401da532267a005c01303a2283c0e8800b006a04ac0e64013800a1c3c01a84970561002e0028723006a01fc041808500560074983804b002603cc32585f90c4e17ec005856d060221c2009c005006a004c79d823a802700140158035003a4c1c0258df31e9a004c86d404b85fe0292015c921063e00ac183823a80573cec01a401d81ce0292002c7230dfa02040428cf7000a007441a8cdb040a0724507401d803a00140bf872300960744015895b040900ae0bf8005003a012c3918cf70055012e1f4872319ee00d4241876d0e1e1e140418087056e0ac408586050c0e17ec07282050afa3b841b686610a4e1384438401d800a1c8c67b817f0e1e21b400e88350096437400a884680971c8c67b800503a2283c102802b83b2208200ec7230dfa02040428cdb043205ec102400582fe1db438786fd0106021c0408085032e0014015804b03a20adc158810b0c0e00740338219047a0b0446e40678106021c41d825b107d012e00282ee805700140cb803502fe018c009c70f0dfa07440e190dd22f6214c10c8832800b065c0bf800500260e3c0f3401382fe1c3c052800503a20adc08582b10c0e065c37e8081010a0074005883f249e20aa005c76d0106021c826400582fe14740cb870f000a0e442c58eb300260f843b686fd0106021c04080850015004e28e870f07223acc3b686fd0106021c0408085082e012c00e800b8016336c826883e8017020c043904d1209001603f870f02fe084c3128005005a00ac23a83df0ade0e041b584a905b1001603f870f02fe084c28e81970e4633dc3b687850106021c04081010c0a181c14b809f04521e64005879b000a0db41c3877d00263544157857d1ae6357448285af061e138c6bb81891add004e28e807f013e08a4002879b0f32020c04380bd081636c41578e008017) (ReplayFast.packedGroup 6 0xd5466a878d0e2e075c92582b700922a8c57b8cd50f1a1c5c8cd829500ca002a024c00b002203c466a878d0e0a0122032c335098a11fc190814703de08fc0be40498a222c0c2828b43009e2d1a01ac355001600d400880f0806b1984256400b806a03c4005803f006a002c03280690ca21ec400c80a50f46028c07885bb0f720124063845d0182297c069812c818f2d0c0698b088183002c07880c702fa1a7432887af0182035c12185cd24fa4a2403140d78d3a17ac00586510f5a3b4c2e08b3d031614847ae8b08818303c400c813f09920082024c00b006a03c403280690ca21ec400c80a50f46028c2dd86290f5e03042378321068e17046108b430d3a0122060c0f1003204fc2588a70814703c42dd80c1001619443d78019014604fc00a80948147035c0d7800b01462bda06bc00b0ca21eb4769890f08de06bc1908b43169a072c0fe8b46814b002c0789349043501a601a80690016019453d801901e219443d7813f002a34f2051d2d10435019698380f0806b002c00c80350ca21ebc3d8870f00ca05cc1aa81d5056e028c18182f1171606bc5a140a3845a056c00586510f5e1c3c1aa924b141e40a40b980a3009e10f40b440a3801619443d7870f06aa466c303924b0aca028c58b814f134a2c32051c117001619443d7870f06aa466c3038565014645ec0ed89a50525028e8bd809480cb056c00580350ca21ebc387856500ca442c5388a0f03a245ec0514065801600d432887af0e1e159499e862322ee161c0e882b1052a1f0201ac00b0ae60194098400b80162e9c00c811b02e603c401a8a790b7a077428283f91b462e7408784c9002500d6005811b01ae0c744908b9d02e601a407880a5169e006409f8737063a05cc15182230069029656680d704160c7410c8069177603c40058ba711922d3c1aa816d03b21484292852b0a521f1c8f08e47175e04ac49086d31eba2e7468580a484172b3410c8069177629e45a78327052e1b9c10d41b5a2ee067c29c900681af086400580691776035c5d78b15174e0a3411b8458814b02945c8400b841629e400c822102e62ebc0058acd052e06d40278b910b7e06ac009930f046f12dc5ce41b580162b341108173175e142c1058a79003206d45c885bf0e220a5c53c919b043506d60058acd044206d438690b3203643740858859173906d658a800b159a3dd40da8bbb25e239843cf41b58a2e23342d382ba80172d3c1058a79044206d41aa81d517760a240058b9b1722013c58a4221841629e400c80f107f22e74239851523f2142c2888baf17221a74027831f0eed082e105821982e6046a105c21904162e442888b15003201a40788bbb16f6034c5a7421984162e4413f80f10b76243c23180190a221ea43c48fe90435082e105821382b601a2105c8cd0413420c2ac41ff812a4aa40fb41cf8c7e173c16181ce82c30aa46a6412f83a2147a091cecd260e3a0a044c1610cba12b2011d1730a3d004600884bf00ad00462b2802300221a6409181c70c7649ac48b8c7b0112056c0978173096a01ec14286230b0a439c1b6923705ce0c8413a81970b82128496b826b00420f74249412f8c46158c09785a48113188c16a8dfb0ad216643e04023897e004434c85f32266194c0918023200e100c91f40238022008c63d8623141e401c60881ff2021008e00d8ed72532323c94b40118aca000c008401d8c2a00ca008c6990c4612d40118f250022245c174820a80231a6401186231e4a12d400e8585097e0ea41cc801108f5008e091891705d212d42c381210b0a0074011820b02de094c04488031b65007634c86232092082428e85150039082e2c28699075245dc31184bf06b643141758e5500ae0b348aa42098d32188c82485650b0a4cf40db8409155507fe99e8494831f0c94001858081f7063c07d41f39ff610a20e7c6950bda1a343d3868a835b4cf40d641cd85224c7a0e4c6510f5e1c3c0e1cf87091906de2b2933f04463fb41e387e2816f3a8c689842f064e0a5c39d87170d5a0d3c86e8f0f01c2061c05b41238d320af204fc1dd013d00860108a05039e2d940db8123156a28140e78b6503922d9c17682032199048e0108a05039e06d45b24021940a2dac091809503e62d840e18b69004207342b28a6303922d9c79d87af134a1c3c303919a83e7070c5b4802114c607245b381f315f6281479d87af0e1e492a0f9c1c316d200840e6856514c62dac32b804f05c62d4a010c1c316d2048c5b5809503e614945b081ff03a200845b290af15f60816027827e83ff048c04a8b6b03e614945b081c316d2224c2ac806283e7070c5b48b6b03922d9c5028f3b01921f343d785c106421c3c3538afb1f0e074450781d916c9073e0ec80208387048c26181c3130100860e48b670ac2048c03d8021156a00fc5b490bd16d6195c7c585bd14c64374389870d0f2a1c6450286331e46475c1908f4f117100860108b690d32048c0e18d84804307245b385610ae618ac0e6865100421ebc3d68b530e1e3b4c0e78f8715f5073e091809503922d9c3fd846f009e2dac19081cb16c1048e502817316ca076425d8b6903e62ad432887af0f0a05cc5b281c916ce073c2b088930af615f42dd836d16a6048c703901301362dac1ed92d10a622bea0f9c4bb16d205cc5b281c90a822d9a0e7c17316ca298c0ee81cd16d2)) (q (ReplayFast.packedGroup 6 0x19942f68611005619b418a8037007a0194172800c80cb009c00586650be6119401b86230bae2214117402b804e12e4015803d039e17a2015c0650116009c01e800b0cca17cc2f6846504fa00aa032c60d0b7100363118621001900de00586650bda00dc2e690a2806f00f42e08521001619b403282551912188c3108231039e00da026c68905060e12020c2ed195100de06483c4804f30b401e84a3004e00143118625072e119a013c00508ce0fa401e800b0c4618843128027194601e42aa840f09aa312c0a08037029208b411a81eb190500de0058ca3041e013464140278c461894002803d076e009c22e80371e6232fc1a8842500d232140208145094e31ca034c623058901060058ca507d21ecc08e86b0806f188c312835d01b233ec359402780f2188431286230cd6009c26a8141007a129c005866508c2100c20780690bda329c63b8cc10f7610946568263031a00dc0268c88807b00f465580790c46182c31086250c1e01041cb840308ba14f45c183bc808301e4655803d185a010403786250c46001422e83b50016199404485ed197a1cbc106820f192e4cbc64440898016329a037c03d00f232ac30586210c4a183c29e84d502ae01bc7f080e9026501be655803d0c42189426a81570cd619b433284f1198a061c01e86210c4a13540a08cab0c1e182c29e84ab185a022403786b10d9e156c63b4089995600f4307860b0c42189429e84ab18ee342c369817918ae01e40058407194e33140c38c2d01b6016c106820f1912188c7d5859d19163254213825e8083002c311860b0c4218943078ca10082117429e84d5095605040ab8c7118c2342c36a86b702f21ecc7a38c471902167464840418c161884312860f008214f426a8fe102ae03a49938c6080831884941403d995630b403c8cc5001619942f683c9078611941d88041011e00f46508ca3193e0d4c21583a70e8a036c0c8805b00161d340448c9905aa071201ec05b01ba32f42158cb9195a3fd40c882630079023e16881291ef902260058191020203cc1318c8c80f3002c61e40658016188c33681bd00c901a600580dd01aa30fa032cc3703cd013602a800b0c4619b431281e7058a408c1cf840f011d00f63a480f8801b06e401f82448017002c00680790c420bb431181e718fa1d0c1e681cf240e0f141938ca8801701e430586110c42002c13a827305bd002e006909924d63ecc3d5800b097a00f431181e71f4a013461c815702f2316a026c4bd0c46087a01ec62303ce087c63e400b8c46079c335862105ea30bc0cd87430016023201ac23118b5002e0a281b118da45cc2538dd6800b002c25d80050152002a002c005169a06bc5d640198f06198c3e880b6800b00141098019009a028c0788b5100ca00f418e82a3006a16a439b813f035e2e7c4908bb0806b00f4002831d00ca088c7cf916b009a084c05180f1006a00641aa8ccf1f5e399c02785bb0d2d00f61aa804d04262c5c5a880a301e2001401e85bb1726000c00580af07ad01961aa804d04262b3c3198b51014603c40028e110e261c343ca87191ebe216c79185c115162c5a026c00b002203c41aa80650182074434c8005045a188400c806920920c7411180890b762d0c027851d0a36333c0e080210fc22d240f48c37027e045c0d5804d050a1bc41f58d508113002c34c8621000a01a4824801101e201940e8892b0f0e0552034c00b002203c403280c103a200d457b8069168616ec461406980ca030457b888906aa0744005801101e215843178621199e0b147c387130e1a1e2438c88990efe03ac235836d156222bc31d8b47171e11b40f68b4480cb0d54044800b0d3200141098621014a019457b904900d2146c06b4065801600440788005011202940ec8f870e1a1c640758ab10a86002c34c806516910296005801101e2022401a80190b962d0a044c00b002203c400280350c4200641aa81d90112399c00185bb015e00e41038b0926de2e22044c00b002203c434c8005006a076400180d70282071c04480a481af14d40be406980161a64034811481830d5400580d701820ae42c68cc903ea264c725408983ea391c8f0808902da1f1c26e82870516170c07a80fa81af000c00240c186aa002c00880f1006a0294005801101e215843178005006a002c00880f103a200647c585bb1086333c06b810d018200545c340c19712002c06084d1035205f2086c51304ed035e00586990c4202bc3bb8f2509f603040d780948183002c34c801908da019408b82b70e1a1a9444c829503ee41e4237833702d5019600581ab00c9029600580191cce16ec56180af0d8500160058011042600d407880a500320d5414f8a7b1072002c0ec81e712521a640028a4300d205f40878dba800b076404481f5000a1f1c72380c109b9001619382970c5e158484991e10fa21f4c0ef81d30e1e1e9438e87930b2242cc07a88a106b2050c0c18004818f198c38b87830fa21c6c3178561023e3a8c85988a105ae030607a85c50b86050c08640a5806a006452f80a301e20a7c1aa40a38022002a034c1c7001501960e3817c80931c3c14a919a806b19840058035002203c402483551fd207643c68717056e0fc426889b08093002c00880f105320d543308fe903b244aa01ac03509fa002c3108699209229cc0278a6e806b00d4005801101e2) (ReplayFast.packedGroup 6 0x295a011c5730062008c3284031806215cc07d80b0806312c407f80370a0a196432887af01f6455c32887af0062049c01081a912a103fe01f82a301f602242af804f0ca21ebc3c2857300c607442bd8a610352179a07dc4bd01f212dc98389d081f319443d780f58ec21c3c07f850f1c7d03ce32b846881e30cb403140eb839e00dc32887b10ffe05445e485012692286a005c619001503a607b91731aad038e4e6803681c30dc400240ad993602b206fc0df002606a45be40df897a165a06ec1170ded03661c9858a81af3a3c74684d91c2503560888cf481a709c4671400b801604e2063c00b0401030e00586708073002c01c40c1801637e205fc00b182502ee005907a816f002c64340af801621a2052c00b25d5028e0058fd2811f002c23e408b8016472a044c00b21cd021e005874e810b002c30f40238f5e1c3c011406f8016186417c40679ace11bc11185310f7610ea032c517006d015603b81cf0c924cf402a806f036a231c176806704120192037c8c700ee015404280e30b82073c8d48a0f03a2401c1b6817311ae193c01b87af0f5a1d8476981cf036602548818d8880ab01dc2b28649010a073c507808700aa0e649b890711fda2e0c2e084511dae074499e8173036e0904176806e810f401c03b4085918e01dc3248085141e056c2b290071aa60ea47d48c9d247e00cc0b982ed241200740c4408580ee05cc32482ed0aca056c50788c7036a354c0e88203068a10b401985c11fda0904037c0bb00dd01de01f802b80ee00ac55d4077805602042588076810306bc574407780560cc2039c74102e23452037c98d0b920d1c6cb40658aca3be40029007141e1f2475c840d1dd641c447285e3229d00b650788d71dae48fc00590070aca0ea41cc815b267a00cc01683f5201500b67c29006803b0074016847900e500b6005801d0c7e199c2b283a9267a00a46078105102500760328565005a16cc019933d003a401c5078565005a16d40df886b06fe09ec021d33d0aca0ea45fa86690cce401c1a481f302ce22ac9388d3f11ed00b6016801d0cd2199c2b283a9200e283c23c804317ae1a0c6878f0b03e500b60059007003a019433385650752283c99e80331fda06fc5fa886b09f213cc08284a5181d0076032807722ee48fc019800b0cce01941af801d09ea01dc73292b9005a01bc039856507524cf40ca828311760d2a00ec00b00ee283c8bb923f00ca0d7c77d806f00e619a433384ef1e16007203bc00b00ca0d7c03786690cce15941d49007117e202c3578fed09f231ac84a8311094a16b2039c6670aca0ea403985db101501ce0058a0f1cca3bec33f92b880df01942b290070cce0ea40148f0d00de07cc764806506be1594333806f09e6401c27a83a9005207cc69f8033196610b2037ca0f20521a54032835f200e3c340378029196a199c00582050aca00cc30a8441068901be333856509f204142528c4c80cb199c2b283a9141e4cf464783e10ffa28fc13e81bf17ea00bc96a906b017e059c3f788ed1d79006632b8018806f00dc0b9807300ca01bc2688bfa80df00dc039806500de1344517406f80de076403b807300ca00dc26484cf154e2f8c1fd800480ef01cc01b807709a2019401b8a930b7a021a03bc00b00ca00dc037807717f616ec5e58003182501e604f8561029501ce0328073006e12ec009406986ea0012032c06500d2194404481cf010210e403b87b90e7601e4741857902464d1c0e8834080f3073c0a8807900ee02248858be10b762ef203cc089039e01a43288081087201dc01b851b010a002c32887af039e020432b9193027e01e2032c03702e60192044c0370992002c04486510f5e38843dc80370a3201cc4c189531bf213fc06986a90101022601b8173006e01cc26489b4810f05cc5fd407782e600da039c073096200da039c06f00e606a45b840738016050406f80370a960f2c0e780810cae3e449538f210f5e07440398077027e388403ccb231bf22a1a03bc037221605cc5f0406f897600da00cc0c7003100de04384c3006e2dc4034d10b004201bc5b78065260e01a2037d10b0042056c2b28081141e07448578f8315fa45ec55b4069802a299201bc037039e020201bc1af17ee0f2c32581af17ee084401b8565141e07443d784390e1e07dc86e917b15c50196015803f15c9013600583fc80834cf469f856508e21474432826c807b0cdc2a940378c92041c25b80b0806b15c401482290552058451f8f948057009c15c803f052e18b48859053004212dc4c34027839e0ae416e862d007e192c3d7870f004e1d0485a852c804f009c193862d0c960d1c3e687ad0f721c6439d834f04ca10bc193818701c2171c399877901f2040c02f82be804f0c9c15c802700560a1434e8f8d068d00ae193862d0d55009e01f81af0c5a192c3dc873b0f5a1c6419383470b861f34488834f0352068c09586d3146607d490982bf054232ea006c3791f01002e015800d1956056401b8cab001a002c311866d0c42189460e807704ba06040138034806f32ac006802b02b200343358c1d03f6018a015c00d079e01e2013c00d0c4a054c090400d801a009c01e800b0cd619942f985ed0186332c232804c801b003401b86110c420244020400d8c2200ac33683150c1600dc01e866b00ca204c25382e70019019600580271996))) (q (q (ReplayFast.packedGroup 6 0x7499e8063019e3b5c814802d071645941368054805b05cc03d80631dba4cf400e80cf24aa43cc0ad8001007607542b2802d00aa1614019836d085a0c842e0803f0e1a3b4c6ce84c100d6024c6a8403fa1ba3e1c0d3402d8ca2022402487ae803b05cc01d801d0aca45ec00081d50ca21ebc38782b7022e0414108401d8c920bb42b28027006a01540318585071640a44ca8c9d003a00b201dc173007600d44e98a0f1dae010201dc06302e600fc01d807a807f018c0e88ed70ca21ebc38787610562181c01d803f1fe2401a01fc15b0aca16141b6838d247e3ea401992b9064217041a3848b151d00ee0e886510f5e1c3c15882950aca0e2c68b8054805f008c3a083c5056d009e4638027005e020c017803b004e49f42e68b830d3a00fc02d402f807600bc15282a30087090c93e85cd0d3a49947c4403b8ad64d5c2d380270ca21ebc3878723005e0a8c021927d042a173401d803700be0a9c1528b8300a20f4414a861d0eda0acc011810b120601ca02fcebf03ed016e03182c5048231042f84043805e0a5432887af0e1e018c0e882b0807f00e41238062805f00fc017856b011200dc7bc8645010a11ac328802724fa088c0e787ad1da61ebc3b6870f00460f0443a81fe805f00bc121803f805e15ac0138f7901121914042846b007e010c029c51b0d3a11742ae40438ca21ebc387864901d100fe2b58037039e19440138023134a0f02017c56b01123de4322808508d600bc01f8027039e00dc328856b01d6203c4d28b06807f00bc2b58089006e3de40e7808b0c8a021423586510f5a3b4c3d7876d0e1e009c011899f0782018c43a812e805f15ac044808b0c8a0214017899f0646018c8488b830d3a40541b3402f8ad6022432280850ad62e0c34e822706cd009e2b58df324fa0ea47d4856b07524cf486d8b8306ba37cc93e81bf005e17340ad81f1043a090405a85ef08063bac02180328013442c59540018012000404d856500a601548bd805e8013026c000838b00bd000604d80530002081404d800100a6009c01b852503e2170406440018c52026c04e8001141e07448858f21007e2912000c09b00020e24002400181363e443d68ed30f6a1d2c3d7876d0ec20fa4013850b00a60bdc0118449034a00d402782b9006e300c6f09103035e1134137832f0e561cb439f80b3158a016c000800900c20df41dd409d9672009a04dc023141206bc01340538046014c1f98053004627ec32887af0e1e1cd408784b71281014e32887af0e1e009c02981af13dd017e0e7910b1455011e290803d9cae00da013c027007a19443d7870f008e07dc029c17b1f0d011e0b9803c804f00f40b98027042100fe08784b70a9d009e01e80270546159468b403d804628cc50481a9128213241f9403587120152013c027006a05cc5034035806a009c2b2815b02e6015450781b51df228dc4f281d11a4a10b201ac0270aca056c0b98055141e3be42c28a3713aa074450e836d01e5009e0118a09004e279a011c03f020200fc07c80530ca21ebc02381d10e1e00d49958f871632008c2b9831d054611bc83c80390079014e32887af01ea1924053404780c600d60118003004602fc01a8e5d021900d605f8023007e15cc01a8ccf00a600dc0b7805f0492090469c8047007e15cc01a888501f6008c32887af03a24cb404e870f0af20b1400283750eda192404d86ed170600541e880c68137027400286510f5e4cb41b683d30216331a02fc09d000a008c01f8573006a333c32887af03a20f4c996836d00a61c3c7c380bf029e15e4162837706de1edc3c0876d07d249f477682b10c0e0a7414d809b019602e484d86c902fe1f7c02f855101ce148c3a883d502e2138204dd27d058a3bb444280f7186e0964447809b121503de0028eef051e1a3c48c4053863a0a8c02782231f3100d607b80530069040600a802281ef008c01f801501ed014e029802281ef027401f86510f5a3b4c3d78761004619240e780f70522019c08080bf02c6090c61082510b82381c7ae836d0a42139c59e924480cf359c48782230a62019c61d8eed07b6174422b8442820302740028649039e00fc32887af0ec2008c086803723b6029a07bc1cf0046095c2c18103041201ec04e80050c92073c0118333007e19443d787610e1e00dc0a891db01ee04447c381011c7227d4851863c822319443d78761013a001401b91db039e07642bb9245089e038a081cb830b9a0f842f7926f25760972080c1cf006e19443d68ed30f5e1db4387851f0392440c15885c10c0e196c2db409d89820272063c0f70562181c14a84e121aa057483c81c2814f00840d780f6813b12cc01ac103039e00fc0118649006a02ac035809d01c60c84192846f1b0d027608b80f6806b00fc32887af004619241e981d10202088c1518c1720f2243c61d82f5013a359c18e8035014e311476880c6820319443d7870f0e6a07dc09a915d0352008205dc1010175043628b8fcf041104160d780208207092c0114101818205da07fc90b030903ee2ec86410611038e32887ad1da60d1c79c8de10b82038a058c4f3006d00c63628036804719443d7870f00623e1c01181af22a500c60119307006206bc5294023804602c4018831f017d02c632887af0e1e1e1403181d1016216ec6fe40b180c6074432887af0e1e1e140188dfd0b7a) (ReplayFast.packedGroup 6 0x1f400a801701f201cc02080f106f2195c15a86051f01005e01c8297003a006402e803f01a2005a00ec03900be01d4010801783ba0ad200ac08500a2005435e4009800e002402d81af00ed00260e780cf052e0024069807501a20c9c37380f68013073c07480cf00e242cc026870d1da63c6401c86570c6246f417885bd01e6037c2a4803c800f035c00e80cf02e6018415b87150ece01c4003858b002e00c2003c0d7003a1594424902901ae018415b870f0e6e1c543b3801d0546191c01c80cf000e1614235836d015e1244048800900c649d4010406181ae00740b9804d03aa03d2026c04d00c1007601c80cf01be038c15b87131e321e2489780e3056e1c543b380df007216f403e8063003a0ca41b6806908b60eac032c065016a104a06bc039019e034c0e780d10cae035c06cc09f01bd035e0678173000206bc03a403d807a02d4290884e81a3045c01f40cf896a12c425b80ea819b045c01640cb807239ea062c2c5003d02c603181d5001100a605a80651d7a0314058802925c100c62b28059000e00c400881730067130407540078c8e001a018c1b50aca16141d48587039e48fc0f28c7b1f5202d48d992b90066174c6ac8d0f060a00c201bc065016a00da002c3a30009031e1db800480db01b4002403789ee00da062c4f9006d02d61f08036813b059401b409b87ca00da047c4eb006d020e289803680b311e401b404f83c6036201cc0390962016201cc08300b203ec02781d70072143c0314039818e01640018038809f023c05a80c7009e143c01680a702ea1e82047c059018e0b4c287803e8107143c004405980b2027404d807b071e259a02cc09b013a013c06f809b00f6027433080cb01b607646df8c78809b06bc02f4025838e09e200ac1dd0105003e0068107002a06d2006c04d001e00340cf80df019a023c0268059009a088c93e80e7001a067c18e8255050a003c03d8321004a037c03d80c500e10036007800d019b0ce409d40c988960012006c00f04460134006933d036d003602c80df001a023e2dd80f280b3195c074400da4fa039c06f856103a201ec02c807f001a008202cd27d01ce15840e8807b1f0206bc06740259dd201fa007c05904460c741c48025011e07340078115066e03fc298408f863a01641c48025044630ec047861d0c2e186c15182ab01fa114c2da895f2412028c141900d01830bb4068408f863a0e240278c450aa60c6202cc0c101be323c507933d0aca06b404780588183001402780370446013493e80e70ac20304038806703a215f43c5876723b5019e18e81cd001e019c08a40c186ea01c60828094809b01c4064831d0d3a0304208804d204a3d242f940c980e21a740268223084501c618e8039006e248434e804d02e601c40668337033206540ce82ed0202032406b8fc5024a330c06840c989720322080c31d00721a74026817307ce0b14103407182020c7434e80c1082201c2080c173063a0cf408080250fed040631f853a80e30c7401c869d009a05cc0388ccf040d004e25e801281f705cc06f400180024c6a056c0010159037e00080de81a3000406840f980020a0207bc0010d21004e000801281eb00042e440f380020fda078c001075903ae00085aa81d300042d140e78002118a071c0010461036e00086f881a7000432f40cf80022f4a065c001084103260008814818f000455340bd8002099a05ac0010a6d01f6000807c816700040dc4075800201d2053c001249102760009180813700048b44093800223ea045c001160902260008bc4810b000456b408380022a0a03fc00116b901de0008abe80e7000456f406f800228f2031c001151901860008a9880bf0004535405d80022a7a02dc00115d501560008b8480a300045ee404980022d02020c00115e900fe0008bf28077000458f40358002296a017c001155d00b60008b288057000444040278002293a011c00113f9007600089d880130004514400785460212000c001003a4cf40118063000e0c4c0da4007804e001c02a80150001001e003802700a9001e011801d0002018c0e886510f5e1c3c7c381cf000e0022013c01d0002008c03181e103a20b8499e838b1a0e06dc013802b1e75009e00e933d0716008c00081b700c607841708d0702b6009c3248d3f05da0d1410b8e8a804700741c4802280571ebc3878d3f007d008e00e9007141e00048bb82e1267a167c02a401d804600ac00080230ca200543d7870f003a00b403181d1056e13044d5402d80020054016401d8002005400e802d839e008c12582110782038c190846f2216106a00ec649000a000400a80030046018c0788397005a007405e89ab010e034a016cd091dde01fa00ec4bd0422442c0824007941e401c8bb817305c24cf43248d3f002a01bc2cf823311c20d6c91385f706c10006000801d005a00d40ea8007004626ac8c640078282000401a81d5005a073c00e81e700c6130400280770ca20ae43d787b50e1e1bcc01782b7249604dc6f3805d02f235d46848d03097a036c03d82110892038c0038109249900d6016801d00463162016c01d005a079c03184b30c92001428e8001004612dc0fd82f5167e255a016c01d03ce192400081d51c5638e200ec01d000200ec0ea856502b605cc01680350ca21ebc38782b10a3e181c14a83e31a2e00dc4d281c2805b)) (q (ReplayFast.packedGroup 6 0x740148008800f000c00a81cf000e2a745348013149a00ac0d48956800f033c00e802b0006005400c8007000200441448abb232a1e3c28781170e2a180c70e4011819e00740158015000600440768aba8023033c001801d0056001c00081d5002a47840d7802915d1001e0e7801516fe05345784005819e006c001c003022e0014006856100d21682002c0cf004e153c08980050cc201ec0168069100a1e2c3b3801f0c0e123a002c0270a9e073c0088041001a044c000862f0ac201a47f187650ebe1e243ca8ed30afa16442c981df000a22a40038678804f033c0e78011000218bc32b80410ac215cc015800d00d215d44f0850f013e272c08b813f0f221f442c98d7f0376019c1118fe5065a370200fc069091e010c4544013800207d41938ea3171a1f4c3028e42801706a45044003819e0062000c013003e16342e085ed000200ec851803d001616d2000c00d005e17042c6803f003e17b42f580ef0026000402380270056170c2e28e590cea07e401c900b0066000c25786190a5d00ce2c6803f008a007c2f685eb002a00cc61080870e5e0e5c06a8121049a36840728db4808f003400f80130b8217ac000858d007e00bc02380451a8e00ec33a8d36808f00bc2e0858d007e007c2f685eb01de004c015867300da011c4478ce7001e000c72c852f080a19d430c85b703f204f41118f4a808f170400f85ed002a079c046819704e6389c2c78e40807f007c01f85ea8087198424384850b2a0aca020c2b9002500fe219887d075e0d942d9401399ba004a01ec2d5002500ae015801280770b3c009403985a2004a01bcce3018e3752011c2eb00250076007801d024201ec00a822d0b3608b40f38c5d16ea16f46d1401d815600c44d680d5039e0054035801d1355004e011801f002500d60e78010804b008403480e116b1000601280008067131c000403181520002017c057000100b6266800080570ba4000402989a20002013c63b0001008e31c8000803f1a6400040138caa0002008c01f0002004451d80230a9e1a6425f81c70025008e0d48a0c803f033c515401d8cae01e200dc0010022289a00cc001020a12ec04a40038006030a00bc4c3000100560088000802727b40348dea801f12ec000400d897e0002004c099141100060678000800f0a7408c400180020024003805f001a022c03a80ca800f000411681cf00aa195c01080090072198c38b92a9000e022a000c00f002606bc00040138026003c0b980e301be00e408b81cf0012368c32b85fd22da0172000c0390012000473d800703ed004e00781af012a073c0318039007e195c0b980d8801f06bc0e7800d017a00e4004800f0196063c068400f839e02f401c8009019a07dc3d181731e32037c15b81d90045002600780130b7e002403e81730099004e004800f00fa05cc079400f80120034007803b002600b2007c00f001200545078016802b003c0048015002f037c2dd80f3010602ea00ac015039e003400c8d3f002d006614c900706da07842b281d111c216e410a8e7d117a00fa00ac00900fe0084009c5bb01be283c24c9006801f00240e78661001a003c01d808b009200b401585bb01be05cc2b2900703ee0db4011852502da00bc69f83c701923cba007c009039e003c0288013007d003e0078009001a022404980a70b76037c0b982db141e025407381d11e56072a007c009001e004e2dd835701bd003e03f83250031002600d81cf0026002406f8299001e00fc0348da4801f006c14c801d05ee002406f8661002a003c073927d170608541e880b5015a0bec29287270e521dcc3ea8ed509b5005600d801305320bdc00480df0cc2029c192806900ea22a2007c62f00360bdc00480df0b7a003c00f8f2d0fa21f5438787230e76005439a8feb00ea0d3c0e981d90e11007e0ae852102be00da007c62f00360a6400e82f705fa1c943948f190faa003c0e580471e59007600d82f7039e004c00480df0b7a092c031805d045630c405a846d01be01a417b86610cba007407385610c5e0a64304401d8c8649f4021822500a6029200dc01b017e000c00480df0b7a007200dc00901be16f400d801d800e00d200dc00d011606bc0fb401982be0372009c00901be16f4009800702ee02fc0264013800602fc0194009802645dc0e78009009e4cf48038a0f0b3e005e059834505da3a2a009c0070026005c0038173003200b40fb80cd0a4a37141d583d10ebe2e0c8388ed326c2039a00cc017000e05cc1ab80950162057c00a8dd10e1a085455e91e6802f001c0e7805d007e0124009841d03aa01ba009c565002500567c380cd056d004e02c8028801f00042b3400d801e43f4006831d044611bc36886a71f920c5c2e8861d0c2e0aac00b80150026064c04e80c51876028c06040138d4e174487e890b0fee004c44640158ba2088c18e82550096305c14880b7002a023a00bc00f08de3f2400b804b1db5005e06780fc802b028400d801e8027088c67582ab063a0c5c36880b9012e4ba404d88aa801b033c004c00d08de06d2003c0cf000e00240b980df002a005c00c85bd00be06a4009401988ba05cc06f81cf0072006402e803f01a2349c1fc836d0cb2019200cc2970072195c00c87a300be01d478c90c2802f05cc06f81cf019e009c03981a100810056004817301be073c0038039019e) (ReplayFast.packedGroup 3 0x62003c00b84a1002a033c0058005000e0084001850f022e406c38987150f2a1d9c0678021039e2dfc00081f50c660022005c0cf000e008400180151576045c0158121001a2dd4005845d1eba146c6ec84a303f600da005c0cf004a0e5c6e94009a28e164a003c003002a073c0038009035e00a46024009800e073c00a800303522712003c0cf0032045c2878e2f000218bc00a80030fa23a8c33c8325000e00ac0078080800f001c0118321035211bc13440058006001401a80150012279c015800b0a9d002600a8a0900020cac7514007819e000c003801513ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29082 : (runProg 6 (evenMask 217) (s29082,get4 s29082 0) p29082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h52 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4011,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R Z5115 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,Z5837,Z1950,Z1950⟩,⟨(R u57 Z2944 57),Z7314,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4416,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5262,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3245,(R (R Z7730 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z424 65),Z4623,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u30 30),(R Z5515 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2354 62),Z6801,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3531⟩,⟨⟨Z705,(R Z4828 u96 96),Z705,Z705⟩,⟨Z1743,(R Z5645 u96 96),Z1743,Z1743⟩,⟨(R (R Z2586 u52 52) u58 58),Z6976,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4135 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z5147 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z5994,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7390 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4451 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1251 57),(R Z5418 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6502,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3321,Z7776,Z3321,Z3321⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4675,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1553,Z5541,Z1553,Z1553⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4853,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1764,Z5680,Z1764,Z1764⟩,⟨(R Z2660 u116 116),Z7045,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5209 u96 96),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3057 121),(R (R Z7550 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4492,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R Z5442 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6666 u52 52) u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3375,(R (R Z7832 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z546,(R Z4762 u84 84),Z546,Z546⟩,⟨Z1598,Z5586,Z1598,Z1598⟩,⟨(R u107 Z2439 107),(R (R Z6867 u52 52) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3642⟩,⟨⟨(R u65 Z845 65),Z4888,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨Z2825,Z7110,Z2825,Z2825⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5236 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2072 120),Z6138,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u62 Z3191 62),(R (R Z7658 u52 52) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4530,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1390,Z5472,Z1390,Z1390⟩,⟨Z2320,(R Z6738 u28 28),Z2320,Z2320⟩,Z3454⟩,⟨⟨Z625,Z4801,Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z5609 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z6922 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z897,(R Z5091 u84 84),Z897,Z897⟩,⟨(R u117 Z1905 117),Z5762,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2865 117),(R Z7178 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4021,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5121 u84 84) u96 96),Z971,Z971⟩,⟨Z1955,Z5852,Z1955,Z1955⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7333 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4424 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,Z5270,Z1193,Z1193⟩,⟨Z2145,(R (R Z6394 u52 52) u116 116),Z2145,Z2145⟩,⟨Z3257,(R Z7738 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨Z1479,Z5521,Z1479,Z1479⟩,⟨(R u62 Z2362 62),Z6810,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z4833 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z5655,Z1750,Z1750⟩,⟨(R Z2611 u118 118),(R (R Z6990 u52 52) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4151 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5155 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),Z6010,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z7506,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4464 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),Z5424,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6534 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3326,(R (R Z7794 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨Z2415,(R Z6839 u28 28),Z2415,Z2415⟩,Z3596⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4861,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1788,Z5686,Z1788,Z1788⟩,⟨Z2665,(R Z7058 u28 28),Z2665,Z2665⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4316,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨Z2035,Z6071,Z2035,Z2035⟩,⟨Z3071,(R (R Z7586 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4505,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,Z5448,Z1368,Z1368⟩,⟨(R u108 Z2281 108),Z6715,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3386⟩,⟨⟨Z574,Z4770,Z574,Z574⟩,⟨(R Z1603 u96 96),(R Z5591 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2451,(R (R Z6883 u52 52) u116 116),Z2451,Z2451⟩,Z3651⟩,⟨⟨(R u65 Z853 65),Z4903,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1855 108),Z5726,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7130 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4372 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5241 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,(R (R Z6162 u52 52) u116 116),Z2078,Z2078⟩,⟨(R u126 Z3203 126),Z7673,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4559,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1430,Z5488,Z1430,Z1430⟩,⟨Z2325,(R (R Z6762 u52 52) u116 116),Z2325,Z2325⟩,Z3498⟩,⟨⟨(R Z646 u78 78),(R Z4813 u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5615 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5097 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,Z5769,Z1924,Z1924⟩,⟨(R u120 Z2924 120),Z7232,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4027,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5128 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨(R u121 Z2953 121),(R Z7353 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R Z4431 u96 96),Z247,Z247⟩,⟨(R u120 Z1224 120),Z5285,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2161 u58 58),Z6418,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3261 u125 125),(R (R (R Z7746 u28 28) u52 52) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u14 Z453 14),Z4649,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1490,Z5526,Z1490,Z1490⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6816 u52 52) u116 116),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3566⟩,⟨⟨(R u7 Z725 7),Z4839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨(R Z2634 u52 52),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨Z35,(R Z4167 u84 84),Z35,Z35⟩,⟨Z1079,(R Z5171 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6030,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),(R (R Z7520 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4470,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5431 u96 96),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6603,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3351,(R (R Z7810 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z519 u43 43),(R Z4753 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1578,Z5566,Z1578,Z1578⟩,⟨(R u107 Z2428 107),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3612⟩,⟨⟨(R u16 Z777 16),Z4867,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨(R u117 Z2764 117),Z7062,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z5221,Z1116,Z1116⟩,⟨(R Z2054 u56 56),Z6082,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7610 u52 52) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4510,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,Z5454,Z1373,Z1373⟩,⟨(R u108 Z2287 108),(R Z6721 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3424⟩,⟨⟨(R u108 Z582 108),Z4774,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1659,(R Z5597 u96 96),Z1659,Z1659⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6899 u52 52) u116 116),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3665⟩,⟨⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7136 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3882⟩⟩,⟨⟨⟨Z163,Z4391,Z163,Z163⟩,⟨(R u71 Z1158 71),Z5248,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6202,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7698,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨(R (R Z1444 u84 84) u90 90),Z5498,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,Z3509⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4818,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1723,(R Z5630 u96 96),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6952,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3738⟩,⟨⟨Z919,(R Z5103 u84 84),Z919,Z919⟩,⟨Z1934,Z5778,Z1934,Z1934⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u53 53),(R Z5137 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1976 u118 118),Z5974,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),Z7370,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z286,(R Z4442 u96 96),Z286,Z286⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5296,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 Z2177 108),Z6450,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z470,Z4666,Z470,Z470⟩,⟨(R Z1498 u125 125),Z5532,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2386 126),Z6823,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),Z4844,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,Z5666,Z1760,Z1760⟩,⟨Z2655,Z7017,Z2655,Z2655⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4205,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5181 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4476,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5436 u96 96),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z6622 u52 52) u116 116),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3357,Z7820,Z3357,Z3357⟩⟩,⟨⟨(R u107 Z532 107),(R Z4757 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1592,Z5575,Z1592,Z1592⟩,⟨(R u107 Z2434 107),Z6857,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3616⟩,⟨⟨(R u1 Z817 1),Z4882,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7088,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨Z88,Z4340,Z88,Z88⟩,⟨(R Z1126 u118 118),Z5228,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2064 120),Z6099,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7630 u52 52) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4515,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,Z5463,Z1377,Z1377⟩,⟨Z2310,Z6726,Z2310,Z2310⟩,Z3430⟩,⟨⟨(R u108 Z592 108),Z4782,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1674 1),(R Z5602 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2491 108),Z6910,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3677⟩,⟨⟨(R u26 Z879 26),(R Z5071 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1899,Z5742,Z1899,Z1899⟩,⟨(R u120 Z2860 120),(R (R Z7165 u52 52) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4396,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6230,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3233 u64 64),Z7712,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4583,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5510 u96 96),Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z6796 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3519⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4824,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1729,(R Z5636 u96 96),Z1729,Z1729⟩,⟨(R (R Z2581 u52 52) u58 58),Z6964,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3756⟩,⟨⟨Z940,(R Z5108 u84 84),Z940,Z940⟩,⟨Z1945,Z5822,Z1945,Z1945⟩,⟨(R u57 Z2940 57),(R (R Z7276 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4012,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z5116 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z7320,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4419,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨Z3246,(R Z7734 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z428 65),Z4624,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,(R Z5516 u96 96),Z1475,Z1475⟩,⟨(R u62 Z2356 62),(R (R Z6804 u52 52) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3533⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4830 u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1744,(R Z5646 u96 96),Z1744,Z1744⟩,⟨Z2596,Z6977,Z2596,Z2596⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5149 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),Z5998,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7494,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,(R Z4461 u96 96),Z296,Z296⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6506,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3322,Z7777,Z3322,Z3322⟩⟩,⟨⟨(R Z490 u90 90),Z4687,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1554,Z5543,Z1554,Z1554⟩,⟨Z2403,Z6833,Z2403,Z2403⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4857,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1768,Z5681,Z1768,Z1768⟩,⟨(R Z2661 u116 116),Z7046,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z5210,Z1104,Z1104⟩,⟨Z2024,(R Z6063 u28 28),Z2024,Z2024⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7559 u52 52) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),Z5443,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z6682 u52 52) u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z547 16),(R Z4763 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1600 u96 96),(R Z5587 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u107 Z2440 107),(R (R Z6872 u52 52) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3644⟩,⟨⟨(R u65 Z847 65),Z4892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1849 108),Z5712,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2842,Z7112,Z2842,Z2842⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5237 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2073 120),Z6139,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7667,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4531,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1391,Z5481,Z1391,Z1391⟩,⟨Z2321,(R (R Z6746 u52 52) u116 116),Z2321,Z2321⟩,Z3456⟩,⟨⟨Z638,Z4806,Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5610 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6923,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨Z909,(R Z5092 u84 84),Z909,Z909⟩,⟨(R u117 Z1911 117),Z5766,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2912 120),Z7181,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4022,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R (R Z5125 u84 84) u96 96),Z973,Z973⟩,⟨Z1957,Z5862,Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z7336,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4427 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1199,Z5271,Z1199,Z1199⟩,⟨(R (R Z2157 u44 44) u58 58),Z6402,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3258 u125 125),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z440,Z4646,Z440,Z440⟩,⟨Z1481,Z5522,Z1481,Z1481⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6811,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R Z4836 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z5656,Z1752,Z1752⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6992 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4159 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z5156 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R Z7510 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4466 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),Z5425,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3333,Z7800,Z3333,Z3333⟩⟩,⟨⟨Z514,Z4707,Z514,Z514⟩,⟨Z1568,Z5550,Z1568,Z1568⟩,⟨Z2417,(R Z6841 u28 28),Z2417,Z2417⟩,Z3609⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4862,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1791 u43 43),Z5687,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2757 117),Z7059,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4318 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,Z5215,Z1110,Z1110⟩,⟨Z2041,Z6074,Z2041,Z2041⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4506,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,Z5449,Z1369,Z1369⟩,⟨(R u108 Z2284 108),Z6718,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3388⟩,⟨⟨Z575,(R Z4771 u96 96),Z575,Z575⟩,⟨(R Z1604 u96 96),(R Z5592 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,Z3656⟩,⟨⟨(R u65 Z854 65),(R Z5058 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z5730,Z1857,Z1857⟩,⟨(R Z2850 u56 56),(R Z7132 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4374,Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5245 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R (R Z7680 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4561,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5492,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2330,Z6767,Z2330,Z2330⟩,Z3500⟩,⟨⟨(R Z647 u78 78),Z4814,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1706,(R Z5616 u96 96),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6947,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩,⟨⟨(R Z915 u90 90),(R Z5100 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7248 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5131 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1971 u118 118),Z5958,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2955 121),(R Z7354 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4432 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5290,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6419,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u126 Z3291 126),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u26 Z456 26),Z4651,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1495 u125 125),Z5527,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2377 126),Z6818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3568⟩,⟨⟨(R u71 Z742 71),Z4841,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z5662,Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R Z7000 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5172 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6035,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z7523 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4472,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5432 u96 96),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6607,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3352,(R (R Z7815 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z520,(R Z4754 u84 84),Z520,Z520⟩,⟨Z1579,Z5567,Z1579,Z1579⟩,⟨Z2429,Z6848,Z2429,Z2429⟩,Z3613⟩,⟨⟨(R u16 Z783 16),Z4876,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7066 u52 52) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4327,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5222 u96 96),Z1119,Z1119⟩,⟨(R Z2055 u56 56),Z6090,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u108 Z3107 108),Z7613,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z334,Z4511,Z334,Z334⟩,⟨Z1374,Z5457,Z1374,Z1374⟩,⟨(R u108 Z2288 108),Z6723,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3425⟩,⟨⟨Z586,Z4776,Z586,Z586⟩,⟨(R u1 Z1663 1),(R Z5598 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6901,Z2482,Z2482⟩,Z3668⟩,⟨⟨(R u26 Z873 26),(R Z5063 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7150 u52 52) u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3883⟩⟩,⟨⟨⟨Z164,Z4393,Z164,Z164⟩,⟨(R u71 Z1161 71),Z5250,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6214,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,(R (R Z7703 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),Z4566,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5502,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2342 u125 125),Z6774,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3512⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4819,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1724,(R Z5631 u96 96),Z1724,Z1724⟩,⟨Z2560,Z6953,Z2560,Z2560⟩,Z3739⟩,⟨⟨Z922,(R Z5104 u84 84),Z922,Z922⟩,⟨Z1937,Z5788,Z1937,Z1937⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7265,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,(R Z3999 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u53 53),(R Z5138 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7377,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,(R Z4443 u96 96),Z289,Z289⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5301,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2187,Z6482,Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,Z4667,Z481,Z481⟩,⟨(R Z1499 u125 125),Z5534,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6824,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3574⟩,⟨⟨(R u71 Z749 71),Z4847,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,Z5667,Z1761,Z1761⟩,⟨Z2657,(R (R Z7020 u52 52) u116 116),Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R Z5182 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),Z6051,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z7539,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4484,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5437 u96 96),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6634,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3359,(R (R Z7821 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z535 107),(R Z4758 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1594,Z5576,Z1594,Z1594⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,Z3619⟩,⟨⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5707,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u62 Z2789 62),(R (R Z7093 u52 52) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u118 118),Z5233,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2068 120),Z6114,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7636,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4516,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨Z2316,Z6728,Z2316,Z2316⟩,Z3443⟩,⟨⟨(R Z593 u80 80),Z4783,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5603 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2497 108),(R (R Z6915 u52 52) u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3689⟩,⟨⟨(R u26 Z881 26),(R Z5072 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u117 Z1900 117),Z5746,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2862 117),(R (R Z7170 u52 52) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3927⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4399,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1169 71),Z5257,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6254 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3234 u64 64),Z7713,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),(R Z5511 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z6798,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3521⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4825,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1735,(R Z5637 u96 96),Z1735,Z1735⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z6969 u52 52) u116 116),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3757⟩,⟨⟨Z958,(R Z5109 u84 84),Z958,Z958⟩,⟨Z1946,Z5826,Z1946,Z1946⟩,⟨(R u57 Z2941 57),(R (R Z7281 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4018,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z5117 u84 84) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1952,Z5842,Z1952,Z1952⟩,⟨(R u57 Z2946 57),Z7325,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4420,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5267,Z1182,Z1182⟩,⟨Z2141,Z6382,Z2141,Z2141⟩,⟨Z3255,(R Z7735 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5519 u96 96),Z1476,Z1476⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6807,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3534⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4831 u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1746,(R Z5652 u96 96),Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6980 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4139 u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z5150 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1990 7),Z6002,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7495,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4462 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u121 Z1276 121),Z5420,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6514,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3323,(R (R Z7780 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4691,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1557,Z5544,Z1557,Z1557⟩,⟨Z2404,Z6834,Z2404,Z2404⟩,Z3593⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4858,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1771,Z5682,Z1771,Z1771⟩,⟨(R Z2663 u116 116),Z7050,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5211,Z1105,Z1105⟩,⟨Z2030,Z6067,Z2030,Z2030⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4495,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),Z5444,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2279 108),(R (R Z6702 u52 52) u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3384,(R (R Z7835 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z551 16),(R Z4766 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R Z1601 u96 96),(R Z5588 u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u107 Z2444 107),(R (R Z6876 u52 52) u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3645⟩,⟨⟨(R u65 Z849 65),Z4893,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,Z5715,Z1851,Z1851⟩,⟨Z2843,(R (R Z7126 u52 52) u116 116),Z2843,Z2843⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4368,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5239 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2075 120),Z6146,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3200 126),Z7668,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4535,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z5482,Z1392,Z1392⟩,⟨Z2322,(R Z6754 u28 28),Z2322,Z2322⟩,Z3458⟩,⟨⟨Z641,Z4811,Z641,Z641⟩,⟨(R u65 Z1701 65),(R Z5611 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6924,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3712⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5095 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5767,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2913 120),Z7182,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5126 u84 84) u96 96),Z976,Z976⟩,⟨Z1961,(R Z5915 u28 28),Z1961,Z1961⟩,⟨(R u121 Z2951 121),Z7337,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4429 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),Z5275,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6406,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z3259 u125 125),(R Z7742 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4647,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1484,Z5524,Z1484,Z1484⟩,⟨(R u62 Z2365 62),Z6812,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3563⟩,⟨⟨(R u7 Z722 7),(R Z4837 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨Z2613,(R Z6995 u28 28),Z2613,Z2613⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4162 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5165 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R Z6022 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7515,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4467 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1282 u90 90),Z5426,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z6594 u52 52) u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3339,(R (R Z7801 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u43 43),Z4731,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1572,Z5559,Z1572,Z1572⟩,⟨(R Z2423 u43 43),(R Z6843 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3610⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4863,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u107 Z1799 107),Z5688,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2758 117),Z7060,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4319 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z5216,Z1113,Z1113⟩,⟨Z2048,Z6075,Z2048,Z2048⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7603 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4508,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,Z5452,Z1370,Z1370⟩,⟨(R u108 Z2285 108),Z6719,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3390⟩,⟨⟨(R u108 Z576 108),Z4772,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u16 Z1614 16),(R Z5593 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u16 Z2463 16),Z6892,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3661⟩,⟨⟨(R u65 Z856 65),(R (R Z5060 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),Z5731,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7134 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3880⟩⟩,⟨⟨⟨Z161,Z4379,Z161,Z161⟩,⟨(R u7 Z1148 7),(R Z5246 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z6194 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7691 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4562,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5493,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2332,Z6771,Z2332,Z2332⟩,Z3501⟩,⟨⟨(R Z649 u78 78),Z4815,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1712,(R Z5625 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6949 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5101 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1930,Z5773,Z1930,Z1930⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7249 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5132 u84 84),Z1023,Z1023⟩,⟨(R Z1974 u118 118),Z5962,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),(R Z7356 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4439 u96 96),Z270,Z270⟩,⟨Z1235,Z5291,Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z6426,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4654,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1496 u125 125),Z5530,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),Z6821,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3569⟩,⟨⟨(R u71 Z745 71),Z4842,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5664,Z1758,Z1758⟩,⟨Z2651,(R (R Z7007 u52 52) u116 116),Z2651,Z2651⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4199,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6038,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),(R Z7524 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4474,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5433 u96 96),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6610,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3353,(R (R Z7817 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4755 u84 84) u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1590,Z5570,Z1590,Z1590⟩,⟨Z2430,Z6851,Z2430,Z2430⟩,Z3614⟩,⟨⟨Z811,Z4877,Z811,Z811⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7082,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4331,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u118 118),Z5223,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2058,Z6091,Z2058,Z2058⟩,⟨(R Z3119 u116 116),(R (R Z7616 u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4512,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5459,Z1375,Z1375⟩,⟨(R u108 Z2294 108),Z6724,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3427⟩,⟨⟨(R u108 Z587 108),Z4777,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),(R Z5600 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2485 108),Z6905,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3672⟩,⟨⟨(R u26 Z875 26),(R Z5066 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1894 u53 53),Z5737,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2856 120),(R (R Z7156 u52 52) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3886⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4394,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),Z5251,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7705,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),Z4567,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5508,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2344 u125 125),(R (R Z6777 u52 52) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3515⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4820,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1726,(R Z5632 u96 96),Z1726,Z1726⟩,⟨Z2567,(R (R Z6957 u52 52) u116 116),Z2567,Z2567⟩,Z3741⟩,⟨⟨Z926,(R Z5105 u84 84),Z926,Z926⟩,⟨Z1940,Z5818,Z1940,Z1940⟩,⟨(R u57 Z2938 57),(R (R Z7270 u52 52) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4000 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4123 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z5141 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),Z5982,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7378,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,(R Z4447 u96 96),Z292,Z292⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5302,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6486 u52 52) u116 116),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7769,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4670,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z5535,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z6830,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3575⟩,⟨⟨(R u71 Z751 71),Z4848,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨Z2658,(R (R Z7029 u52 52) u116 116),Z2658,Z2658⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R Z5192 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z6055,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),Z7541,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1360,(R Z5438 u96 96),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z6646 u52 52) u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3372,(R (R Z7825 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z538 107),(R Z4760 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1595,Z5579,Z1595,Z1595⟩,⟨Z2437,Z6860,Z2437,Z2437⟩,Z3620⟩,⟨⟨(R u65 Z840 65),Z4884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z5709,Z1845,Z1845⟩,⟨(R u62 Z2790 62),Z7094,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4343,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u118 118),Z5234,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2070 120),Z6115,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z3181 62),(R (R Z7641 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4523,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨Z2318,(R (R Z6729 u52 52) u116 116),Z2318,Z2318⟩,Z3451⟩,⟨⟨Z599,Z4799,Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5606 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u80 80),Z6918,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3696⟩,⟨⟨(R u26 Z882 26),(R Z5088 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1902,Z5752,Z1902,Z1902⟩,⟨(R u117 Z2863 117),(R (R Z7172 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3931⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4403,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6362 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3235 u64 64),(R (R Z7716 u52 52) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4587,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),(R Z5513 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,Z6799,Z2348,Z2348⟩,Z3528⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4826 u96 96),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1737,(R Z5641 u96 96),Z1737,Z1737⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6972 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3759⟩,⟨⟨Z961,(R Z5113 u84 84),Z961,Z961⟩,⟨Z1948,Z5827,Z1948,Z1948⟩,⟨(R u57 Z2942 57),(R (R Z7285 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4019,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5120 u84 84) u96 96),Z969,Z969⟩,⟨Z1954,Z5845,Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,Z5269,Z1187,Z1187⟩,⟨Z2143,Z6390,Z2143,Z2143⟩,⟨Z3256,(R Z7736 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z431 65),Z4631,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1478,(R Z5520 u96 96),Z1478,Z1478⟩,⟨(R u62 Z2360 62),Z6809,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3545⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4832 u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u118 118),Z6985,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z5151 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),Z6006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R (R Z7499 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u78 78),(R Z4463 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1277 121),Z5421,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6526 u52 52) u116 116),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3325,(R (R Z7789 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4702,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1560,Z5545,Z1560,Z1560⟩,⟨Z2409,(R (R Z6837 u52 52) u116 116),Z2409,Z2409⟩,Z3595⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4860,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R Z1787 u43 43),Z5685,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2664 u116 116),(R (R Z7051 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4315,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨Z2032,Z6070,Z2032,Z2032⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7581,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4496,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1366 u28 28),Z5447,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2280 108),Z6713,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3385,(R (R Z7852 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z557 16),(R Z4767 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1602 u96 96),(R Z5590 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u107 Z2446 107),(R (R Z6881 u52 52) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z4896,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1853 108),Z5716,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7128 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4371 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5240 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),Z6150,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3202 126),(R (R Z7671 u52 52) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4547,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨Z2323,Z6757,Z2323,Z2323⟩,Z3471⟩,⟨⟨Z644,Z4812,Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z5612 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5096 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z5768,Z1919,Z1919⟩,⟨(R u120 Z2914 120),(R (R Z7213 u52 52) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4024,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R Z5127 u84 84),Z982,Z982⟩,⟨Z1963,Z5923,Z1963,Z1963⟩,⟨(R u121 Z2952 121),Z7347,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4430 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),Z5276,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6410 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3260 u125 125),(R Z7745 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4648,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1487,Z5525,Z1487,Z1487⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6813,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3564⟩,⟨⟨(R u7 Z723 7),Z4838,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4163 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5170 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7516,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4468 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u26 Z1296 26),Z5429,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u107 Z2241 107),Z6602,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,(R (R Z7806 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z518 u43 43),(R Z4751 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1574,Z5565,Z1574,Z1574⟩,⟨(R Z2426 u43 43),(R Z6845 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3611⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4866,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1814,Z5691,Z1814,Z1814⟩,⟨(R u117 Z2761 117),Z7061,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4320 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6078,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7605,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4509,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,Z5453,Z1372,Z1372⟩,⟨(R u108 Z2286 108),Z6720,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3422⟩,⟨⟨(R u108 Z581 108),Z4773,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5596 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u16 Z2469 16),Z6894,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3663⟩,⟨⟨Z859,(R Z5061 u84 84),Z859,Z859⟩,⟨(R u108 Z1862 108),Z5732,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3881⟩⟩,⟨⟨⟨Z162,Z4383,Z162,Z162⟩,⟨(R u7 Z1149 7),Z5247,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),Z6198,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4563,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5497,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2336,Z6772,Z2336,Z2336⟩,Z3505⟩,⟨⟨(R Z650 u78 78),Z4816,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1715,(R Z5626 u96 96),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6950,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3737⟩,⟨⟨Z917,(R (R Z5102 u84 84) u96 96),Z917,Z917⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7252 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z3997 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5136 u84 84),Z1044,Z1044⟩,⟨(R Z1975 u118 118),Z5966,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z285,(R Z4440 u96 96),Z285,Z285⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5292,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2173 108),(R (R Z6442 u52 52) u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3293 126),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4655,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1497 u125 125),Z5531,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z6822,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3570⟩,⟨⟨(R u71 Z746 71),Z4843,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,Z5665,Z1759,Z1759⟩,⟨Z2652,(R (R Z7014 u52 52) u116 116),Z2652,Z2652⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4203 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u30 30),(R Z5177 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),Z6039,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7525 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4475,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5435 u96 96),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6619,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3355,Z7818,Z3355,Z3355⟩⟩,⟨⟨(R u107 Z529 107),(R Z4756 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1591,Z5571,Z1591,Z1591⟩,⟨(R u107 Z2433 107),(R (R Z6854 u52 52) u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3615⟩,⟨⟨(R u1 Z814 1),Z4881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z5697,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7085 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨Z87,Z4339,Z87,Z87⟩,⟨(R Z1125 u118 118),Z5224,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2059 120),(R (R Z6094 u52 52) u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7625 u52 52) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4514,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1376,Z5462,Z1376,Z1376⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,Z3428⟩,⟨⟨(R u108 Z588 108),Z4778,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1672 1),(R Z5601 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R Z6907 u28 28),Z2488,Z2488⟩,Z3675⟩,⟨⟨Z877,(R Z5067 u84 84),Z877,Z877⟩,⟨(R Z1897 u53 53),Z5741,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2859 120),(R (R Z7161 u52 52) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3895⟩⟩,⟨⟨⟨Z189,Z4395,Z189,Z189⟩,⟨(R u71 Z1165 71),Z5252,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),(R (R Z7710 u52 52) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4571,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5509 u96 96),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z6795,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3517⟩,⟨⟨(R u14 Z659 14),Z4821,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1728,(R Z5633 u96 96),Z1728,Z1728⟩,⟨Z2579,Z6958,Z2579,Z2579⟩,Z3750⟩,⟨⟨Z938,(R Z5107 u84 84),Z938,Z938⟩,⟨Z1943,Z5821,Z1943,Z1943⟩,⟨(R u57 Z2939 57),Z7273,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z5142 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z5990 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7381 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4450 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6498,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3319,(R (R Z7774 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z488 u78 78),Z4671,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5540,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2396 u78 78),Z6831,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3579⟩,⟨⟨(R Z754 u80 80),Z4849,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1763,Z5671,Z1763,Z1763⟩,⟨Z2659,(R Z7043 u28 28),Z2659,Z2659⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4223,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),Z5208,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),Z6058,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7547,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4490,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1362 u28 28),(R Z5441 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6654,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3373,(R (R Z7830 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z540,(R Z4761 u84 84),Z540,Z540⟩,⟨Z1597,Z5580,Z1597,Z1597⟩,⟨(R u107 Z2438 107),(R (R Z6861 u52 52) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3635⟩,⟨⟨(R u65 Z843 65),Z4887,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1846 108),Z5710,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2792 62),(R (R Z7105 u52 52) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4347,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5235 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z6130 u28 28),Z2071,Z2071⟩,⟨(R u62 Z3182 62),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4527,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2319,Z6732,Z2319,Z2319⟩,Z3452⟩,⟨⟨(R u14 Z609 14),(R Z4800 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1694 65),(R Z5607 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6920,Z2507,Z2507⟩,Z3707⟩,⟨⟨(R u26 Z884 26),(R (R Z5089 u84 84) u96 96),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u117 Z1903 117),Z5761,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7176,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3935⟩⟩,⟨⟨⟨Z194,Z4415,Z194,Z194⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6363 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3242,(R (R Z7725 u52 52) u116 116),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z422 65),Z4622,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u30 30),(R Z5514 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2351 62),Z6800,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3530⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4827 u96 96),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1741,(R Z5642 u96 96),Z1741,Z1741⟩,⟨(R Z2585 u58 58),Z6975,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3760⟩,⟨⟨(R Z964 u84 84),(R Z5114 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1949,Z5831,Z1949,Z1949⟩,⟨(R u57 Z2943 57),Z7313,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29082 ok29082)
